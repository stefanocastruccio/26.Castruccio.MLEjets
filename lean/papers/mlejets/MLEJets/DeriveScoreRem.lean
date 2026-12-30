import MLEJets.DeriveScoreWithin
import MLEJets.HSAnalysisInfo
import MLEJets.HSAnalysisRes
import AsymptoticStats.MatrixCalculusScore

/-!
# The score remainder of (b) in closed form (paper, proof of (b), "Score")

For the whitened experiment `whitened X C` (data `x = Σ₀^{-1/2}y`, `Σ₀ = Σₙ(0,η₀)`) and a nuisance `η*`, write
`S(u) = Σ₀^{-1/2}Σₙ(u,η*)Σ₀^{-1/2} = I + E_{u,η*}` and `Dₐ(u) = Σ₀^{-1/2}(∂_{u_a}Σₙ(u,η*))Σ₀^{-1/2}`. By
`CovData.scoreField_eq` the score is `½(xᵀS⁻¹DₐS⁻¹x - tr(S⁻¹Dₐ))`, so the score remainder relative to
`Zₙ = gScore Dm`, `Γₙ = gInfo Dm` (`Dm = Dw(η₀)`, the whitened derivatives at the truth) is
`½(xᵀMqₐ(u)x - tr Mqₐ(u)) + cₐ(u)` with
`Mqₐ(u) = Wₐ(u) - Dmₐ`, `Wₐ(u) = S⁻¹DₐS⁻¹` and `cₐ(u) = ½tr Wₐ(u) - ½tr(S⁻¹Dₐ) + (Γₙu)ₐ = -½tr(Wₐ(u)E_u) + (Γₙu)ₐ`
(the paper's `X_a(u) + d_a(u)`).

## Main results

* `scoreW`, `scoreMq`, `scoreC`: the closed-form fields; `scoreMq_symm`.
* `whitened_score_rem_eq`: **the remainder identity** at every `(n, u, a, x)` where `t ↦ Σₙ(u + teₐ, η*)` has derivative
  `D` at `0`.
* `scoreC_eq`: `cₐ(u) = -½tr(Wₐ(u)E_u) + (Γₙu)ₐ` (`S = I + E`).
* `ScoreFieldsC1`, `scoreUnifHS_of_C1`: **the uniform Hilbert–Schmidt score hypothesis from `C¹` covariance fields
  and explicit uniform bounds**: if, on every cube and eventually in `n`, `Σₙ(·,η*)` has directional derivatives
  `Dσₐ(u)`, and `u ↦ S(u)`, `u ↦ Σ₀^{-1/2}Dσₐ(u)Σ₀^{-1/2}` have continuous symmetric derivatives `S'`, `A'ₐ` within
  the cube (`ScoreFieldsC1`: the finite form of (E) at the base point), then `Exper.ScoreUnifHS` follows from the
  uniform bounds on the **closed-form** fields `Mqₐ`, `cₐ` and their derivatives `wDer`, `cDer`
  (`ScoreHSBounds`); the remainder identity and the `C¹` regularity are no longer inputs.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open AsymptoticStats (dirMat MatC1On gScore gInfo)

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

section Algebra

variable {k : ℕ}

/-- `(B S Bᵀ)⁻¹ = B⁻ᵀ S⁻¹ B⁻¹`. -/
lemma inv_congr_eq (B S : Matrix (Fin k) (Fin k) ℝ) : (B * S * Bᵀ)⁻¹ = (Bᵀ)⁻¹ * S⁻¹ * B⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]

/-- **Congruence of the score matrix**: `Bᵀ (BSBᵀ)⁻¹(BDBᵀ)(BSBᵀ)⁻¹ B = S⁻¹DS⁻¹` for invertible `B`. -/
lemma congr_score_mat {B : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B.det) (S D : Matrix (Fin k) (Fin k) ℝ) :
    Bᵀ * ((B * S * Bᵀ)⁻¹ * (B * D * Bᵀ) * (B * S * Bᵀ)⁻¹) * B = S⁻¹ * D * S⁻¹ := by
  have hBt : IsUnit Bᵀ.det := by rwa [det_transpose]
  rw [inv_congr_eq]
  have e1 : Bᵀ * (Bᵀ)⁻¹ = 1 := mul_nonsing_inv _ hBt
  have e2 : B⁻¹ * B = 1 := nonsing_inv_mul _ hB
  have e3 : Bᵀ * (Bᵀ)⁻¹ = 1 := e1
  calc Bᵀ * ((Bᵀ)⁻¹ * S⁻¹ * B⁻¹ * (B * D * Bᵀ) * ((Bᵀ)⁻¹ * S⁻¹ * B⁻¹)) * B
      = (Bᵀ * (Bᵀ)⁻¹) * S⁻¹ * (B⁻¹ * B) * D * (Bᵀ * (Bᵀ)⁻¹) * S⁻¹ * (B⁻¹ * B) := by
        simp only [Matrix.mul_assoc]
    _ = S⁻¹ * D * S⁻¹ := by rw [e1, e2]; simp only [Matrix.one_mul, Matrix.mul_one]

/-- **Congruence of the trace term**: `tr((BSBᵀ)⁻¹(BDBᵀ)) = tr(S⁻¹D)` for invertible `B`. -/
lemma congr_score_trace {B : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B.det) (S D : Matrix (Fin k) (Fin k) ℝ) :
    ((B * S * Bᵀ)⁻¹ * (B * D * Bᵀ)).trace = (S⁻¹ * D).trace := by
  have hBt : IsUnit Bᵀ.det := by rwa [det_transpose]
  rw [inv_congr_eq]
  have e2 : B⁻¹ * B = 1 := nonsing_inv_mul _ hB
  calc ((Bᵀ)⁻¹ * S⁻¹ * B⁻¹ * (B * D * Bᵀ)).trace = ((Bᵀ)⁻¹ * (S⁻¹ * (B⁻¹ * B) * D * Bᵀ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (S⁻¹ * (B⁻¹ * B) * D * Bᵀ * (Bᵀ)⁻¹).trace := by
        rw [trace_mul_comm]
    _ = (S⁻¹ * D).trace := by
        rw [e2, Matrix.mul_assoc _ Bᵀ, mul_nonsing_inv _ hBt]; simp only [Matrix.mul_one]

end Algebra

namespace CovData

variable (C : CovData m q N)

/-- The covariance at `(u,η)` in the whitened coordinates of the truth: `S = Σ₀^{-1/2}Σₙ(u,η)Σ₀^{-1/2} = I + E`. -/
noncomputable def St (n : ℕ) (u : Fin q → ℝ) (η : N) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  C.wh n C.η₀ * C.Sig n u η * (C.wh n C.η₀)ᵀ

lemma St_eq (n : ℕ) (u : Fin q → ℝ) (η : N) : C.St n u η = 1 + C.Ef n u η := by
  simp [St, Ef]

/-- The score matrix `Wₐ(u) = S⁻¹DₐS⁻¹` in the whitened coordinates, `Dₐ = Σ₀^{-1/2}DΣ₀^{-1/2}` for a matrix `D`
(the derivative of `Σₙ(·,η)` at `u` along `eₐ`). -/
noncomputable def scoreW (n : ℕ) (u : Fin q → ℝ) (η : N) (D : Matrix (Fin (m n)) (Fin (m n)) ℝ) :
    Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  (C.St n u η)⁻¹ * (C.wh n C.η₀ * D * (C.wh n C.η₀)ᵀ) * (C.St n u η)⁻¹

/-- The matrix of the score remainder: `Mqₐ(u) = Wₐ(u) - Dmₐ`, `Dm = Dw(η₀)`. -/
noncomputable def scoreMq (n : ℕ) (u : Fin q → ℝ) (η : N) (a : Fin q) (D : Matrix (Fin (m n)) (Fin (m n)) ℝ) :
    Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  C.scoreW n u η D - C.Dw n C.η₀ a

/-- The constant of the score remainder: `cₐ(u) = ½tr Wₐ(u) - ½tr(S⁻¹Dₐ) + (Γₙu)ₐ`, `Γₙ = gInfo Dm`. -/
noncomputable def scoreC (n : ℕ) (u : Fin q → ℝ) (η : N) (a : Fin q) (D : Matrix (Fin (m n)) (Fin (m n)) ℝ) : ℝ :=
  (1 / 2) * (C.scoreW n u η D).trace -
    (1 / 2) * ((C.St n u η)⁻¹ * (C.wh n C.η₀ * D * (C.wh n C.η₀)ᵀ)).trace +
      (gInfo (fun n a => C.Dw n C.η₀ a) n *ᵥ u) a

/-- `S` is symmetric. -/
lemma St_symm (n : ℕ) (u : Fin q → ℝ) (η : N) : (C.St n u η)ᵀ = C.St n u η := by
  simp [St, Matrix.transpose_mul, C.Sig_symm, Matrix.mul_assoc]

/-- `Wₐ` is symmetric when `D` is. -/
lemma scoreW_symm (n : ℕ) (u : Fin q → ℝ) (η : N) {D : Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : Dᵀ = D) :
    (C.scoreW n u η D)ᵀ = C.scoreW n u η D := by
  have hS : ((C.St n u η)⁻¹)ᵀ = (C.St n u η)⁻¹ := by rw [transpose_nonsing_inv, C.St_symm]
  simp [scoreW, Matrix.transpose_mul, hS, hD, Matrix.mul_assoc]

/-- `Mqₐ` is symmetric when `D` is. -/
lemma scoreMq_symm (n : ℕ) (u : Fin q → ℝ) (η : N) (a : Fin q) {D : Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hD : Dᵀ = D) : (C.scoreMq n u η a D)ᵀ = C.scoreMq n u η a D := by
  rw [scoreMq, transpose_sub, C.scoreW_symm n u η hD, C.Dw_symm]

/-- **`cₐ(u) = -½tr(Wₐ(u)E_u) + (Γₙu)ₐ`** (`S = I + E`, `tr(S⁻¹D) = tr(S⁻¹DS⁻¹S)`). -/
lemma scoreC_eq (n : ℕ) (u : Fin q → ℝ) (η : N) (a : Fin q) (D : Matrix (Fin (m n)) (Fin (m n)) ℝ) :
    C.scoreC n u η a D = -(1 / 2) * (C.scoreW n u η D * C.Ef n u η).trace +
      (gInfo (fun n a => C.Dw n C.η₀ a) n *ᵥ u) a := by
  have hS : IsUnit (C.St n u η).det := by
    rw [St, det_mul, det_mul, det_transpose]
    exact ((C.isUnit_det_wh n C.η₀).mul (isUnit_iff_ne_zero.2 (C.Sig_pd n u η).det_pos.ne')).mul
      (C.isUnit_det_wh n C.η₀)
  have e : ((C.St n u η)⁻¹ * (C.wh n C.η₀ * D * (C.wh n C.η₀)ᵀ)).trace =
      (C.scoreW n u η D * C.St n u η).trace := by
    rw [scoreW, Matrix.mul_assoc _ (C.St n u η)⁻¹, nonsing_inv_mul _ hS, Matrix.mul_one]
  rw [scoreC, e, C.St_eq, Matrix.mul_add, Matrix.mul_one, trace_add]
  ring

end CovData

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

open scoped Matrix.Norms.L2Operator in
/-- **The score remainder identity** (paper, proof of (b), "Score"): if `t ↦ Σₙ(u + teₐ, η*)` has derivative `D` at
`0`, then for every whitened data point `x`,
`scₙ(u,η*)(x)ₐ - (gScoreₙ(x)ₐ - (gInfoₙu)ₐ) = ½(xᵀMqₐ(u)x - tr Mqₐ(u)) + cₐ(u)`. -/
theorem whitened_score_rem_eq (hX : IsCovExper X C) (n : ℕ) (u : Fin q → ℝ) (ηs : N) (a : Fin q)
    {D : Matrix (Fin (m n)) (Fin (m n)) ℝ} (hd : HasDerivAt (fun t : ℝ => C.Sig n (u + t • Pi.single a 1) ηs) D 0)
    (x : EuclideanSpace ℝ (Fin (m n))) :
    (whitened X C).sc n u ηs x a - (gScore (fun n a => C.Dw n C.η₀ a) n x a -
        (gInfo (fun n a => C.Dw n C.η₀ a) n *ᵥ u) a) =
      (1 / 2) * (quadForm (C.scoreMq n u ηs a D) x - (C.scoreMq n u ηs a D).trace) + C.scoreC n u ηs a D := by
  set B := C.wh n C.η₀ with hBdef
  have hB : IsUnit B.det := C.isUnit_det_wh n C.η₀
  set y : EuclideanSpace ℝ (Fin (m n)) := toEuclideanCLM (𝕜 := ℝ) B⁻¹ x with hy
  have hxy : x = toEuclideanCLM (𝕜 := ℝ) B y := (toEuclideanCLM_mul_inv_apply hB x).symm
  have hsc : (whitened X C).sc n u ηs x a =
      (quadForm ((C.Sig n u ηs)⁻¹ * D * (C.Sig n u ηs)⁻¹) y - ((C.Sig n u ηs)⁻¹ * D).trace) / 2 := by
    show X.sc n u ηs ((C.gEquiv n).symm x) a = _
    rw [hX.sc_eq, C.gEquiv_symm_apply]
    exact (C.hasDerivAt_logLik_dir n u ηs a hd _).deriv
  have hq : quadForm (C.scoreW n u ηs D) x = quadForm ((C.Sig n u ηs)⁻¹ * D * (C.Sig n u ηs)⁻¹) y := by
    rw [hxy, AsymptoticStats.quadForm_toEuclideanCLM, CovData.scoreW, CovData.St, ← hBdef, congr_score_mat hB]
  have ht : ((C.St n u ηs)⁻¹ * (C.wh n C.η₀ * D * (C.wh n C.η₀)ᵀ)).trace = ((C.Sig n u ηs)⁻¹ * D).trace := by
    rw [CovData.St, ← hBdef, congr_score_trace hB]
  rw [hsc, gScore, CovData.scoreMq, CovData.scoreC, ht, ← hq]
  simp only [AsymptoticStats.quadForm_sub', trace_sub]
  ring

/-- The linear form `u ↦ (Gu)ₐ`. -/
noncomputable def rowCLM (G : Matrix (Fin q) (Fin q) ℝ) (a : Fin q) : (Fin q → ℝ) →L[ℝ] ℝ :=
  ∑ b, G a b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) b

lemma rowCLM_apply (G : Matrix (Fin q) (Fin q) ℝ) (a : Fin q) (u : Fin q → ℝ) : rowCLM G a u = (G *ᵥ u) a := by
  simp [rowCLM, mulVec, dotProduct]

open HSAnalysis AsymptoticStats

/-- **`C¹` input of the score fields at `η*`** (finite form of (E) at the base point, on cubes, eventually in `n`):
`Σₙ(·,η*)` has directional derivatives `Dσₐ(u)` at every `u` of the cube, the whitened covariance
`S(u) = Σ₀^{-1/2}Σₙ(u,η*)Σ₀^{-1/2}` and the whitened derivatives `Aₐ(u) = Σ₀^{-1/2}Dσₐ(u)Σ₀^{-1/2}` have entrywise
derivatives `S'(u)`, `A'ₐ(u)` within the cube, continuous on the cube and symmetric. -/
def ScoreFieldsC1 (C : CovData m q N) (ηs : N) (Dσ : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (S' : ∀ n, (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ)
    (A' : ∀ n, Fin q → (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ T : ℝ, ∀ᶠ n in atTop,
    (∀ u ∈ qcube q T, ∀ a, HasDerivAt (fun t : ℝ => C.Sig n (u + t • Pi.single a 1) ηs) (Dσ n a u) 0) ∧
    (∀ u ∈ qcube q T, MatDerivWithin (fun v => C.St n v ηs) (S' n u) (qcube q T) u) ∧
    (∀ a, ∀ u ∈ qcube q T,
      MatDerivWithin (fun v => C.wh n C.η₀ * Dσ n a v * (C.wh n C.η₀)ᵀ) (A' n a u) (qcube q T) u) ∧
    (∀ i j, ContinuousOn (fun u => S' n u i j) (qcube q T)) ∧
    (∀ a i j, ContinuousOn (fun u => A' n a u i j) (qcube q T)) ∧
    (∀ u ∈ qcube q T, ∀ i j, S' n u i j = S' n u j i) ∧ (∀ a, ∀ u ∈ qcube q T, ∀ i j, A' n a u i j = A' n a u j i)

/-- **The uniform Hilbert–Schmidt bounds on the closed-form score fields** (the analytic content of the paper's proof
of (b), (1)–(3)): for every `T` a rate `δₙ → 0` with, eventually, on the cube, for all `a`, `k`:
`tr(Mqₐ²) ≤ δ`, `|cₐ| ≤ δ`, `tr((∂ₖWₐ)²) ≤ δ`, `|∂ₖcₐ| ≤ δ`, where `Mqₐ = S⁻¹AₐS⁻¹ - Dmₐ`,
`∂ₖWₐ = -S⁻¹SₖS⁻¹AₐS⁻¹ + S⁻¹(∂ₖAₐ)S⁻¹ - S⁻¹AₐS⁻¹SₖS⁻¹` (`dirMat_wDer`). -/
def ScoreHSBounds (C : CovData m q N) (ηs : N) (Dσ : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (S' : ∀ n, (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ)
    (A' : ∀ n, Fin q → (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ T : ℝ, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ a, ∀ u ∈ qcube q T,
    (C.scoreMq n u ηs a (Dσ n a u) * C.scoreMq n u ηs a (Dσ n a u)).trace ≤ δ n ∧
    |C.scoreC n u ηs a (Dσ n a u)| ≤ δ n ∧ ∀ k,
      (dirMat (wDer (C.St n u ηs) (C.wh n C.η₀ * Dσ n a u * (C.wh n C.η₀)ᵀ) (S' n u) (A' n a u))
          (Pi.basisFun ℝ (Fin q) k) *
        dirMat (wDer (C.St n u ηs) (C.wh n C.η₀ * Dσ n a u * (C.wh n C.η₀)ᵀ) (S' n u) (A' n a u))
          (Pi.basisFun ℝ (Fin q) k)).trace ≤ δ n ∧
      |cDer (C.St n u ηs) (C.wh n C.η₀ * Dσ n a u * (C.wh n C.η₀)ᵀ) (S' n u) (A' n a u)
          (rowCLM (gInfo (fun n a => C.Dw n C.η₀ a) n) a) (Pi.basisFun ℝ (Fin q) k)| ≤ δ n

/-- `S(u)` is invertible. -/
lemma CovData.isUnit_det_St (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) : IsUnit (C.St n u η).det := by
  rw [CovData.St, det_mul, det_mul, det_transpose]
  exact ((C.isUnit_det_wh n C.η₀).mul (isUnit_iff_ne_zero.2 (C.Sig_pd n u η).det_pos.ne')).mul
    (C.isUnit_det_wh n C.η₀)

/-- **`Exper.ScoreUnifHS` from `C¹` covariance fields and the uniform bounds on the closed-form fields.** -/
theorem scoreUnifHS_of_C1 (hX : IsCovExper X C) {ηs : N}
    {Dσ : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {S' : ∀ n, (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ}
    {A' : ∀ n, Fin q → (Fin q → ℝ) → Fin (m n) → Fin (m n) → (Fin q → ℝ) →L[ℝ] ℝ}
    (hC1 : ScoreFieldsC1 C ηs Dσ S' A') (hb : ScoreHSBounds C ηs Dσ S' A') :
    (whitened X C).ScoreUnifHS (fun n a => C.Dw n C.η₀ a) ηs := by
  refine ⟨fun n a u => C.scoreMq n u ηs a (Dσ n a u),
    fun n a u => wDer (C.St n u ηs) (C.wh n C.η₀ * Dσ n a u * (C.wh n C.η₀)ᵀ) (S' n u) (A' n a u),
    fun n a u => C.scoreC n u ηs a (Dσ n a u),
    fun n a u => cDer (C.St n u ηs) (C.wh n C.η₀ * Dσ n a u * (C.wh n C.η₀)ᵀ) (S' n u) (A' n a u)
      (rowCLM (gInfo (fun n a => C.Dw n C.η₀ a) n) a), fun T => ?_, fun T => ?_, hb⟩
  · filter_upwards [hC1 T] with n hn a u hu x
    exact whitened_score_rem_eq hX n u ηs a (hn.1 u hu a) x
  · filter_upwards [hC1 T] with n hn a
    obtain ⟨hd, hS, hA, hSc, hAc, hSs, hAs⟩ := hn
    have hDs : ∀ u ∈ qcube q T, (Dσ n a u)ᵀ = Dσ n a u := fun u hu =>
      derivAt_symm (hd u hu a) fun t => C.Sig_symm n _ ηs
    have h := matC1On_score (K := qcube q T) (S := fun v => C.St n v ηs)
      (A := fun v => C.wh n C.η₀ * Dσ n a v * (C.wh n C.η₀)ᵀ) hS (hA a)
      (fun w _ => C.isUnit_det_St n w ηs) hSc (hAc a) (fun w _ => C.St_symm n w ηs)
      (fun w hw => by simp [Matrix.transpose_mul, hDs w hw, Matrix.mul_assoc]) hSs (hAs a)
      (C.Dw n C.η₀ a) (C.Dw_symm n C.η₀ a) (rowCLM (gInfo (fun n a => C.Dw n C.η₀ a) n) a)
    refine
      { deriv_mat := h.deriv_mat
        deriv_const := fun w hw => (h.deriv_const w hw).congr (fun x _ => ?_) ?_
        cont_mat := h.cont_mat
        cont_const := h.cont_const
        symm := h.symm
        symm' := h.symm' }
    · simp only [CovData.scoreC, CovData.scoreW, rowCLM_apply]
    · simp only [CovData.scoreC, CovData.scoreW, rowCLM_apply]

end MLEJets.Bridge
