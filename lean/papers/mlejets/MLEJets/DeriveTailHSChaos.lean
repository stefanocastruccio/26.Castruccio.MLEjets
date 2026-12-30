import MLEJets.DeriveScoreTail
import MLEJets.DeriveScoreRem
import MLEJets.Bridge.ConditionsInputs
import AsymptoticStats.MatrixCalculus

/-!
# The chaos matrix of Step 2 of (d): `C¹` on `𝒰ₙ × H` and Hilbert–Schmidt growth bounds

For covariance data `C` represented by `F` (`F.WhitensCov C.Sig V`, `F.η₀ = C.η₀`), the chaos matrix
`Nₙ(u,η) = E(I+E)⁻¹ = I - S⁻¹`, `S = I + E = Σ₀^{-1/2}Σₙ(u,η)Σ₀^{-1/2} = Q(I + Φᵀdiag(r_{u,η})Φ)Qᵀ` with
`Q = Σ₀^{-1/2}V` orthogonal (`CovData.Ef_eq_cj`), is an explicit smooth function of the finitely many symbols
`r_{u,η}(j)` (paper, proof of (d), Step 2: `N = I - (I+E)⁻¹`, `∂N = (I+E)⁻¹(∂E)(I+E)⁻¹`).

## Main results

* `St_apply_of_whitens`: `Sₐᵦ = δₐᵦ + ∑ⱼ Pₐⱼ Pᵦⱼ r_{u,η}(j)`, `P = QΦᵀ`; `chaosMat_eq_one_sub_inv`: `N = I - S⁻¹`.
* `rDerT`, `stDerT`, `chaosDerT`: the derivative fields (symbol derivatives chosen from `F.HC1on`).
* `matC1On_chaosMat`: under `F.HC1on 𝒰 H`, eventually `MatC1On (𝒰ₙ ×ˢ H) Nₙ (chaosDerT …) 0 0`.
* `dirMat_chaosDerT`: `∂ᵥN = S⁻¹ Q (Φᵀdiag(Dⱼ v)Φ) Qᵀ S⁻¹`.
* `trace_chaosMat_sq_le`, `trace_dirMat_chaosDerT_sq_le`: under (F1) (`F.SpecOn`, `c₁ > 0`) and (F3),
  `tr N² ≤ c₁⁻² ∑ⱼ r(j)² μⱼ` and `tr (∂ᵥN)² ≤ c₁⁻⁴ ∑ⱼ (Dⱼ v)² μⱼ`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean
open AsymptoticStats (dirMat MatC1On)
open MLEJets.HSAnalysis AsymptoticStats

set_option linter.unusedSectionVars false

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

section Algebra

variable {k K : ℕ}

/-- Entries of `A diag(g) Aᵀ`. -/
lemma mul_diagonal_mul_transpose_apply (A : Matrix (Fin k) (Fin K) ℝ) (g : Fin K → ℝ) (a b : Fin k) :
    (A * diagonal g * Aᵀ) a b = ∑ j, (A a j * A b j) * g j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `Q (Φᵀ diag(g) Φ) Qᵀ = (QΦᵀ) diag(g) (QΦᵀ)ᵀ`. -/
lemma cj_symMat_eq (Q : Matrix (Fin k) (Fin k) ℝ) (Φ : Matrix (Fin K) (Fin k) ℝ) (g : Fin K → ℝ) :
    cj Q (symMat Φ g) = (Q * Φᵀ) * diagonal g * (Q * Φᵀ)ᵀ := by
  simp only [cj, symMat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

end Algebra

variable {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- The matrix `P = Σ₀^{-1/2} V Φᵀ`. -/
noncomputable def pMatT (C : CovData m q N) (F : FinRep q N m) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) :
    Matrix (Fin (m n)) (Fin (F.K n)) ℝ :=
  C.wh n C.η₀ * V n * (F.Φ n)ᵀ

/-- `S = I + Q(Φᵀdiag(r)Φ)Qᵀ`. -/
lemma St_eq_cj (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    C.St n u η = 1 + cj (C.wh n C.η₀ * V n) (symMat (F.Φ n) (F.r n u η)) := by
  rw [C.St_eq, (C.Ef_eq_cj hW hη n u η).2]

/-- **Entries of the whitened covariance**: `S(u,η)ₐᵦ = δₐᵦ + ∑ⱼ Pₐⱼ Pᵦⱼ r_{u,η}(j)`. -/
lemma St_apply_of_whitens (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) (n : ℕ) (u : Fin q → ℝ) (η : N)
    (a b : Fin (m n)) :
    C.St n u η a b = (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) a b +
      ∑ j, (pMatT C F V n a j * pMatT C F V n b j) * F.r n u η j := by
  rw [St_eq_cj hW hη, Matrix.add_apply, cj_symMat_eq, mul_diagonal_mul_transpose_apply]
  rfl

/-- **`N = I - S⁻¹`**. -/
lemma chaosMat_eq_one_sub_inv (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    C.chaosMat n u η = 1 - (C.St n u η)⁻¹ := by
  have hS := C.isUnit_det_St n u η
  have e : C.Ef n u η = C.St n u η - 1 := by rw [C.St_eq]; abel
  rw [CovData.chaosMat, e, add_sub_cancel, Matrix.sub_mul, mul_nonsing_inv _ hS, Matrix.one_mul]

/-- A chosen derivative field of the symbol `rⱼ` on `𝒰ₙ × H` (from `F.HC1on`; `0` where none exists). -/
noncomputable def rDerT (F : FinRep q N m) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (n : ℕ) (j : Fin (F.K n)) :
    (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ℝ := by
  classical
  exact if h : ∃ Dj : (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ℝ,
      (∀ x ∈ 𝒰 n ×ˢ H, HasFDerivWithinAt (fun x : (Fin q → ℝ) × N => F.r n x.1 x.2 j) (Dj x) (𝒰 n ×ˢ H) x) ∧
        ContinuousOn Dj (𝒰 n ×ˢ H) then h.choose else 0

lemma rDerT_spec {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {n : ℕ} {j : Fin (F.K n)}
    (h : ∃ Dj : (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ℝ,
      (∀ x ∈ 𝒰 n ×ˢ H, HasFDerivWithinAt (fun x : (Fin q → ℝ) × N => F.r n x.1 x.2 j) (Dj x) (𝒰 n ×ˢ H) x) ∧
        ContinuousOn Dj (𝒰 n ×ˢ H)) :
    (∀ x ∈ 𝒰 n ×ˢ H, HasFDerivWithinAt (fun x : (Fin q → ℝ) × N => F.r n x.1 x.2 j) (rDerT F 𝒰 H n j x)
      (𝒰 n ×ˢ H) x) ∧ ContinuousOn (rDerT F 𝒰 H n j) (𝒰 n ×ˢ H) := by
  classical
  have e : rDerT F 𝒰 H n j = h.choose := by simp only [rDerT, h, dite_true]
  rw [e]; exact h.choose_spec

/-- The derivative field of `w ↦ S(w)`: `∑ⱼ Pₐⱼ Pᵦⱼ Dⱼ(w)`. -/
noncomputable def stDerT (C : CovData m q N) (F : FinRep q N m) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (n : ℕ) (w : (Fin q → ℝ) × N) :
    Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  fun a b => ∑ j, (pMatT C F V n a j * pMatT C F V n b j) • rDerT F 𝒰 H n j w

/-- The derivative field of the chaos matrix `N = I - S⁻¹`: `-invDer S S'`. -/
noncomputable def chaosDerT (C : CovData m q N) (F : FinRep q N m) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (n : ℕ) (w : (Fin q → ℝ) × N) :
    Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  -invDer (C.St n w.1 w.2) (stDerT C F V 𝒰 H n w)

/-- `∂ᵥS = Q(Φᵀdiag(Dⱼ v)Φ)Qᵀ`. -/
lemma dirMat_stDerT (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (n : ℕ) (w v : (Fin q → ℝ) × N) :
    dirMat (stDerT C F V 𝒰 H n w) v =
      cj (C.wh n C.η₀ * V n) (symMat (F.Φ n) (fun j => rDerT F 𝒰 H n j w v)) := by
  ext a b
  rw [cj_symMat_eq, mul_diagonal_mul_transpose_apply]
  simp [stDerT, pMatT]

/-- **`∂ᵥN = S⁻¹(∂ᵥS)S⁻¹`**. -/
lemma dirMat_chaosDerT (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set N) (n : ℕ) (w v : (Fin q → ℝ) × N) :
    dirMat (chaosDerT C F V 𝒰 H n w) v =
      (C.St n w.1 w.2)⁻¹ * cj (C.wh n C.η₀ * V n) (symMat (F.Φ n) (fun j => rDerT F 𝒰 H n j w v)) *
        (C.St n w.1 w.2)⁻¹ := by
  rw [chaosDerT, dirMat_neg, dirMat_invDer, dirMat_stDerT, neg_neg]

/-- **Derivative of `S` within `𝒰ₙ × H`** from derivatives of the symbols. -/
lemma matDerivWithin_St (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    {n : ℕ} {w : (Fin q → ℝ) × N}
    (hr : ∀ j, HasFDerivWithinAt (fun x : (Fin q → ℝ) × N => F.r n x.1 x.2 j) (rDerT F 𝒰 H n j w) (𝒰 n ×ˢ H) w) :
    MatDerivWithin (fun w : (Fin q → ℝ) × N => C.St n w.1 w.2) (stDerT C F V 𝒰 H n w) (𝒰 n ×ˢ H) w := by
  intro a b
  have hfun : (fun w : (Fin q → ℝ) × N => C.St n w.1 w.2 a b) =
      fun w => (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) a b +
        ∑ j, (pMatT C F V n a j * pMatT C F V n b j) * F.r n w.1 w.2 j :=
    funext fun w => St_apply_of_whitens hW hη n w.1 w.2 a b
  rw [hfun]
  have h := (HasFDerivWithinAt.fun_sum (u := Finset.univ)
    fun j _ => (hr j).const_mul (pMatT C F V n a j * pMatT C F V n b j)).const_add
      ((1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) a b)
  exact h

/-- **`C¹` of the chaos matrix on `𝒰ₙ × H`** from the joint `C¹` of the symbols (`F.HC1on`). -/
theorem matC1On_chaosMat (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hC1 : F.HC1on 𝒰 H) :
    ∀ᶠ n in atTop, MatC1On (𝒰 n ×ˢ H) (fun w : (Fin q → ℝ) × N => C.chaosMat n w.1 w.2)
      (chaosDerT C F V 𝒰 H n) (fun _ => 0) (fun _ => 0) := by
  filter_upwards [hC1] with n hn
  have hs := fun j => rDerT_spec (hn j)
  have hS : ∀ w ∈ 𝒰 n ×ˢ H, MatDerivWithin (fun w : (Fin q → ℝ) × N => C.St n w.1 w.2) (stDerT C F V 𝒰 H n w) (𝒰 n ×ˢ H) w :=
    fun w hw => matDerivWithin_St hW hη (fun j => (hs j).1 w hw)
  have hu : ∀ w ∈ 𝒰 n ×ˢ H, IsUnit (C.St n w.1 w.2).det := fun w _ => C.isUnit_det_St n w.1 w.2
  have hSc : ∀ a b, ContinuousOn (fun w => stDerT C F V 𝒰 H n w a b ) (𝒰 n ×ˢ H) := fun a b => by
    have h : ∀ j, ContinuousOn (fun w => (pMatT C F V n a j * pMatT C F V n b j) • rDerT F 𝒰 H n j w)
        (𝒰 n ×ˢ H) := fun j => (hs j).2.const_smul (pMatT C F V n a j * pMatT C F V n b j)
    have h2 := continuousOn_finsetSum (Finset.univ : Finset (Fin (F.K n))) fun j _ => h j
    refine h2.congr fun w _ => ?_
    simp only [stDerT]
  have hSinv_symm : ∀ w : (Fin q → ℝ) × N, ((C.St n w.1 w.2)⁻¹)ᵀ = (C.St n w.1 w.2)⁻¹ := fun w => by
    rw [transpose_nonsing_inv, C.St_symm]
  refine
    { deriv_mat := fun a b w hw => ?_
      deriv_const := fun w _ => hasFDerivWithinAt_const _ _ _
      cont_mat := fun a b => ?_
      cont_const := continuousOn_const
      symm := fun w _ => ?_
      symm' := fun w _ a b => ?_ }
  · have h := ((hS w hw).inv (hu w hw)) a b
    have e : (fun w : (Fin q → ℝ) × N => C.chaosMat n w.1 w.2 a b) =
        fun w => (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) a b - (C.St n w.1 w.2)⁻¹ a b :=
      funext fun w => by rw [chaosMat_eq_one_sub_inv]; rfl
    rw [e]
    exact (h.const_sub _).congr_fderiv (by simp [chaosDerT])
  · have := continuousOn_invDer hS hu hSc a b
    simpa [chaosDerT] using this.neg
  · rw [chaosMat_eq_one_sub_inv, transpose_sub, transpose_one, hSinv_symm]
  · have hsym : ∀ c d, stDerT C F V 𝒰 H n w c d = stDerT C F V 𝒰 H n w d c := fun c d => by
      simp only [stDerT, mul_comm]
    have hI := hSinv_symm w
    simp only [chaosDerT, Pi.neg_apply, invDer]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hsym d c]
    congr 2
    have h1 : (C.St n w.1 w.2)⁻¹ a d = (C.St n w.1 w.2)⁻¹ d a := by
      conv_lhs => rw [← hI]
      rfl
    have h2 : (C.St n w.1 w.2)⁻¹ c b = (C.St n w.1 w.2)⁻¹ b c := by
      conv_lhs => rw [← hI]
      rfl
    rw [h1, h2, mul_comm]

section Bounds

open scoped Matrix.Norms.L2Operator

/-- `S = Q(I + G)Qᵀ`, `S⁻¹ = Q(I + G)⁻¹Qᵀ` with `G = Φᵀdiag(r)Φ`. -/
lemma St_inv_eq_cj (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    (C.St n u η)⁻¹ = cj (C.wh n C.η₀ * V n) (1 + symMat (F.Φ n) (F.r n u η))⁻¹ := by
  have hQ := (C.Ef_eq_cj hW hη n u η).1
  rw [St_eq_cj hW hη, ← cj_one hQ, ← cj_add, cj_inv hQ, cj_one hQ]

/-- **`tr N² ≤ c₁⁻² ‖r‖²_μ`** under (F1) (eigenvalues of `I + G` at least `c₁ > 0`) and (F3). -/
theorem trace_chaosMat_sq_le (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) {n : ℕ} {u : Fin q → ℝ} {η : N}
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hsp : ∀ i, c₁ ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n u η)).eigenvalues i)
    (hB : ∀ g : Fin (F.K n) → ℝ, ((diagonal g * F.Φ n)ᵀ * (diagonal g * F.Φ n)).trace ≤ ∑ j, g j ^ 2 * F.μ n j) :
    (C.chaosMat n u η * C.chaosMat n u η).trace ≤ c₁⁻¹ ^ 2 * ∑ j, F.r n u η j ^ 2 * F.μ n j := by
  have hQ := (C.Ef_eq_cj hW hη n u η).1
  set G := symMat (F.Φ n) (F.r n u η) with hG
  have hGs : Gᵀ = G := symMat_transpose _ _
  have hU := isUnit_det_one_add (symMat_isHermitian (F.Φ n) (F.r n u η)) hc₁ hsp
  have hY : 1 - (1 + G)⁻¹ = G * (1 + G)⁻¹ := by
    have h1 : (1 + G) * (1 + G)⁻¹ = 1 := mul_nonsing_inv _ hU
    rw [Matrix.add_mul, Matrix.one_mul] at h1
    rw [sub_eq_iff_eq_add, add_comm]; exact h1.symm
  have hN : C.chaosMat n u η = cj (C.wh n C.η₀ * V n) (G * (1 + G)⁻¹) := by
    rw [chaosMat_eq_one_sub_inv, St_inv_eq_cj hW hη, ← cj_one hQ, ← cj_sub, cj_one hQ, hY]
  have hYs : (G * (1 + G)⁻¹)ᵀ = G * (1 + G)⁻¹ := by
    rw [← hY, Matrix.transpose_sub, Matrix.transpose_one, inv_one_add_transpose hGs]
  have hn := norm_inv_one_add_le (symMat_isHermitian (F.Φ n) (F.r n u η)) hc₁ hsp
  have hG2 : hs2 G ≤ ∑ j, F.r n u η j ^ 2 * F.μ n j := by
    rw [hs2_of_symm hGs]
    exact (trace_symMat_sq_le _ (F.Φ_iso n) _).trans (hB _)
  rw [hN, trace_mul_self_cj hQ, ← hs2_of_symm hYs]
  calc hs2 (G * (1 + G)⁻¹) ≤ hs2 G * ‖(1 + G)⁻¹‖ ^ 2 := hs2_mul_right _ _
    _ ≤ (∑ j, F.r n u η j ^ 2 * F.μ n j) * c₁⁻¹ ^ 2 := by
        gcongr
        · exact (hs2_nonneg G).trans hG2
    _ = c₁⁻¹ ^ 2 * ∑ j, F.r n u η j ^ 2 * F.μ n j := mul_comm _ _

/-- **`tr (∂ᵥN)² ≤ c₁⁻⁴ ‖Dv‖²_μ`** under (F1) and (F3), `D v = (Dⱼ v)ⱼ` the symbol derivative. -/
theorem trace_dirMat_chaosDerT_sq_le (hW : F.WhitensCov C.Sig V) (hη : F.η₀ = C.η₀) {𝒰 : ℕ → Set (Fin q → ℝ)}
    {H : Set N} {n : ℕ} (w v : (Fin q → ℝ) × N) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hsp : ∀ i, c₁ ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n w.1 w.2)).eigenvalues i)
    (hB : ∀ g : Fin (F.K n) → ℝ, ((diagonal g * F.Φ n)ᵀ * (diagonal g * F.Φ n)).trace ≤ ∑ j, g j ^ 2 * F.μ n j) :
    (dirMat (chaosDerT C F V 𝒰 H n w) v * dirMat (chaosDerT C F V 𝒰 H n w) v).trace ≤
      c₁⁻¹ ^ 4 * ∑ j, rDerT F 𝒰 H n j w v ^ 2 * F.μ n j := by
  have hQ := (C.Ef_eq_cj hW hη n w.1 w.2).1
  set G := symMat (F.Φ n) (F.r n w.1 w.2) with hG
  set A := symMat (F.Φ n) (fun j => rDerT F 𝒰 H n j w v) with hA
  have hGs : Gᵀ = G := symMat_transpose _ _
  have hAs : Aᵀ = A := symMat_transpose _ _
  set X := (1 + G)⁻¹ with hX
  have hXs : Xᵀ = X := inv_one_add_transpose hGs
  have hD : dirMat (chaosDerT C F V 𝒰 H n w) v = cj (C.wh n C.η₀ * V n) (X * A * X) := by
    rw [dirMat_chaosDerT, St_inv_eq_cj hW hη, cj_mul hQ, cj_mul hQ]
  have hn : ‖X‖ ≤ c₁⁻¹ := norm_inv_one_add_le (symMat_isHermitian (F.Φ n) (F.r n w.1 w.2)) hc₁ hsp
  have hA2 : hs2 A ≤ ∑ j, rDerT F 𝒰 H n j w v ^ 2 * F.μ n j := by
    rw [hs2_of_symm hAs]
    exact (trace_symMat_sq_le _ (F.Φ_iso n) _).trans (hB _)
  rw [hD, trace_mul_self_cj hQ, ← hs2_of_symm (sandwich_transpose hXs hAs)]
  have hX0 : 0 ≤ ‖X‖ := norm_nonneg _
  calc hs2 (X * A * X) ≤ ‖X‖ ^ 2 * hs2 (A * X) := by
        rw [Matrix.mul_assoc]; exact hs2_mul_left _ _
    _ ≤ ‖X‖ ^ 2 * (hs2 A * ‖X‖ ^ 2) := by gcongr; exact hs2_mul_right _ _
    _ = ‖X‖ ^ 4 * hs2 A := by ring
    _ ≤ c₁⁻¹ ^ 4 * ∑ j, rDerT F 𝒰 H n j w v ^ 2 * F.μ n j :=
        mul_le_mul (pow_le_pow_left₀ hX0 hn 4) hA2 (hs2_nonneg A) (by positivity)

end Bounds

end MLEJets.Bridge
