import AsymptoticStats.MatrixCalculus
import GaussianLean.Traces.LoewnerHS
import MLEJets.GaussianD1Core

/-!
# Derivatives within a set of the residual matrix and constant, and their Hilbert–Schmidt bounds

For the covariance data `C` (`CovData`), the joint parameter `w = (u, η) ∈ E = (Fin q → ℝ) × N` and a set
`K ⊆ E`: if `w ↦ Σₙ(u,η)` and `w ↦ Σₙ(0,η)` have entrywise derivatives `S'`, `S0'` within `K`, then the whitened
residual matrix `resMat` and the constant `resConst` of (d3) (`GaussianD1Core`) are differentiable within `K`, with

* `hasDeriv_resMat`, `dirMat_resMatDer`:
  `∂ᵥresMat = Σ₀^{1/2}(-Σ_η⁻¹ Ṡ₀(v) Σ_η⁻¹ + Σ_w⁻¹ Ṡ(v) Σ_w⁻¹ - ∑ₐ vₐ Σ₀⁻¹Σ'ₐ(η₀)Σ₀⁻¹)Σ₀^{1/2}`;
* `hasDeriv_resConst`: `∂ᵥresConst = ½tr(Σ₀(-Σ_η⁻¹Ṡ₀Σ_η⁻¹ + Σ_w⁻¹ṠΣ_w⁻¹)) - ½(tr(Σ_w⁻¹Ṡ) - tr(Σ_η⁻¹Ṡ₀)) +
  ½ ∂ᵥ(uᵀΓₙ(η₀)u)`;
* `matC1On_resMat`: under continuity and symmetry of `S'`, `S0'` on `K`, the `reg` field of
  `LkSupMatCondWithin` (`AsymptoticStats.MatC1On` on `K`);
* `trace_sq_dirMat_resMatDer_le`: **the Hilbert–Schmidt bound of the derivative** (tool_lik, proof of (d)): if
  `Σ₀ ⪯ λ₀ Σ_η` and `Σ₀ ⪯ λ Σ_w` then
  `tr((∂ᵥresMat)²) ≤ 3(λ₀² tr((Σ_η⁻¹Ṡ₀)²) + λ² tr((Σ_w⁻¹Ṡ)²) + tr((Σ₀⁻¹ ∑ₐvₐΣ'ₐ)²))`.

Here `Σ₀ = Σₙ(0,η₀)`. All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.HSAnalysis

open Matrix Set MLEJets.Bridge GaussianLean.Skeleton.LK
open AsymptoticStats (dirMat MatC1On)
open AsymptoticStats GaussianLean
open scoped MatrixOrder

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The coordinate `w ↦ w.1 a` of `E = (Fin q → ℝ) × N`. -/
noncomputable def uCoord (a : Fin q) : ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.fst ℝ _ _)

@[simp] lemma uCoord_apply (a : Fin q) (v : (Fin q → ℝ) × N) : uCoord a v = v.1 a := rfl

/-- The congruence `M ↦ R M R` as a linear map. -/
noncomputable def sqLin {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ :=
  (LinearMap.mulRight ℝ R).comp (LinearMap.mulLeft ℝ R)

@[simp] lemma sqLin_apply {k : ℕ} (R M : Matrix (Fin k) (Fin k) ℝ) : sqLin R M = R * M * R := rfl

/-- The quadratic form `w ↦ uᵀΓu` has derivative `quadDerW Γ w`. -/
noncomputable def quadDerW (Γ : Matrix (Fin q) (Fin q) ℝ) (w : (Fin q → ℝ) × N) : ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  ∑ i, ∑ j, (w.1 i • (Γ i j • uCoord (N := N) j) + (Γ i j * w.1 j) • uCoord i)

lemma hasFDerivWithinAt_quad (Γ : Matrix (Fin q) (Fin q) ℝ) (K : Set ((Fin q → ℝ) × N)) (w : (Fin q → ℝ) × N) :
    HasFDerivWithinAt (fun w : (Fin q → ℝ) × N => quad Γ w.1) (quadDerW Γ w) K w := by
  have e : (fun w : (Fin q → ℝ) × N => quad Γ w.1) = fun w => ∑ i, ∑ j, w.1 i * (Γ i j * w.1 j) := by
    funext w; simp [quad, dotProduct, mulVec, Finset.mul_sum]
  rw [e]
  refine HasFDerivWithinAt.fun_sum fun i _ => HasFDerivWithinAt.fun_sum fun j _ => ?_
  exact (uCoord (N := N) i).hasFDerivWithinAt.mul ((uCoord (N := N) j).hasFDerivWithinAt.const_mul (Γ i j))

lemma continuous_quadDerW (Γ : Matrix (Fin q) (Fin q) ℝ) : Continuous (quadDerW (N := N) Γ) := by
  unfold quadDerW
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_apply i).comp continuous_fst).smul continuous_const |>.add
    ((continuous_const.mul ((continuous_apply j).comp continuous_fst)).smul continuous_const)

namespace Res

variable (C : CovData m q N) (n : ℕ)

/-- `Gₐ = Σ₀⁻¹Σ'ₐ(η₀)Σ₀⁻¹`. -/
noncomputable def G (a : Fin q) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  (C.Sig n 0 C.η₀)⁻¹ * C.dSig n C.η₀ a * (C.Sig n 0 C.η₀)⁻¹

/-- The derivative of the linear part `w ↦ ∑ₐ uₐ Gₐ`. -/
noncomputable def linDer : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  fun c d => ∑ a, G C n a c d • uCoord a

lemma dirMat_linDer (v : (Fin q → ℝ) × N) : dirMat (linDer C n) v = ∑ a, v.1 a • G C n a := by
  ext c d
  simp [linDer, Matrix.sum_apply, mul_comm]

lemma matDerivWithin_lin (K : Set ((Fin q → ℝ) × N)) (w : (Fin q → ℝ) × N) :
    MatDerivWithin (fun w : (Fin q → ℝ) × N => ∑ a, w.1 a • G C n a) (linDer C n) K w := by
  intro c d
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, linDer]
  refine HasFDerivWithinAt.fun_sum fun a _ => ?_
  simpa [mul_comm] using (uCoord (N := N) a).hasFDerivWithinAt.mul_const (G C n a c d)

/-- `Σ₀^{1/2}`. -/
noncomputable abbrev Rt : Matrix (Fin (m n)) (Fin (m n)) ℝ := CFC.sqrt (C.Sig n 0 C.η₀)

/-- The derivative of `w ↦ resMat n w.1 w.2` (`S'`, `S0'`: derivatives of `Σₙ(u,η)` and `Σₙ(0,η)` at `w`). -/
noncomputable def resMatDer (S' S0' : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ)
    (w : (Fin q → ℝ) × N) : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  AsymptoticStats.matLin (sqLin (Rt C n)) (invDer (C.Sig n 0 w.2) S0' - invDer (C.Sig n w.1 w.2) S' - linDer C n)

/-- The derivative of `w ↦ resConst n w.1 w.2`. -/
noncomputable def resConstDer (S' S0' : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ)
    (w : (Fin q → ℝ) × N) : ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • trDer (C.Sig n 0 C.η₀) (invDer (C.Sig n 0 w.2) S0' - invDer (C.Sig n w.1 w.2) S') -
    (1 / 2 : ℝ) • (trDer (C.Sig n w.1 w.2)⁻¹ S' - trDer (C.Sig n 0 w.2)⁻¹ S0') +
    (1 / 2 : ℝ) • quadDerW (C.info n C.η₀) w

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
lemma isUnit_det (u : Fin q → ℝ) (η : N) : IsUnit (C.Sig n u η).det :=
  isUnit_iff_ne_zero.2 (C.Sig_pd n u η).det_pos.ne'

variable {C n}

/-- **Derivative of the residual matrix within `K`.** -/
theorem hasDeriv_resMat {K : Set ((Fin q → ℝ) × N)} {w : (Fin q → ℝ) × N}
    {S' S0' : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ}
    (hS : MatDerivWithin (fun w : (Fin q → ℝ) × N => C.Sig n w.1 w.2) S' K w)
    (hS0 : MatDerivWithin (fun w : (Fin q → ℝ) × N => C.Sig n 0 w.2) S0' K w) :
    MatDerivWithin (fun w : (Fin q → ℝ) × N => C.resMat n w.1 w.2) (resMatDer C n S' S0' w) K w := by
  have h := (((hS0.inv (isUnit_det C n 0 w.2)).sub (hS.inv (isUnit_det C n w.1 w.2))).sub
    (matDerivWithin_lin C n K w)).matLin (sqLin (Rt C n))
  have e : (fun w : (Fin q → ℝ) × N => C.resMat n w.1 w.2) = fun x => sqLin (Rt C n)
      ((C.Sig n 0 x.2)⁻¹ - (C.Sig n x.1 x.2)⁻¹ - ∑ a, x.1 a • G C n a) := by
    funext x; simp [CovData.resMat, CovData.resA, G]
  rw [e]; exact h

/-- **The directional derivative of the residual matrix**. -/
lemma dirMat_resMatDer (S' S0' : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ)
    (w v : (Fin q → ℝ) × N) :
    dirMat (resMatDer C n S' S0' w) v = Rt C n * (-((C.Sig n 0 w.2)⁻¹ * dirMat S0' v * (C.Sig n 0 w.2)⁻¹) +
      (C.Sig n w.1 w.2)⁻¹ * dirMat S' v * (C.Sig n w.1 w.2)⁻¹ - ∑ a, v.1 a • G C n a) * Rt C n := by
  rw [resMatDer, dirMat_matLin, sqLin_apply, dirMat_sub, dirMat_sub, dirMat_invDer, dirMat_invDer, dirMat_linDer,
    sub_neg_eq_add]

/-- **Derivative of the residual constant within `K`.** -/
theorem hasDeriv_resConst {K : Set ((Fin q → ℝ) × N)} {w : (Fin q → ℝ) × N}
    {S' S0' : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ}
    (hS : MatDerivWithin (fun w : (Fin q → ℝ) × N => C.Sig n w.1 w.2) S' K w)
    (hS0 : MatDerivWithin (fun w : (Fin q → ℝ) × N => C.Sig n 0 w.2) S0' K w) :
    HasFDerivWithinAt (fun w : (Fin q → ℝ) × N => C.resConst n w.1 w.2) (resConstDer C n S' S0' w) K w := by
  have h1 := ((hS0.inv (isUnit_det C n 0 w.2)).sub (hS.inv (isUnit_det C n w.1 w.2))).hasFDerivWithinAt_trace
    (C.Sig n 0 C.η₀)
  have h2 := hS.hasFDerivWithinAt_logDet (C.Sig_pd n w.1 w.2).det_pos
  have h3 := hS0.hasFDerivWithinAt_logDet (C.Sig_pd n 0 w.2).det_pos
  have h4 := hasFDerivWithinAt_quad (C.info n C.η₀) K w
  have e : (fun w : (Fin q → ℝ) × N => C.resConst n w.1 w.2) = fun x =>
      (1 / 2 : ℝ) * (C.Sig n 0 C.η₀ * ((C.Sig n 0 x.2)⁻¹ - (C.Sig n x.1 x.2)⁻¹)).trace -
        (1 / 2 : ℝ) * (Real.log (C.Sig n x.1 x.2).det - Real.log (C.Sig n 0 x.2).det) +
        (1 / 2 : ℝ) * quad (C.info n C.η₀) x.1 := by
    funext x; rw [CovData.resConst, trace_mul_comm]
  rw [e, resConstDer]
  exact ((h1.const_mul _).sub ((h2.sub h3).const_mul _)).add (h4.const_mul _)

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- Symmetry of `G`. -/
lemma G_symm (a : Fin q) : (G C n a)ᵀ = G C n a := by
  have hSi : ((C.Sig n 0 C.η₀)⁻¹)ᵀ = (C.Sig n 0 C.η₀)⁻¹ := by rw [transpose_nonsing_inv, C.Sig_symm]
  simp [G, Matrix.transpose_mul, hSi, C.dSig_symm, Matrix.mul_assoc]

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
lemma inv_symm (u : Fin q → ℝ) (η : N) : ((C.Sig n u η)⁻¹)ᵀ = (C.Sig n u η)⁻¹ := by
  rw [transpose_nonsing_inv, C.Sig_symm]

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- `resMat` is symmetric. -/
lemma resMat_symm (u : Fin q → ℝ) (η : N) : (C.resMat n u η)ᵀ = C.resMat n u η := by
  have hA : (C.resA n u η)ᵀ = C.resA n u η := by
    rw [CovData.resA, transpose_sub, transpose_sub, inv_symm, inv_symm, transpose_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [transpose_smul]; exact congrArg _ (G_symm a)
  rw [CovData.resMat, Matrix.transpose_mul, Matrix.transpose_mul, transpose_sqrt, hA, Matrix.mul_assoc]

/-- Symmetric derivative families have symmetric directional matrices. -/
lemma dirMat_symm_of {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Fin k → Fin k → E →L[ℝ] ℝ} (h : ∀ a b, A a b = A b a) (v : E) : (dirMat A v)ᵀ = dirMat A v := by
  ext a b; simp [h b a]

lemma dirMat_resMatDer_symm {S' S0' : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ}
    (hs : ∀ a b, S' a b = S' b a) (hs0 : ∀ a b, S0' a b = S0' b a) (w v : (Fin q → ℝ) × N) :
    (dirMat (resMatDer C n S' S0' w) v)ᵀ = dirMat (resMatDer C n S' S0' w) v := by
  have hL : (∑ a, v.1 a • G C n a)ᵀ = ∑ a, v.1 a • G C n a := by
    rw [transpose_sum]; exact Finset.sum_congr rfl fun a _ => by rw [transpose_smul, G_symm]
  rw [dirMat_resMatDer]
  simp only [Matrix.transpose_mul, transpose_add, transpose_sub, transpose_neg, transpose_sqrt, inv_symm,
    dirMat_symm_of hs, dirMat_symm_of hs0, hL, Matrix.mul_assoc]

/-- **The `reg` field of `LkSupMatCondWithin`** from `C¹`-within-`K` covariances: if `w ↦ Σₙ(u,η)` and
`w ↦ Σₙ(0,η)` have entrywise derivatives `S' w`, `S0' w` within `K` at every point of `K`, continuous on `K` and
symmetric, then `resMat`, `resConst` are `MatC1On K` with derivatives `resMatDer`, `resConstDer`. -/
theorem matC1On_resMat {K : Set ((Fin q → ℝ) × N)}
    {S' S0' : (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ}
    (hS : ∀ w ∈ K, MatDerivWithin (fun w : (Fin q → ℝ) × N => C.Sig n w.1 w.2) (S' w) K w)
    (hS0 : ∀ w ∈ K, MatDerivWithin (fun w : (Fin q → ℝ) × N => C.Sig n 0 w.2) (S0' w) K w)
    (hcS : ∀ a b, ContinuousOn (fun w => S' w a b) K) (hcS0 : ∀ a b, ContinuousOn (fun w => S0' w a b) K)
    (hsS : ∀ w ∈ K, ∀ a b, S' w a b = S' w b a) (hsS0 : ∀ w ∈ K, ∀ a b, S0' w a b = S0' w b a) :
    MatC1On K (fun w => C.resMat n w.1 w.2) (fun w => resMatDer C n (S' w) (S0' w) w)
      (fun w => C.resConst n w.1 w.2) (fun w => resConstDer C n (S' w) (S0' w) w) where
  deriv_mat a b w hw := hasDeriv_resMat (hS w hw) (hS0 w hw) a b
  deriv_const w hw := hasDeriv_resConst (hS w hw) (hS0 w hw)
  cont_mat a b := by
    have hi0 := continuousOn_invDer hS0 (fun w _ => isUnit_det C n 0 w.2) hcS0
    have hi := continuousOn_invDer hS (fun w _ => isUnit_det C n w.1 w.2) hcS
    refine continuousOn_matLinW (L := fun _ => sqLin (Rt C n)) (fun _ _ _ _ => continuousOn_const)
      (fun c d => ?_) a b
    exact ((hi0 c d).sub (hi c d)).sub continuousOn_const
  cont_const := by
    have hi0 := continuousOn_invDer hS0 (fun w _ => isUnit_det C n 0 w.2) hcS0
    have hi := continuousOn_invDer hS (fun w _ => isUnit_det C n w.1 w.2) hcS
    have t1 := continuousOn_trDer (G := fun _ => C.Sig n 0 C.η₀)
      (S' := fun w => invDer (C.Sig n 0 w.2) (S0' w) - invDer (C.Sig n w.1 w.2) (S' w))
      (fun _ _ => continuousOn_const) fun c d => (hi0 c d).sub (hi c d)
    have t2 := continuousOn_trDer (G := fun w => (C.Sig n w.1 w.2)⁻¹) (S' := S')
      (continuousOn_inv_entry hS fun w _ => isUnit_det C n w.1 w.2) hcS
    have t3 := continuousOn_trDer (G := fun w => (C.Sig n 0 w.2)⁻¹) (S' := S0')
      (continuousOn_inv_entry hS0 fun w _ => isUnit_det C n 0 w.2) hcS0
    have t4 := (continuous_quadDerW (N := N) (C.info n C.η₀)).continuousOn (s := K)
    have := ((t1.const_smul (1 / 2 : ℝ)).sub ((t2.sub t3).const_smul (1 / 2 : ℝ))).add (t4.const_smul (1 / 2 : ℝ))
    refine this.congr fun w _ => ?_
    simp only [resConstDer]
    rfl
  symm w _ := resMat_symm (C := C) (n := n) w.1 w.2
  symm' w hw a b := by
    refine ContinuousLinearMap.ext fun v => ?_
    have := congrArg (fun M : Matrix (Fin (m n)) (Fin (m n)) ℝ => M b a)
      (dirMat_resMatDer_symm (C := C) (n := n) (hsS w hw) (hsS0 w hw) w v)
    simpa using this

/-- **Hilbert–Schmidt bound of the directional derivative of the residual matrix**: if `Σ₀ ⪯ λ₀Σₙ(0,η)` and
`Σ₀ ⪯ λΣₙ(u,η)` (`w = (u,η)`) and the directional derivatives `Ṡ = dirMat S' v`, `Ṡ₀ = dirMat S0' v` are
symmetric, then `tr((∂ᵥresMat)²) ≤ 3(λ₀² tr(Σ_η⁻¹Ṡ₀Σ_η⁻¹Ṡ₀) + λ² tr(Σ_w⁻¹ṠΣ_w⁻¹Ṡ) + tr(Σ₀⁻¹LΣ₀⁻¹L))`,
`L = ∑ₐ vₐ Σ'ₐ(η₀)`. -/
theorem trace_sq_dirMat_resMatDer_le {S' S0' : Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ}
    {w v : (Fin q → ℝ) × N} {lam0 lam : ℝ}
    (hs : (dirMat S' v)ᵀ = dirMat S' v) (hs0 : (dirMat S0' v)ᵀ = dirMat S0' v)
    (hle0 : (lam0 • C.Sig n 0 w.2 - C.Sig n 0 C.η₀).PosSemidef)
    (hle : (lam • C.Sig n w.1 w.2 - C.Sig n 0 C.η₀).PosSemidef) :
    (dirMat (resMatDer C n S' S0' w) v * dirMat (resMatDer C n S' S0' w) v).trace ≤
      3 * (lam0 ^ 2 * ((C.Sig n 0 w.2)⁻¹ * dirMat S0' v * (C.Sig n 0 w.2)⁻¹ * dirMat S0' v).trace +
        lam ^ 2 * ((C.Sig n w.1 w.2)⁻¹ * dirMat S' v * (C.Sig n w.1 w.2)⁻¹ * dirMat S' v).trace +
        ((C.Sig n 0 C.η₀)⁻¹ * (∑ a, v.1 a • C.dSig n C.η₀ a) * (C.Sig n 0 C.η₀)⁻¹ *
          (∑ a, v.1 a • C.dSig n C.η₀ a)).trace) := by
  set L := ∑ a, v.1 a • C.dSig n C.η₀ a
  have hLs : Lᵀ = L := by
    rw [transpose_sum]; exact Finset.sum_congr rfl fun a _ => by rw [transpose_smul, C.dSig_symm]
  have hG : ∑ a, v.1 a • G C n a = (C.Sig n 0 C.η₀)⁻¹ * L * (C.Sig n 0 C.η₀)⁻¹ := by
    simp only [G, L, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hSgS : (C.Sig n 0 C.η₀).PosSemidef := (C.Sig_pd n 0 C.η₀).posSemidef
  let A1 := -(CFC.sqrt (C.Sig n 0 C.η₀) * (C.Sig n 0 w.2)⁻¹ * dirMat S0' v * (C.Sig n 0 w.2)⁻¹ * CFC.sqrt (C.Sig n 0 C.η₀))
  let A2 := CFC.sqrt (C.Sig n 0 C.η₀) * (C.Sig n w.1 w.2)⁻¹ * dirMat S' v * (C.Sig n w.1 w.2)⁻¹ * CFC.sqrt (C.Sig n 0 C.η₀)
  let A3 := -(CFC.sqrt (C.Sig n 0 C.η₀) * (C.Sig n 0 C.η₀)⁻¹ * L * (C.Sig n 0 C.η₀)⁻¹ * CFC.sqrt (C.Sig n 0 C.η₀))
  have hsym : ∀ (T X : Matrix (Fin (m n)) (Fin (m n)) ℝ), Tᵀ = T → Xᵀ = X →
      (CFC.sqrt (C.Sig n 0 C.η₀) * T * X * T * CFC.sqrt (C.Sig n 0 C.η₀))ᵀ = CFC.sqrt (C.Sig n 0 C.η₀) * T * X * T * CFC.sqrt (C.Sig n 0 C.η₀) := by
    intro T X hT hX
    simp [Matrix.transpose_mul, hT, hX, transpose_sqrt, Matrix.mul_assoc]
  have hA : ∀ i, (![A1, A2, A3] i)ᵀ = ![A1, A2, A3] i := by
    intro i
    fin_cases i
    · simp only [A1, Fin.zero_eta, Matrix.cons_val_zero, transpose_neg]
      rw [hsym _ _ (inv_symm 0 w.2) hs0]
    · simp only [A2, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hsym _ _ (inv_symm w.1 w.2) hs
    · simp only [A3]
      simp only [Fin.reduceFinMk, Matrix.cons_val, transpose_neg]
      rw [hsym _ _ (inv_symm 0 C.η₀) hLs]
  have hsum : dirMat (resMatDer C n S' S0' w) v = ∑ i, ![A1, A2, A3] i := by
    rw [dirMat_resMatDer, hG, Fin.sum_univ_three]
    simp only [A1, A2, A3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.head_cons, Matrix.tail_cons]
    abel
  have hb := trace_sq_sum_le Finset.univ ![A1, A2, A3] hA
  rw [← hsum] at hb
  refine hb.trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, A1, A2, A3, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]
  have b1 := trace_sq_reweight_le (C.Sig_pd n 0 w.2) hSgS hle0 hs0
  have b2 := trace_sq_reweight_le (C.Sig_pd n w.1 w.2) hSgS hle hs
  have b3 := trace_sq_reweight_le (lam := 1) (C.Sig_pd n 0 C.η₀) hSgS (by simpa using PosSemidef.zero) hLs
  rw [one_pow, one_mul] at b3
  push_cast
  linarith

end Res

end MLEJets.HSAnalysis
