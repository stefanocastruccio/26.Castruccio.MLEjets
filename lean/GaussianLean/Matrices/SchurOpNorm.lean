import Mathlib

/-!
# Schur's test for the `ℓ²` operator norm of a complex matrix

If `‖A_{kl}‖ ≤ φ(k,l)` with `φ` symmetric and all row sums `∑_l φ(k,l) ≤ r`, then `‖A‖ ≤ r` in the `ℓ²` operator
norm (`l2_opNorm_le_of_sym_rowsum`). Proof: `|∑_l A_{kl}x_l|² ≤ (∑_l φ_{kl})(∑_l φ_{kl}|x_l|²)` by Cauchy–Schwarz,
then sum over `k` and use the column sums (= row sums by symmetry).

Also the **Gram/cross-Gram bound** (`l2_opNorm_gram_le`): if `‖∑_k c_k w_k‖ ≤ ε|c|` and `‖∑_k c_k w'_k‖ ≤ ε'|c|` for
all `c`, then the matrix `(⟪w_k, w'_l⟫)_{kl}` has `ℓ²` operator norm `≤ εε'` (used for the noise matrices of
`lem:nlsparse`(a)).
-/

namespace GaussianLean

open Matrix
open scoped Matrix.Norms.L2Operator

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- **Schur's test** (`ℓ²` operator norm, symmetric majorant). -/
theorem l2_opNorm_le_of_sym_rowsum (A : Matrix K K ℂ) (φ : K → K → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ k l, ‖A k l‖ ≤ φ k l) (hsym : ∀ k l, φ k l = φ l k) (hrow : ∀ k, ∑ l, φ k l ≤ r) :
    ‖A‖ ≤ r := by
  have hφ0 : ∀ k l, 0 ≤ φ k l := fun k l => (norm_nonneg _).trans (hA k l)
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun x => ?_
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', toLpLin_apply]
  set y : K → ℂ := WithLp.ofLp x
  have hx : x = WithLp.toLp 2 y := rfl
  rw [hx, ← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
    mul_pow, EuclideanSpace.norm_sq_eq]
  have hrow' : ∀ k, (∑ l, ‖A k l * y l‖) ^ 2 ≤ r * ∑ l, φ k l * ‖y l‖ ^ 2 := by
    intro k
    have h1 : ∑ l, ‖A k l * y l‖ ≤ ∑ l, Real.sqrt (φ k l) * (Real.sqrt (φ k l) * ‖y l‖) := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (hφ0 k l)]
      exact mul_le_mul_of_nonneg_right (hA k l) (norm_nonneg _)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => Real.sqrt (φ k l))
      (fun l => Real.sqrt (φ k l) * ‖y l‖)
    have e1 : ∀ l, Real.sqrt (φ k l) ^ 2 = φ k l := fun l => Real.sq_sqrt (hφ0 k l)
    have e2 : ∀ l, (Real.sqrt (φ k l) * ‖y l‖) ^ 2 = φ k l * ‖y l‖ ^ 2 := fun l => by
      rw [mul_pow, e1]
    simp only [e1, e2] at h2
    have h0 : 0 ≤ ∑ l, ‖A k l * y l‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc (∑ l, ‖A k l * y l‖) ^ 2 ≤ (∑ l, Real.sqrt (φ k l) * (Real.sqrt (φ k l) * ‖y l‖)) ^ 2 :=
          pow_le_pow_left₀ h0 h1 2
      _ ≤ (∑ l, φ k l) * ∑ l, φ k l * ‖y l‖ ^ 2 := h2
      _ ≤ r * ∑ l, φ k l * ‖y l‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow k) (Finset.sum_nonneg fun l _ => by
            have := hφ0 k l; positivity)
  calc ∑ k, ‖(WithLp.toLp 2 (A *ᵥ y) : EuclideanSpace ℂ K) k‖ ^ 2
      ≤ ∑ k, r * ∑ l, φ k l * ‖y l‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine le_trans ?_ (hrow' k)
        have : ‖(A *ᵥ y) k‖ ≤ ∑ l, ‖A k l * y l‖ := by
          simp only [Matrix.mulVec, dotProduct]; exact norm_sum_le _ _
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = r * ∑ l, (∑ k, φ l k) * ‖y l‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [hsym]
    _ ≤ r * ∑ l, r * ‖y l‖ ^ 2 := by
        gcongr with l
        exact hrow l
    _ = r ^ 2 * ∑ l, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ K) l‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring

open scoped InnerProductSpace in
/-- **Gram/cross-Gram operator norm bound.** -/
theorem l2_opNorm_gram_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (w w' : K → H)
    {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hw : ∀ c : K → ℂ, ‖∑ k, c k • w k‖ ≤ ε * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ K)‖)
    (hw' : ∀ c : K → ℂ, ‖∑ k, c k • w' k‖ ≤ ε' * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ K)‖) :
    ‖(Matrix.of fun k l => ⟪w k, w' l⟫_ℂ : Matrix K K ℂ)‖ ≤ ε * ε' := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε hε') fun x => ?_
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', toLpLin_apply]
  set y : K → ℂ := WithLp.ofLp x
  have hx : x = WithLp.toLp 2 y := rfl
  set z : K → ℂ := (Matrix.of fun k l => ⟪w k, w' l⟫_ℂ : Matrix K K ℂ) *ᵥ y
  set v : H := ∑ l, y l • w' l
  have hz : ∀ k, z k = ⟪w k, v⟫_ℂ := by
    intro k
    simp only [z, v, Matrix.mulVec, dotProduct, Matrix.of_apply, inner_sum, inner_smul_right, mul_comm]
  have key : (‖(WithLp.toLp 2 z : EuclideanSpace ℂ K)‖ ^ 2 : ℝ) = (⟪∑ k, z k • w k, v⟫_ℂ).re := by
    rw [sum_inner, EuclideanSpace.norm_sq_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, ← hz, Complex.conj_mul']
    norm_cast
  have h1 : ‖(WithLp.toLp 2 z : EuclideanSpace ℂ K)‖ ^ 2 ≤
      (ε * ‖(WithLp.toLp 2 z : EuclideanSpace ℂ K)‖) * (ε' * ‖x‖) := by
    rw [key]
    calc (⟪∑ k, z k • w k, v⟫_ℂ).re ≤ ‖⟪∑ k, z k • w k, v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖∑ k, z k • w k‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ (ε * ‖(WithLp.toLp 2 z : EuclideanSpace ℂ K)‖) * (ε' * ‖x‖) :=
          mul_le_mul (hw z) (by rw [hx]; exact hw' y) (norm_nonneg _) (by positivity)
  set nz := ‖(WithLp.toLp 2 z : EuclideanSpace ℂ K)‖
  have hnz : 0 ≤ nz := norm_nonneg _
  rcases hnz.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : nz * nz ≤ nz * (ε * ε' * ‖x‖) := by nlinarith
    exact le_of_mul_le_mul_left this h0

end GaussianLean
