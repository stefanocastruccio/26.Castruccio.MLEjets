import Mathlib

/-!
# Real covariance of a complex statistic (`eq:far-real`)

For complex `X_k = U_k + i V_k` with `C_{kl} = E X_k \bar X_l` and `P_{kl} = E X_k X_l`, the real covariance of
`(U_k, V_k)` is `E U_k U_l, E V_k V_l = ½ Re(C_{kl} ± P_{kl})`, `E U_k V_l, E V_k U_l = ½ Im(P_{kl} ∓ C_{kl})`
(pointwise identities `realcov_*` below; the covariance identities follow by linearity of expectation).
After the normalization by `D_g` the real covariance is the block matrix
`N(Ĉ, P̂) = [[Re(Ĉ+P̂), Im(P̂-Ĉ)], [Im(P̂+Ĉ), Re(Ĉ-P̂)]]`, and in the `ℓ²` operator norm
`‖N - I‖ ≤ ‖Ĉ - I‖ + ‖P̂‖ ≤ 2(‖Ĉ - I‖ + ‖P̂‖)` (`far_real`), which is `eq:far-real` with the better constant `1`.
The point is that `N - I` acts on `(u, v)` as `z = u + iv ↦ (Ĉ - I) z + P̂ z̄`, read in real coordinates.
-/

namespace GaussianLean

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

/-- `E U_k U_l = ½ Re(C + P)`, pointwise: `Re x Re y = ½ Re(x ȳ + x y)`. -/
lemma realcov_uu (x y : ℂ) : x.re * y.re = (1 / 2) * (x * conj y + x * y).re := by
  simp [Complex.add_re, Complex.mul_re]; ring

/-- `E V_k V_l = ½ Re(C - P)`. -/
lemma realcov_vv (x y : ℂ) : x.im * y.im = (1 / 2) * (x * conj y - x * y).re := by
  simp [Complex.sub_re, Complex.mul_re]; ring

/-- `E U_k V_l = ½ Im(P - C)`. -/
lemma realcov_uv (x y : ℂ) : x.re * y.im = (1 / 2) * (x * y - x * conj y).im := by
  simp [Complex.sub_im, Complex.mul_im]; ring

/-- `E V_k U_l = ½ Im(P + C)`. -/
lemma realcov_vu (x y : ℂ) : x.im * y.re = (1 / 2) * (x * y + x * conj y).im := by
  simp [Complex.add_im, Complex.mul_im]; ring

variable {K : Type*} [Fintype K] [DecidableEq K]

set_option linter.unusedSectionVars false

/-- The real block matrix of `z ↦ X z + P z̄` in the coordinates `(Re z, Im z)`. -/
def realBlock (X P : Matrix K K ℂ) : Matrix (K ⊕ K) (K ⊕ K) ℝ :=
  fromBlocks ((X + P).map Complex.re) ((P - X).map Complex.im) ((X + P).map Complex.im) ((X - P).map Complex.re)

lemma realBlock_mulVec (X P : Matrix K K ℂ) (x : K ⊕ K → ℝ) (k : K) :
    let z : K → ℂ := fun j => ⟨x (Sum.inl j), x (Sum.inr j)⟩
    let w : K → ℂ := X *ᵥ z + P *ᵥ (fun j => conj (z j))
    (realBlock X P *ᵥ x) (Sum.inl k) = (w k).re ∧ (realBlock X P *ᵥ x) (Sum.inr k) = (w k).im := by
  intro z w
  simp only [w, z, realBlock, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.add_apply, Complex.add_re,
    Complex.add_im, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  constructor
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Norms of `x : ℝ^{K⊕K}` and of `z = x_u + i x_v`. -/
lemma norm_sq_sum_type (x : K ⊕ K → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (K ⊕ K))‖ ^ 2 = ∑ k, (x (Sum.inl k) ^ 2 + x (Sum.inr k) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_complex (z : K → ℂ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℂ K)‖ ^ 2 = ∑ k, ((z k).re ^ 2 + (z k).im ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.sq_norm, Complex.normSq_apply]; ring

/-- **`eq:far-real`, sharp form.** `‖realBlock X P‖ ≤ ‖X‖ + ‖P‖` in the `ℓ²` operator norms. -/
theorem norm_realBlock_le (X P : Matrix K K ℂ) : ‖realBlock X P‖ ≤ ‖X‖ + ‖P‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun x => ?_
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', toLpLin_apply]
  set y : K ⊕ K → ℝ := WithLp.ofLp x
  set z : K → ℂ := fun j => ⟨y (Sum.inl j), y (Sum.inr j)⟩
  set zb : K → ℂ := fun j => conj (z j)
  set w : K → ℂ := X *ᵥ z + P *ᵥ zb
  have hx : x = WithLp.toLp 2 y := rfl
  have h1 : ‖(WithLp.toLp 2 (realBlock X P *ᵥ y) : EuclideanSpace ℝ (K ⊕ K))‖ =
      ‖(WithLp.toLp 2 w : EuclideanSpace ℂ K)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_sum_type, norm_sq_complex]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨e1, e2⟩ := realBlock_mulVec X P y k
    rw [e1, e2]
  have h2 : ‖(WithLp.toLp 2 z : EuclideanSpace ℂ K)‖ = ‖x‖ := by
    rw [hx, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_sum_type, norm_sq_complex]
  have h3 : ‖(WithLp.toLp 2 zb : EuclideanSpace ℂ K)‖ = ‖x‖ := by
    rw [← h2, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_complex, norm_sq_complex]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [zb]
  rw [h1]
  calc ‖(WithLp.toLp 2 w : EuclideanSpace ℂ K)‖
      ≤ ‖(WithLp.toLp 2 (X *ᵥ z) : EuclideanSpace ℂ K)‖ + ‖(WithLp.toLp 2 (P *ᵥ zb) : EuclideanSpace ℂ K)‖ := by
        rw [show (WithLp.toLp 2 w : EuclideanSpace ℂ K) = WithLp.toLp 2 (X *ᵥ z) + WithLp.toLp 2 (P *ᵥ zb) from rfl]
        exact norm_add_le _ _
    _ ≤ ‖X‖ * ‖(WithLp.toLp 2 z : EuclideanSpace ℂ K)‖ + ‖P‖ * ‖(WithLp.toLp 2 zb : EuclideanSpace ℂ K)‖ :=
        add_le_add (l2_opNorm_mulVec X z) (l2_opNorm_mulVec P zb)
    _ = (‖X‖ + ‖P‖) * ‖x‖ := by rw [h2, h3]; ring

/-- The normalized real covariance `N(Ĉ, P̂)` of `(U_k, V_k)` (see the module docstring). -/
def realCov (C P : Matrix K K ℂ) : Matrix (K ⊕ K) (K ⊕ K) ℝ :=
  fromBlocks ((C + P).map Complex.re) ((P - C).map Complex.im) ((P + C).map Complex.im) ((C - P).map Complex.re)

/-- **`eq:far-real`.** `‖N(Ĉ, P̂) - I‖ ≤ ‖Ĉ - I‖ + ‖P̂‖ ≤ 2(‖Ĉ - I‖ + ‖P̂‖)`; with `Ĉ - I` replaced by `Ĉ` (no `I`'s)
for `A^ε`. -/
theorem far_real (C P : Matrix K K ℂ) :
    ‖realCov C P - 1‖ ≤ ‖C - 1‖ + ‖P‖ ∧ ‖realCov C P - 1‖ ≤ 2 * (‖C - 1‖ + ‖P‖) ∧
      ‖realCov C P‖ ≤ ‖C‖ + ‖P‖ := by
  have e : realCov C P - 1 = realBlock (C - 1) P := by
    ext (i | i) (j | j) <;>
      simp [realCov, realBlock, Matrix.one_apply, apply_ite Complex.re, apply_ite Complex.im] <;> ring
  have e' : realCov C P = realBlock C P := by
    ext (i | i) (j | j) <;> simp [realCov, realBlock, add_comm]
  have h := norm_realBlock_le (C - 1) P
  rw [← e] at h
  refine ⟨h, le_trans h ?_, ?_⟩
  · nlinarith [norm_nonneg (C - 1), norm_nonneg P]
  · rw [e']; exact norm_realBlock_le C P

end GaussianLean
