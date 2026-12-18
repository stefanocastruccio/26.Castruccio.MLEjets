import Mathlib
import GaussianLean.Matrices.RealComplexCovariance

/-!
# Realification of complex matrices

`realify M = [[Re M, -Im M], [Im M, Re M]]`, the real matrix of `z ↦ Mz` in the coordinates `(Re z, Im z)` (the case
`P = 0` of `GaussianLean.realBlock`), and `rvec z = (Re z, Im z)`. It is a ring homomorphism on products, turns `ᴴ`
into `ᵀ`, doubles the real part of the trace, and the real dot product of `rvec z, rvec w` is `Re⟨z, w⟩`. Used to
transfer the real trace inequalities for test vectors (`trace_proj_test_ge_gen`, `tv_gridsum_c`) to complex test
vectors (tapered exponentials, Construction 1).
-/

namespace GaussianLean

set_option linter.unusedSectionVars false

open Matrix

variable {ι : Type*} [Fintype ι]

/-- The real `2n × 2n` matrix of a complex `n × n` matrix. -/
def realify (M : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im) (M.map Complex.re)

/-- `realify` is the case `P = 0` of `realBlock` (`Matrices/RealComplexCovariance`), the real matrix of
`z ↦ Xz + Pz̄` (merge of round 27: one definition of the block form, two names for the two uses). -/
lemma realBlock_zero_right [DecidableEq ι] (X : Matrix ι ι ℂ) : realBlock X 0 = realify X := by
  ext (i | i) (j | j) <;> simp [realBlock, realify]

/-- `(Re z, Im z)`. -/
def rvec (z : ι → ℂ) : ι ⊕ ι → ℝ := Sum.elim (fun i => (z i).re) (fun i => (z i).im)

lemma map_re_mul (M N : Matrix ι ι ℂ) :
    (M * N).map Complex.re = M.map Complex.re * N.map Complex.re - M.map Complex.im * N.map Complex.im := by
  ext i j
  simp [Matrix.mul_apply, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]

lemma map_im_mul (M N : Matrix ι ι ℂ) :
    (M * N).map Complex.im = M.map Complex.re * N.map Complex.im + M.map Complex.im * N.map Complex.re := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]

theorem realify_mul (M N : Matrix ι ι ℂ) : realify (M * N) = realify M * realify N := by
  unfold realify
  rw [fromBlocks_multiply, map_re_mul, map_im_mul]
  congr 1 <;> (try simp only [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]) <;> abel

theorem realify_conjTranspose (M : Matrix ι ι ℂ) : realify Mᴴ = (realify M)ᵀ := by
  unfold realify
  rw [fromBlocks_transpose]
  congr 1; ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

theorem trace_realify [DecidableEq ι] (M : Matrix ι ι ℂ) : (realify M).trace = 2 * (M.trace).re := by
  unfold realify
  rw [trace_fromBlocks]
  simp [Matrix.trace, Complex.re_sum, two_mul]

theorem realify_mulVec (M : Matrix ι ι ℂ) (z : ι → ℂ) : realify M *ᵥ rvec z = rvec (M *ᵥ z) := by
  unfold realify rvec
  rw [fromBlocks_mulVec]
  ext (i | i) <;>
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Finset.sum_add_distrib, Function.comp_def, sub_eq_add_neg, add_comm]

theorem rvec_dot (z w : ι → ℂ) : rvec z ⬝ᵥ rvec w = (star z ⬝ᵥ w).re := by
  simp only [rvec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Complex.re_sum, Pi.star_apply,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem rvec_I_smul (z : ι → ℂ) : rvec (Complex.I • z) = Sum.elim (fun i => -(z i).im) (fun i => (z i).re) := by
  ext (i | i) <;> simp [rvec]

end GaussianLean
