import Mathlib
import GaussianLean.HilbertSchmidt.Diagonal
/-!
# Operator square roots and the whitening identity (reduction step, piece C.1)

For a bounded operator `C` on a **complex** Hilbert space `H`, `H →L[ℂ] H` is a C⋆-algebra with the Loewner order
(`0 ≤ C ↔ C.IsPositive`), so Mathlib's continuous functional calculus gives `C^{1/2} = CFC.sqrt C` and, for `C`
positive and boundedly invertible (`IsStrictlyPositive C`), `C^{-1/2} = C ^ (-1/2 : ℝ)`. We prove

* `sqrt_mul_sqrt`, `isSelfAdjoint_sqrt`, `isPositive_sqrt`: `C^{1/2} C^{1/2} = C`, `C^{1/2}` is self-adjoint and
  positive (and so is `C^{-1/2}`: `isSelfAdjoint_invSqrt`, `isPositive_invSqrt`);
* `invSqrt_mul_sqrt`, `sqrt_mul_invSqrt`: `C^{-1/2}` is the inverse of `C^{1/2}`;
* `invSqrt_mul_self_mul_invSqrt`: `C^{-1/2} C C^{-1/2} = I`;
* `whitened_sub_one`: `C^{-1/2} C' C^{-1/2} - I = C^{-1/2} (C' - C) C^{-1/2}`;
* `isHilbertSchmidt_whitened_sub_one_iff`: `C^{-1/2} C' C^{-1/2} - I` is Hilbert–Schmidt iff `C' - C` is
  (`isHilbertSchmidt_whitened_iff` of `HilbertSchmidt/Diagonal.lean`, with `S = C^{-1/2}`, `S' = C^{1/2}` supplied);
* `isStrictlyPositive_of_coercive`: `C ≥ 0` with `c ‖x‖² ≤ re ⟪C x, x⟫` (`c > 0`) is boundedly invertible.

Mathlib's continuous functional calculus on `H →L[𝕜] H` is only available for `𝕜 = ℂ` (it needs a C⋆-algebra), so
the real case is not covered here; on the spectral side of the reduction (`ComparisonOperator/Compression.lean`) the whitened
operator `𝒯` is constructed directly, without square roots.
-/

namespace GaussianLean

open scoped InnerProductSpace NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `C^{1/2}`, via the continuous functional calculus. -/
noncomputable def sqrtOp (C : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt C

/-- `C^{-1/2}`, via the continuous functional calculus (`= (C^{1/2})⁻¹` if `C` is strictly positive). -/
noncomputable def invSqrtOp (C : H →L[ℂ] H) : H →L[ℂ] H := C ^ (-(1 / 2) : ℝ)

theorem sqrt_mul_sqrt {C : H →L[ℂ] H} (hC : C.IsPositive) : sqrtOp C * sqrtOp C = C :=
  CFC.sqrt_mul_sqrt_self C hC.nonneg

theorem isPositive_sqrt (C : H →L[ℂ] H) : (sqrtOp C).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.sqrt_nonneg C)

theorem isSelfAdjoint_sqrt (C : H →L[ℂ] H) : IsSelfAdjoint (sqrtOp C) :=
  (isPositive_sqrt C).isSelfAdjoint

theorem isPositive_invSqrt (C : H →L[ℂ] H) : (invSqrtOp C).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.1 CFC.rpow_nonneg

theorem isSelfAdjoint_invSqrt (C : H →L[ℂ] H) : IsSelfAdjoint (invSqrtOp C) :=
  (isPositive_invSqrt C).isSelfAdjoint

theorem sqrtOp_eq_rpow (C : H →L[ℂ] H) : sqrtOp C = C ^ (1 / 2 : ℝ) := CFC.sqrt_eq_rpow

theorem invSqrt_mul_sqrt {C : H →L[ℂ] H} (hC : IsStrictlyPositive C) :
    invSqrtOp C * sqrtOp C = 1 := by
  rw [sqrtOp_eq_rpow, invSqrtOp, ← CFC.rpow_add hC.isUnit]
  norm_num [CFC.rpow_zero C hC.nonneg]

theorem sqrt_mul_invSqrt {C : H →L[ℂ] H} (hC : IsStrictlyPositive C) :
    sqrtOp C * invSqrtOp C = 1 := by
  rw [sqrtOp_eq_rpow, invSqrtOp, ← CFC.rpow_add hC.isUnit]
  norm_num [CFC.rpow_zero C hC.nonneg]

/-- **Whitening.** `C^{-1/2} C C^{-1/2} = I`. -/
theorem invSqrt_mul_self_mul_invSqrt {C : H →L[ℂ] H} (hC : IsStrictlyPositive C) :
    invSqrtOp C * C * invSqrtOp C = 1 := by
  have h := sqrt_mul_sqrt (ContinuousLinearMap.nonneg_iff_isPositive.1 hC.nonneg)
  calc invSqrtOp C * C * invSqrtOp C = invSqrtOp C * (sqrtOp C * sqrtOp C) * invSqrtOp C := by rw [h]
    _ = (invSqrtOp C * sqrtOp C) * (sqrtOp C * invSqrtOp C) := by noncomm_ring
    _ = 1 := by rw [invSqrt_mul_sqrt hC, sqrt_mul_invSqrt hC, one_mul]

/-- `C^{-1/2} C' C^{-1/2} - I = C^{-1/2} (C' - C) C^{-1/2}`. -/
theorem whitened_sub_one {C : H →L[ℂ] H} (hC : IsStrictlyPositive C) (C' : H →L[ℂ] H) :
    invSqrtOp C * C' * invSqrtOp C - 1 = invSqrtOp C * (C' - C) * invSqrtOp C := by
  rw [mul_sub, sub_mul, invSqrt_mul_self_mul_invSqrt hC]

/-- **Feldman–Hájek condition (ii), whitened form.** `C^{-1/2} C' C^{-1/2} - I` is Hilbert–Schmidt iff `C' - C` is,
for `C` positive and boundedly invertible. -/
theorem isHilbertSchmidt_whitened_sub_one_iff {C : H →L[ℂ] H} (hC : IsStrictlyPositive C) (C' : H →L[ℂ] H) :
    IsHilbertSchmidt (invSqrtOp C * C' * invSqrtOp C - 1) ↔ IsHilbertSchmidt (C' - C) :=
  isHilbertSchmidt_whitened_iff (invSqrtOp C) (sqrtOp C) C C' (sqrt_mul_invSqrt hC) (invSqrt_mul_sqrt hC)
    (invSqrt_mul_self_mul_invSqrt hC)

/-- A positive operator bounded below (`c ‖x‖² ≤ re ⟪C x, x⟫`, `c > 0`) is strictly positive (boundedly
invertible). -/
theorem isStrictlyPositive_of_coercive {C : H →L[ℂ] H} (hC : C.IsPositive) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ x, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪C x, x⟫_ℂ) : IsStrictlyPositive C := by
  refine IsUnit.isStrictlyPositive ?_ hC.nonneg
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map C (c := ⟨c, hc.le⟩) hc fun x => ?_
  calc ‖x‖ ^ 2 * c = c * ‖x‖ ^ 2 := mul_comm _ _
    _ ≤ RCLike.re ⟪C x, x⟫_ℂ := hcoer x
    _ ≤ ‖⟪C x, x⟫_ℂ‖ := RCLike.re_le_norm _

end GaussianLean
