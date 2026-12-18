import GaussianLean.Traces.RepresentationParts

/-!
# A square-root factor of a positive definite matrix

`exists_factor_of_posDef`: a real positive definite `S` is `W Wᵀ` with `W` invertible (`W` the inverse of the
symmetric inverse square root of `exists_inv_sqrt`).
-/

namespace GaussianLean

open Matrix

variable {n : ℕ}

/-- **Factor of a positive definite matrix**: `S = W Wᵀ` with `det W` a unit. -/
theorem exists_factor_of_posDef (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    ∃ W : Matrix (Fin n) (Fin n) ℝ, IsUnit W.det ∧ W * Wᵀ = S := by
  obtain ⟨V, hVt, hV⟩ := exists_inv_sqrt S hS
  have hu : IsUnit V.det := by
    have h := congrArg Matrix.det hV
    rw [det_mul, det_mul, det_one] at h
    exact IsUnit.of_mul_eq_one (S.det * V.det) (by rw [← h]; ring)
  refine ⟨V⁻¹, (isUnit_nonsing_inv_det V hu), ?_⟩
  rw [transpose_nonsing_inv, hVt]
  calc V⁻¹ * V⁻¹ = V⁻¹ * (V * S * V) * V⁻¹ := by rw [hV, Matrix.mul_one]
    _ = (V⁻¹ * V) * S * (V * V⁻¹) := by simp only [Matrix.mul_assoc]
    _ = S := by rw [nonsing_inv_mul _ hu, mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_one]

end GaussianLean
