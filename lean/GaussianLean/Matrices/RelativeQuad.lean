import GaussianLean.Matrices.BlockEigen
import GaussianLean.Traces.InverseBlocks

/-!
# Relative quadratic-form bounds after diagonal normalization

If `|vᵀ(I - J)v| ≤ θ vᵀJv` for all `v`, with `J ⪰ 0`, `0 ≤ θ < 1` and `I_aa > 0`, then with
`Δ = diag(I_aa^{-1/2})`, `|wᵀΔ(I - J)Δw| ≤ θ q (1-θ)⁻¹ |w|²` (`normalized_quad_le_of_rel`): `X = ΔJΔ ⪰ 0` has
`X_aa = J_aa/I_aa ≤ (1-θ)⁻¹`, and `wᵀXw ≤ q max_a X_aa |w|²` (`psd_quad_le_of_diag_le`). Used for
`prop:density`(c) of the MLE-jets paper (`‖Δ(I_n - J^ρ_n)Δ‖_op ≤ 2qθ`). Class 1.
-/

namespace GaussianLean

open Matrix

variable {q : ℕ}

/-- **Normalized relative bound.** -/
theorem normalized_quad_le_of_rel {I J : Matrix (Fin q) (Fin q) ℝ} (hJ : J.PosSemidef) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < 1) (hrel : ∀ v : Fin q → ℝ, |v ⬝ᵥ ((I - J) *ᵥ v)| ≤ θ * (v ⬝ᵥ (J *ᵥ v)))
    (hI : ∀ a, 0 < I a a) (w : Fin q → ℝ) :
    |w ⬝ᵥ ((diagonal (fun a => (Real.sqrt (I a a))⁻¹) * (I - J) * diagonal (fun a => (Real.sqrt (I a a))⁻¹))
      *ᵥ w)| ≤ θ * (q * (1 - θ)⁻¹) * ∑ a, w a ^ 2 := by
  set d : Fin q → ℝ := fun a => (Real.sqrt (I a a))⁻¹
  set D := diagonal d
  have hDt : Dᵀ = D := diagonal_transpose d
  have hX : (Dᵀ * J * D).PosSemidef := posSemidef_congr' hJ D
  have hdiag : ∀ a, (Dᵀ * J * D) a a ≤ (1 - θ)⁻¹ := fun a => by
    have hr := hrel (Pi.single a 1)
    simp only [mulVec_single_one, single_one_dotProduct] at hr
    simp only [col_apply] at hr
    have hJa : 0 ≤ J a a := hJ.diag_nonneg
    have hIa : (1 - θ) * J a a ≤ I a a := by
      have := (abs_le.1 hr).1; rw [Matrix.sub_apply] at this; nlinarith
    rw [hDt]
    simp only [D, diagonal_mul, mul_diagonal, d]
    have hs : Real.sqrt (I a a) ^ 2 = I a a := Real.sq_sqrt (hI a).le
    have hspos : 0 < Real.sqrt (I a a) := Real.sqrt_pos.2 (hI a)
    rw [show (Real.sqrt (I a a))⁻¹ * J a a * (Real.sqrt (I a a))⁻¹ = J a a / Real.sqrt (I a a) ^ 2 by
      field_simp, hs]
    rw [div_le_iff₀ (hI a)]
    have h1θ : 0 < 1 - θ := by linarith
    rw [inv_mul_eq_div, le_div_iff₀ h1θ]; linarith
  have hq := psd_quad_le_of_diag_le hX hdiag w
  have e : D * (I - J) * D = Dᵀ * (I - J) * D := by rw [hDt]
  rw [e, dotProduct_compress]
  calc |(D *ᵥ w) ⬝ᵥ ((I - J) *ᵥ (D *ᵥ w))| ≤ θ * ((D *ᵥ w) ⬝ᵥ (J *ᵥ (D *ᵥ w))) := hrel _
    _ = θ * (w ⬝ᵥ ((Dᵀ * J * D) *ᵥ w)) := by rw [dotProduct_compress]
    _ ≤ θ * (q * (1 - θ)⁻¹ * ∑ a, w a ^ 2) := mul_le_mul_of_nonneg_left hq hθ0
    _ = θ * (q * (1 - θ)⁻¹) * ∑ a, w a ^ 2 := by ring

end GaussianLean
