import Mathlib

/-!
# A positive function with a relative derivative bound grows at most exponentially

* `GaussianLean.le_mul_exp_of_norm_fderiv_le_mul`: if `g > 0` on a convex set `S`, differentiable there with
  `‖g'(t)‖ ≤ K g(t)`, then `g(t) ≤ g(e) exp(K‖t - e‖)` for `e, t ∈ S` (mean value theorem for `log g`).
-/

namespace GaussianLean

open Real

theorem le_mul_exp_of_norm_fderiv_le_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (hS : Convex ℝ S) {g : E → ℝ} {g' : E → E →L[ℝ] ℝ} {K : ℝ} (hpos : ∀ t ∈ S, 0 < g t)
    (hd : ∀ t ∈ S, HasFDerivAt g (g' t) t) (hb : ∀ t ∈ S, ‖g' t‖ ≤ K * g t) {e t : E} (he : e ∈ S)
    (ht : t ∈ S) : g t ≤ g e * exp (K * ‖t - e‖) := by
  have hlog : ∀ y ∈ S, HasFDerivWithinAt (fun z => Real.log (g z)) ((g y)⁻¹ • g' y) S y := fun y hy => by
    have := (hd y hy).log (hpos y hy).ne'
    exact this.hasFDerivWithinAt
  have hbd : ∀ y ∈ S, ‖(g y)⁻¹ • g' y‖ ≤ K := fun y hy => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hpos y hy)]
    rw [inv_mul_le_iff₀ (hpos y hy)]
    linarith [hb y hy]
  have hmv := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hlog hbd he ht
  rw [Real.norm_eq_abs] at hmv
  have h1 : Real.log (g t) ≤ Real.log (g e) + K * ‖t - e‖ := by linarith [le_abs_self (Real.log (g t) - Real.log (g e))]
  calc g t = exp (Real.log (g t)) := (exp_log (hpos t ht)).symm
    _ ≤ exp (Real.log (g e) + K * ‖t - e‖) := exp_le_exp.2 h1
    _ = g e * exp (K * ‖t - e‖) := by rw [exp_add, exp_log (hpos e he)]

end GaussianLean
