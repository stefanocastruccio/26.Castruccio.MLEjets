import Mathlib

/-!
# Differentiation under the integral within a convex set

Mathlib's `hasFDerivAt_integral_of_dominated_of_fderiv_le` differentiates `x ↦ ∫ F x a ∂μ` at an interior point,
from derivatives on a neighbourhood. Here the parameter ranges over a **convex set** `s` (possibly with empty
interior, e.g. a compact box or the affine parameter set of a nuisance), derivatives are taken **within `s`**, and the
conclusion is a derivative within `s` at any `x₀ ∈ s`:

* `hasFDerivWithinAt_integral_of_dominated_of_fderiv_le_convex`: if `x ↦ F x a` has derivative `F' x a` within `s`
  at every `x ∈ s` (for a.e. `a`), `‖F' x a‖ ≤ bound a` on `s` with `bound` integrable, `F x` a.e. measurable on `s`,
  `F x₀` integrable and `F' x₀` a.e. measurable, then `x ↦ ∫ F x a ∂μ` has derivative `∫ F' x₀ a ∂μ` within `s` at
  `x₀`.

The proof is that of Mathlib's `hasFDerivAt_integral_of_dominated_loc_of_lip'`: the mean value inequality on the
convex `s` gives the Lipschitz bound `‖F x a - F x₀ a‖ ≤ bound a ‖x - x₀‖`, and dominated convergence along `𝓝[s] x₀`
gives the derivative.
-/

open MeasureTheory Filter Topology Set

namespace GaussianLean

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Differentiation under the integral within a convex set** (dominated derivative). -/
theorem hasFDerivWithinAt_integral_of_dominated_of_fderiv_le_convex {F : H → α → E} {F' : H → α → H →L[ℝ] E}
    {s : Set H} (hs : Convex ℝ s) {x₀ : H} (hx₀ : x₀ ∈ s) {bound : α → ℝ}
    (hF_meas : ∀ x ∈ s, AEStronglyMeasurable (F x) μ) (hF_int : Integrable (F x₀) μ)
    (hF'_meas : AEStronglyMeasurable (F' x₀) μ) (h_bound : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖F' x a‖ ≤ bound a)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, ∀ x ∈ s, HasFDerivWithinAt (F · a) (F' x a) s x) :
    HasFDerivWithinAt (fun x => ∫ a, F x a ∂μ) (∫ a, F' x₀ a ∂μ) s x₀ := by
  have nneg : ∀ x, 0 ≤ ‖x - x₀‖⁻¹ := fun x => inv_nonneg.mpr (norm_nonneg _)
  set b : α → ℝ := fun a => |bound a|
  have b_int : Integrable b μ := bound_integrable.norm
  have b_nonneg : ∀ a, 0 ≤ b a := fun a => abs_nonneg _
  have h_lip : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖F x a - F x₀ a‖ ≤ b a * ‖x - x₀‖ := by
    filter_upwards [h_bound, h_diff] with a hb hd x hx
    exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := (F · a)) hd
      (fun y hy => (hb y hy).trans (le_abs_self _)) hx₀ hx
  have hF_int' : ∀ x ∈ s, Integrable (F x) μ := fun x hx => by
    have : ∀ᵐ a ∂μ, ‖F x₀ a - F x a‖ ≤ ‖x - x₀‖ * b a := by
      filter_upwards [h_lip] with a ha
      rw [norm_sub_rev, mul_comm]; exact ha x hx
    exact integrable_of_norm_sub_le (hF_meas x hx) hF_int (b_int.const_mul _) this
  have hF'_b : ∀ᵐ a ∂μ, ‖F' x₀ a‖ ≤ b a := by
    filter_upwards [h_bound] with a ha
    exact (ha x₀ hx₀).trans (le_abs_self _)
  have hF'_int : Integrable (F' x₀) μ := b_int.mono' hF'_meas hF'_b
  by_cases hE : CompleteSpace E; swap
  · rcases subsingleton_or_nontrivial H with hH | hH
    · have : Subsingleton (H →L[ℝ] E) := inferInstance
      have e : ∀ x, x = x₀ := fun x => Subsingleton.elim x x₀
      exact ((hasFDerivWithinAt_const (∫ a, F x₀ a ∂μ) x₀ s).congr (fun x _ => by rw [e x]) rfl).congr_fderiv
        (Subsingleton.elim _ _)
    · have : ¬(CompleteSpace (H →L[ℝ] E)) := by
        simpa [SeparatingDual.completeSpace_continuousLinearMap_iff] using hE
      simp only [integral_of_not_completeSpace hE, integral_of_not_completeSpace this]
      exact hasFDerivWithinAt_const 0 x₀ s
  have hs' : s ∈ 𝓝[s] x₀ := self_mem_nhdsWithin
  have : ∀ᶠ x in 𝓝[s] x₀, ‖x - x₀‖⁻¹ * ‖((∫ a, F x a ∂μ) - ∫ a, F x₀ a ∂μ) - (∫ a, F' x₀ a ∂μ) (x - x₀)‖ =
      ‖∫ a, ‖x - x₀‖⁻¹ • (F x a - F x₀ a - F' x₀ a (x - x₀)) ∂μ‖ := by
    filter_upwards [hs'] with x hx
    rw [← norm_smul_of_nonneg (nneg _), integral_smul, integral_sub, integral_sub,
      ← ContinuousLinearMap.integral_apply hF'_int]
    exacts [hF_int' x hx, hF_int, (hF_int' x hx).sub hF_int, hF'_int.apply_continuousLinearMap _]
  rw [hasFDerivWithinAt_iff_tendsto, tendsto_congr' this, ← tendsto_zero_iff_norm_tendsto_zero, ←
    show (∫ a : α, ‖x₀ - x₀‖⁻¹ • (F x₀ a - F x₀ a - (F' x₀ a) (x₀ - x₀)) ∂μ) = 0 by simp]
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun a => b a + ‖F' x₀ a‖)
  · filter_upwards [hs'] with x hx
    exact (((hF_meas x hx).sub (hF_meas x₀ hx₀)).sub (hF'_meas.apply_continuousLinearMap _)).const_smul _
  · filter_upwards [hs'] with x hx
    filter_upwards [h_lip] with a ha_bound
    replace ha_bound : ‖F x a - F x₀ a‖ ≤ b a * ‖x - x₀‖ := ha_bound x hx
    calc
      ‖‖x - x₀‖⁻¹ • (F x a - F x₀ a - F' x₀ a (x - x₀))‖ =
          ‖‖x - x₀‖⁻¹ • (F x a - F x₀ a) - ‖x - x₀‖⁻¹ • F' x₀ a (x - x₀)‖ := by rw [smul_sub]
      _ ≤ ‖‖x - x₀‖⁻¹ • (F x a - F x₀ a)‖ + ‖‖x - x₀‖⁻¹ • F' x₀ a (x - x₀)‖ := norm_sub_le _ _
      _ = ‖x - x₀‖⁻¹ * ‖F x a - F x₀ a‖ + ‖x - x₀‖⁻¹ * ‖F' x₀ a (x - x₀)‖ := by
        rw [norm_smul_of_nonneg, norm_smul_of_nonneg] <;> exact nneg _
      _ ≤ ‖x - x₀‖⁻¹ * (b a * ‖x - x₀‖) + ‖x - x₀‖⁻¹ * (‖F' x₀ a‖ * ‖x - x₀‖) := by
        gcongr; exact (F' x₀ a).le_opNorm _
      _ ≤ b a + ‖F' x₀ a‖ := ?_
    simp only [← div_eq_inv_mul]
    apply_rules [add_le_add, div_le_of_le_mul₀] <;> first | rfl | positivity
  · exact b_int.add hF'_int.norm
  · filter_upwards [h_diff] with a ha
    have ha := ha x₀ hx₀
    suffices Tendsto (fun x => ‖x - x₀‖⁻¹ • (F x a - F x₀ a - F' x₀ a (x - x₀))) (𝓝[s] x₀) (𝓝 0) by simpa
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun x => ‖x - x₀‖⁻¹ * ‖F x a - F x₀ a - F' x₀ a (x - x₀)‖) = fun x =>
        ‖‖x - x₀‖⁻¹ • (F x a - F x₀ a - F' x₀ a (x - x₀))‖ := by
      ext x
      rw [norm_smul_of_nonneg (nneg _)]
    rwa [hasFDerivWithinAt_iff_tendsto, this] at ha

end GaussianLean
