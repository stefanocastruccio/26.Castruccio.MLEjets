import Mathlib

/-!
# Radial profiles shifted by a small radius

For an additive Haar measure `μ` on a finite-dimensional real normed space:

* `lintegral_comp_smul_addHaar`: `∫⁻ f(Ω·y) dμ = |Ω^d|⁻¹ ∫⁻ f dμ` (`Ω ≠ 0`, `f` measurable), the lower-integral
  version of `integral_comp_smul`;
* `tendsto_lintegral_radial_shift`: for an antitone continuous profile `κ : ℝ → ℝ≥0∞` with
  `∫⁻ κ((|y|-1)₊) < ∞`, `∫⁻ κ((|y|-a)₊) dy → ∫⁻ κ(|y|) dy` as `a → 0` (dominated convergence, dominated by the
  `a = 1` profile). In `prop:density`(a) (`supp/part2.tex`) this is the step
  `∫κ((|y|-r_n)₊)dy = Ω^{-d}(2π)^d{1+o(1)}` as `Ωr_n → 0`.
-/

namespace GaussianLean

open MeasureTheory Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Scaling of lower integrals under an additive Haar measure. -/
theorem lintegral_comp_smul_addHaar {f : E → ℝ≥0∞} (hf : Measurable f) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    ∫⁻ y, f (Ω • y) ∂μ = ENNReal.ofReal |(Ω ^ finrank ℝ E)⁻¹| * ∫⁻ y, f y ∂μ := by
  rw [← lintegral_map hf (measurable_const_smul Ω), Measure.map_addHaar_smul μ hΩ,
    lintegral_smul_measure, smul_eq_mul]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **Shifted radial profiles.** If `κ` is antitone and continuous and `∫⁻ κ((|y|-1)₊) < ∞`, then
`∫⁻ κ((|y|-a)₊) dy → ∫⁻ κ(|y|) dy` as `a → 0`. -/
theorem tendsto_lintegral_radial_shift (κ : ℝ → ℝ≥0∞) (hκ : Antitone κ) (hκc : Continuous κ)
    (hfin : ∫⁻ y, κ (max (‖y‖ - 1) 0) ∂μ ≠ ∞) :
    Tendsto (fun a : ℝ => ∫⁻ y, κ (max (‖y‖ - a) 0) ∂μ) (𝓝 0) (𝓝 (∫⁻ y, κ ‖y‖ ∂μ)) := by
  have hmeas : ∀ a : ℝ, Measurable fun y : E => κ (max (‖y‖ - a) 0) := fun a =>
    hκ.measurable.comp ((continuous_norm.sub continuous_const).max continuous_const).measurable
  refine tendsto_lintegral_filter_of_dominated_convergence (fun y => κ (max (‖y‖ - 1) 0))
    (Eventually.of_forall hmeas) ?_ hfin (Eventually.of_forall fun y => ?_)
  · have : ∀ᶠ a : ℝ in 𝓝 0, a ≤ 1 := eventually_le_nhds (by norm_num)
    filter_upwards [this] with a ha
    exact Eventually.of_forall fun y => hκ (max_le_max (by linarith) le_rfl)
  · have h1 : Tendsto (fun a : ℝ => max (‖y‖ - a) 0) (𝓝 0) (𝓝 (max (‖y‖ - 0) 0)) :=
      ((tendsto_const_nhds.sub tendsto_id).max tendsto_const_nhds)
    rw [sub_zero, max_eq_left (norm_nonneg y)] at h1
    exact (hκc.tendsto _).comp h1

end GaussianLean
