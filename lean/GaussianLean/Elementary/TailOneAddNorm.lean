import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Tails of `(1+|x|)^{-r}`

For `r > dim E`, `∫_{|x|>A} (1+|x|)^{-r} dμ → 0` as `A → ∞` (`μ` an additive Haar measure), by dominated convergence
from `integrable_one_add_norm`.
-/

open MeasureTheory Filter Topology

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Tails of `(1+|x|)^{-r}`**, `r > dim E`: `∫ 1_{|x|>A}(1+|x|)^{-r} dμ → 0` as `A → ∞`. -/
theorem tendsto_integral_tail_one_add_norm {r : ℝ} (hr : (Module.finrank ℝ E : ℝ) < r) :
    Tendsto (fun A : ℝ => ∫ x, Set.indicator {x : E | A < ‖x‖} (fun x => (1 + ‖x‖) ^ (-r)) x ∂μ) atTop
      (𝓝 0) := by
  have hint := integrable_one_add_norm (μ := μ) hr
  have h0 : ∫ _ : E, (0 : ℝ) ∂μ = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (1 + ‖x‖) ^ (-r)) ?_ ?_ hint ?_
  · exact Eventually.of_forall fun A =>
      hint.aestronglyMeasurable.indicator (measurableSet_lt measurable_const measurable_norm)
  · refine Eventually.of_forall fun A => ae_of_all _ fun x => ?_
    have hp : 0 ≤ (1 + ‖x‖) ^ (-r) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_eq_abs]
    by_cases hx : A < ‖x‖
    · rw [Set.indicator_of_mem (by exact hx), abs_of_nonneg hp]
    · rw [Set.indicator_of_notMem (by exact hx), abs_zero]; exact hp
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ‖x‖] with A hA
    rw [Set.indicator_of_notMem (by simpa using hA)]

end GaussianLean
