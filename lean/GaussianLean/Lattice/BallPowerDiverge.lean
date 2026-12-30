import GaussianLean.Lattice.PowerShells
import GaussianLean.Lattice.LogGrowthIntegrals

/-!
# Divergence of `∫_{|x|<R}(1+|x|)^{-2γ}` for `2γ ≤ d`

`tendsto_integral_ball_wpow_atTop`: for `0 ≤ γ` and `2γ ≤ d = dim E`, `∫_{B(0,R)}(1+|x|)^{-2γ} dμ → ∞` as `R → ∞`
(the case `2γ < d` from `integral_wpow_tendsto_atTop`, the borderline `2γ = d` from
`tendsto_integral_annulus_wpow_atTop`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace GaussianLean

open MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **`∫_{|x|<R}(1+|x|)^{-2γ} dμ → ∞`** as `R → ∞` when `0 ≤ γ` and `2γ ≤ dim E`. -/
theorem tendsto_integral_ball_wpow_atTop {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ Module.finrank ℝ E) :
    Tendsto (fun R : ℝ => ∫ x in ball (0 : E) R, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ) atTop atTop := by
  have hint : ∀ R, IntegrableOn (fun x : E => (1 + ‖x‖) ^ (-(2 * γ))) (ball 0 R) μ := fun R =>
    ((continuous_wpow (2 * γ)).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  have hmono : ∀ R (S : Set E), S ⊆ ball 0 R →
      ∫ x in S, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ ≤ ∫ x in ball (0 : E) R, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ := fun R S hS =>
    setIntegral_mono_set (hint R) (Eventually.of_forall fun x => wpow_nonneg _ x)
      (Eventually.of_forall hS)
  rcases hγd.lt_or_eq with h | h
  · have ht := (integral_wpow_tendsto_atTop μ hγ h).comp (tendsto_id.atTop_div_const two_pos)
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [eventually_gt_atTop 0] with R hR
    refine hmono R _ fun x hx => ?_
    rw [mem_ball_zero_iff]
    have := hx.2; simp only [id] at this; linarith
  · have ht := tendsto_integral_annulus_wpow_atTop (E := E) μ
    rw [← h] at ht
    exact tendsto_atTop_mono (fun R => hmono R (annulus 1 R) fun x hx =>
      mem_ball_zero_iff.2 (show ‖x‖ ∈ Ico (1 : ℝ) R from hx).2) ht

end GaussianLean
