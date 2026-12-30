import Mathlib

/-!
# A.e. measurability of parameter derivatives

* `aestronglyMeasurable_apply_of_hasFDerivAt`: if `p ↦ g(p,x)` has derivative `L x` at `p₀` for every `x` and `g(p,·)`
  is a.e. strongly measurable for `p` near `p₀`, then `x ↦ L x v` is a.e. strongly measurable (a.e. limit of the
  difference quotients along `p₀ + v/(k+1)`; the a.e. version of `measurable_apply_of_hasFDerivAt`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace GaussianLean

open MeasureTheory Filter Topology

/-- **A.e. measurability of a parameter derivative.** -/
theorem aestronglyMeasurable_apply_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : E → α → ℝ} {L : α → E →L[ℝ] ℝ} {p₀ : E}
    (hd : ∀ x, HasFDerivAt (fun p => g p x) (L x) p₀) (hm : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (g p) μ) (v : E) :
    AEStronglyMeasurable (fun x => L x v) μ := by
  have ht0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1))) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall fun k => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity⟩
  have hpt : Tendsto (fun k : ℕ => p₀ + (1 / ((k : ℝ) + 1)) • v) atTop (𝓝 p₀) := by
    have := tendsto_const_nhds (x := p₀) |>.add (ht0.smul_const v)
    simpa using this
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hpt.eventually hm)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun k x => (1 / (((k + K : ℕ) : ℝ) + 1))⁻¹ *
    (g (p₀ + (1 / (((k + K : ℕ) : ℝ) + 1)) • v) x - g p₀ x)) (fun k => ?_) (ae_of_all _ fun x => ?_)
  · exact ((hK (k + K) le_add_self).sub hm.self_of_nhds).const_mul _
  · have hda : HasDerivAt (fun t : ℝ => g (p₀ + t • v) x) (L x v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => p₀ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p₀
      have hd' : HasFDerivAt (fun p => g p x) (L x) (p₀ + (0 : ℝ) • v) := by simpa using hd x
      have := hd'.comp_hasDerivAt (0 : ℝ) h1
      simpa [Function.comp_def] using this
    have := (hasDerivAt_iff_tendsto_slope_zero.1 hda).comp (ht.comp (tendsto_add_atTop_nat K))
    simpa [Function.comp_def] using this

end GaussianLean
