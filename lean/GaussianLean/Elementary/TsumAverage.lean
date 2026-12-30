import Mathlib

/-!
# Measurability of `tsum`s and bounds for weighted averages of series

* `aestronglyMeasurable_tsum`: for a countable index set, `x ↦ ∑' i, f i x` is a.e. strongly measurable when each
  `f i` is and the series converges a.e. (limit of the partial sums along an exhausting sequence of finsets).
* `tsum_avg_le`, `le_tsum_avg`: the weighted average `(∑' u_i v_i)/(∑' u_i)` (`u ≥ 0` summable, `∑' u > 0`,
  `u v` summable) lies between any lower and upper bounds of `v`.
-/

namespace GaussianLean

open MeasureTheory Filter Topology

section Meas

variable {α ι β : Type*} [MeasurableSpace α] {μ : Measure α} [Countable ι]
  [NormedAddCommGroup β]

/-- **A.e. strong measurability of a `tsum`** that converges a.e. -/
theorem aestronglyMeasurable_tsum {f : ι → α → β} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hs : ∀ᵐ x ∂μ, Summable fun i => f i x) : AEStronglyMeasurable (fun x => ∑' i, f i x) μ := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [tsum_empty]; exact aestronglyMeasurable_const
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  set F : ℕ → Finset ι := fun N => (Finset.range N).image e
  have hF : Tendsto F atTop atTop := by
    refine Filter.tendsto_atTop_finset_of_monotone (fun m n hmn => ?_) (fun i => ?_)
    · exact Finset.image_subset_image (Finset.range_subset_range.2 hmn)
    · obtain ⟨n, rfl⟩ := he i
      exact ⟨n + 1, Finset.mem_image.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), rfl⟩⟩
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun N x => ∑ i ∈ F N, f i x)
    (fun N => Finset.aestronglyMeasurable_fun_sum _ fun i _ => hf i) ?_
  filter_upwards [hs] with x hx
  exact hx.hasSum.comp hF

end Meas

section Avg

variable {ι : Type*}

/-- Upper bound for a weighted average of a series. -/
theorem tsum_avg_le {u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hus : Summable u) (huv : Summable fun i => u i * v i)
    (hpos : 0 < ∑' i, u i) {B : ℝ} (hB : ∀ i, v i ≤ B) : (∑' i, u i * v i) / ∑' i, u i ≤ B := by
  rw [div_le_iff₀ hpos, ← tsum_mul_left]
  exact huv.tsum_le_tsum (fun i => by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hB i) (hu i))
    (hus.mul_left B)

/-- Lower bound for a weighted average of a series. -/
theorem le_tsum_avg {u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hus : Summable u) (huv : Summable fun i => u i * v i)
    (hpos : 0 < ∑' i, u i) {A : ℝ} (hA : ∀ i, A ≤ v i) : A ≤ (∑' i, u i * v i) / ∑' i, u i := by
  rw [le_div_iff₀ hpos, ← tsum_mul_left]
  exact (hus.mul_left A).tsum_le_tsum
    (fun i => by rw [mul_comm A]; exact mul_le_mul_of_nonneg_left (hA i) (hu i)) huv

end Avg

end GaussianLean
