import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Uniform margin of a compact set inside an open set

* `GaussianLean.exists_margin_of_compact`: if `K` is compact, `U` open and `K ⊆ U` (in a seminormed group), there is
  `δ > 0` with `x + y ∈ U` for all `x ∈ K`, `‖y‖ ≤ δ`.
* `GaussianLean.eventually_add_mem_of_compact`: hence, along any filter, perturbations `yₙ` with
  `sup ‖yₙ‖ → 0` eventually keep `K + yₙ` inside `U` (the margin `Θ + Δₙ[-√q,√q]^q ⊆ U'`).
-/

namespace GaussianLean

open Metric Filter

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Compact in open has a uniform margin**: `K + B̄(0,δ) ⊆ U` for some `δ > 0`. -/
theorem exists_margin_of_compact {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ, 0 < δ ∧ ∀ x ∈ K, ∀ y : E, ‖y‖ ≤ δ → x + y ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨δ, hδ, fun x hx y hy => hsub ?_⟩
  refine Metric.mem_cthickening_of_dist_le (x + y) x δ K hx ?_
  rw [dist_eq_norm, add_sub_cancel_left]; exact hy

/-- **Eventual margin**: if `‖y‖ ≤ εₙ` on `Sₙ` with `εₙ → 0` (in the form: for each `ε > 0`, eventually every
`y ∈ Sₙ` has `‖y‖ ≤ ε`), then eventually `K + Sₙ ⊆ U`. -/
theorem eventually_add_mem_of_compact {ι : Type*} {l : Filter ι} {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {S : ι → Set E}
    (hS : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ y ∈ S i, ‖y‖ ≤ ε) :
    ∀ᶠ i in l, ∀ x ∈ K, ∀ y ∈ S i, x + y ∈ U := by
  obtain ⟨δ, hδ, h⟩ := exists_margin_of_compact hK hU hKU
  filter_upwards [hS δ hδ] with i hi x hx y hy
  exact h x hx y (hi y hy)

end GaussianLean
