import Mathlib
import GaussianLean.Lattice.CellSums

/-!
# Riemann sums over cells: ball volumes and weighted sums

For finitely many nodes `x_i ∈ ℝ^d` (sup norm) with measurable, pairwise disjoint cells `S_i`, each within
distance `r` of its node, the cell volumes `λ_i = |S_i|` are a finite form of `dω`:

* `sum_cellVol_le_ball`: `∑_{|x_i| ≤ A} λ_i ≤ (2(A+r))^d` (the cells lie in the sup-ball of radius `A + r`);
* `sum_cell_le_setIntegral`: if `S_i ⊆ U` (`|U| < ∞`), `g ≥ 0` integrable on `U` and `g(x_i) ≤ c g(ω)` on `S_i`, then
  `∑_i g(x_i)λ_i ≤ c∫_U g` (Lebesgue form of the general `GaussianLean.TaperGrid.cell_sum_le_vol`, `CellSums.lean`,
  which also gives the equal-volume `cell_sum_le`).
-/

namespace GaussianLean.CellVolumes

open MeasureTheory

variable {ι : Type*} {d : ℕ}

/-- **Ball volumes in finite form**: `∑_{|x_i| ≤ A} |S_i| ≤ (2(A+r))^d` for disjoint measurable cells within sup
distance `r` of their nodes. -/
theorem sum_cellVol_le_ball (s : Finset ι) (S : ι → Set (Fin d → ℝ)) (x : ι → Fin d → ℝ) {r A : ℝ}
    (hr : 0 ≤ r) (hA : 0 ≤ A) (hm : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Function.onFun Disjoint S))
    (hS : ∀ i, ∀ ω ∈ S i, ‖ω - x i‖ ≤ r) :
    ∑ i ∈ s.filter (fun i => ‖x i‖ ≤ A), (volume (S i)).toReal ≤ (2 * (A + r)) ^ d := by
  set t := s.filter (fun i => ‖x i‖ ≤ A)
  have hsub : ∀ i ∈ t, S i ⊆ Metric.closedBall (0 : Fin d → ℝ) (A + r) := fun i hi ω hω => by
    have hx := (Finset.mem_filter.1 hi).2
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖ω‖ = ‖(ω - x i) + x i‖ := by rw [sub_add_cancel]
      _ ≤ ‖ω - x i‖ + ‖x i‖ := norm_add_le _ _
      _ ≤ A + r := by linarith [hS i ω hω]
  have hU : (⋃ i ∈ t, S i) ⊆ Metric.closedBall (0 : Fin d → ℝ) (A + r) := Set.iUnion₂_subset hsub
  have hball : volume (Metric.closedBall (0 : Fin d → ℝ) (A + r)) = ENNReal.ofReal ((2 * (A + r)) ^ d) := by
    rw [Real.volume_pi_closedBall _ (by linarith), Fintype.card_fin]
  have hbt : volume (Metric.closedBall (0 : Fin d → ℝ) (A + r)) ≠ ⊤ := by rw [hball]; exact ENNReal.ofReal_ne_top
  have hfin : ∀ i ∈ t, volume (S i) ≠ ⊤ := fun i hi => ne_top_of_le_ne_top hbt (measure_mono (hsub i hi))
  rw [← ENNReal.toReal_sum hfin, ← measure_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hm i)]
  calc (volume (⋃ i ∈ t, S i)).toReal ≤ (volume (Metric.closedBall (0 : Fin d → ℝ) (A + r))).toReal :=
        ENNReal.toReal_mono hbt (measure_mono hU)
    _ = (2 * (A + r)) ^ d := by rw [hball, ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]

/-- **Riemann sums of a slowly varying function**: if the cells lie in `U` (`|U| < ∞`), `g ≥ 0` is integrable on
`U` and `g(x_i) ≤ c g(ω)` on `S_i` (`c ≥ 0`), then `∑_i g(x_i)|S_i| ≤ c∫_U g`. -/
theorem sum_cell_le_setIntegral (s : Finset ι) (S : ι → Set (Fin d → ℝ)) (x : ι → Fin d → ℝ)
    {U : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ} {c : ℝ} (hc : 0 ≤ c) (hm : ∀ i, MeasurableSet (S i))
    (hd : Pairwise (Function.onFun Disjoint S)) (hSU : ∀ i, S i ⊆ U)
    (hUf : volume U ≠ ⊤) (hg : IntegrableOn g U) (hg0 : ∀ ω, 0 ≤ g ω)
    (hgc : ∀ i, ∀ ω ∈ S i, g (x i) ≤ c * g ω) :
    ∑ i ∈ s, g (x i) * (volume (S i)).toReal ≤ c * ∫ ω in U, g ω :=
  GaussianLean.TaperGrid.cell_sum_le_vol volume s S (fun i _ => hm i) (fun i _ j _ hij => hd hij)
    (fun i _ => hSU i) (fun i _ => lt_of_le_of_lt (measure_mono (hSU i)) hUf.lt_top) hg0 hg _ hc
    (fun i _ => hgc i)

end GaussianLean.CellVolumes
