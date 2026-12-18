import Mathlib

/-!
# Set integrals of squares under pointwise envelope bounds

* `setIntegral_sq_add_sq_le`: if `|r| ≤ m ≤ B` on a set `s` of finite measure, then
  `∫_s (r² + m²) ≤ 2B²μ(s)` (no integrability needed: a non-integrable integrand has integral `0`).
* `setIntegral_sq_add_sq_le_ball`: the same on `s ∩ B̄(0,A)` in `ℝ^d` (sup norm), with `μ(B̄(0,A)) = (2A)^d`:
  `∫_{s∩B̄(0,A)} (r² + m²) ≤ 2B²(2A)^d`.
-/

namespace GaussianLean

open MeasureTheory

/-- If `|r| ≤ m ≤ B` on `s`, `μ s < ∞`, then `∫_s (r² + m²) dμ ≤ 2B²μ(s)`. -/
theorem setIntegral_sq_add_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {r m : α → ℝ} {B : ℝ} (hs : μ s < ⊤) (hr : ∀ x ∈ s, |r x| ≤ m x) (hm : ∀ x ∈ s, m x ≤ B) :
    ∫ x in s, (r x ^ 2 + m x ^ 2) ∂μ ≤ 2 * B ^ 2 * μ.real s := by
  have hpt : ∀ x ∈ s, ‖r x ^ 2 + m x ^ 2‖ ≤ 2 * B ^ 2 := by
    intro x hx
    have h1 := hr x hx
    have h2 := hm x hx
    have h0 : 0 ≤ m x := (abs_nonneg _).trans h1
    have hr2 : r x ^ 2 ≤ m x ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hm2 : m x ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ h0 h2 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_setIntegral_le_of_norm_le_const hs hpt))

/-- On `s ∩ B̄(0,A) ⊂ ℝ^d` (sup norm): if `|r| ≤ m ≤ B` there, `∫_{s∩B̄(0,A)} (r² + m²) ≤ 2B²(2A)^d`. -/
theorem setIntegral_sq_add_sq_le_ball {d : ℕ} {s : Set (Fin d → ℝ)} {r m : (Fin d → ℝ) → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hr : ∀ x ∈ s ∩ Metric.closedBall 0 A, |r x| ≤ m x)
    (hm : ∀ x ∈ s ∩ Metric.closedBall 0 A, m x ≤ B) :
    ∫ x in s ∩ Metric.closedBall 0 A, (r x ^ 2 + m x ^ 2) ≤ 2 * B ^ 2 * (2 * A) ^ d := by
  have hball : volume (Metric.closedBall (0 : Fin d → ℝ) A) = ENNReal.ofReal ((2 * A) ^ d) := by
    rw [Real.volume_pi_closedBall 0 hA, Fintype.card_fin]
  have hfin : volume (s ∩ Metric.closedBall (0 : Fin d → ℝ) A) < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt (by rw [hball]; exact ENNReal.ofReal_lt_top)
  refine (setIntegral_sq_add_sq_le hfin hr hm).trans ?_
  have hB : 0 ≤ 2 * B ^ 2 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hB
  have : volume.real (s ∩ Metric.closedBall (0 : Fin d → ℝ) A) ≤ volume.real (Metric.closedBall (0 : Fin d → ℝ) A) :=
    measureReal_mono Set.inter_subset_right (by rw [hball]; exact ENNReal.ofReal_ne_top)
  refine this.trans_eq ?_
  rw [Measure.real, hball, ENNReal.toReal_ofReal (by positivity)]

end GaussianLean
