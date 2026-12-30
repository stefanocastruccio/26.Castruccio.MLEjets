import GaussianLean.Lattice.LogGrowthIntegrals

/-!
# The critical radial integral in `ℝ⁴` on a ball of any radius

* `integral_ball_scale_four`: `∫_{|x|<R}(t+|x|²)^{-2} = ∫_{|y|<1}(t/R²+|y|²)^{-2}` (`R > 0`).
* `abs_integral_ball_four_sub_log_le`: **`|∫_{|x|<R}(t+|x|²)^{-2} - π² log(R²/t)| ≤ 17π²/2`** for `0 < t ≤ R²`.
-/

namespace GaussianLean

open MeasureTheory Metric Set Real

local notation "E4" => EuclideanSpace ℝ (Fin 4)

lemma integral_ball_scale_four {t R : ℝ} (ht : 0 ≤ t) (hR : 0 < R) :
    ∫ x in ball (0 : E4) R, (t + ‖x‖ ^ 2) ^ (-(2 : ℝ)) =
      ∫ y in ball (0 : E4) 1, (t / R ^ 2 + ‖y‖ ^ 2) ^ (-(2 : ℝ)) := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have hc := Measure.integral_comp_smul (μ := (volume : Measure E4))
    ((ball (0 : E4) R).indicator fun x => (t + ‖x‖ ^ 2) ^ (-(2 : ℝ))) R
  rw [finrank_euclideanSpace_fin] at hc
  have hR4 : 0 < R ^ 4 := by positivity
  have hfun : (fun y : E4 => (ball (0 : E4) R).indicator (fun x => (t + ‖x‖ ^ 2) ^ (-(2 : ℝ))) (R • y)) =
      fun y => (R ^ 4)⁻¹ * (ball (0 : E4) 1).indicator (fun y => (t / R ^ 2 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) y := by
    funext y
    by_cases hy : ‖y‖ < 1
    · have h1 : R • y ∈ ball (0 : E4) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]; nlinarith [norm_nonneg y]
      rw [indicator_of_mem h1, indicator_of_mem (mem_ball_zero_iff.2 hy), norm_smul, Real.norm_of_nonneg hR.le]
      have e : t + (R * ‖y‖) ^ 2 = R ^ 2 * (t / R ^ 2 + ‖y‖ ^ 2) := by field_simp
      rw [e, mul_rpow (by positivity) (by positivity), ← rpow_natCast R 2, ← rpow_mul hR.le]
      rw [show (2:ℕ) * (-(2:ℝ)) = -4 by norm_num, rpow_neg hR.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
        rpow_natCast]
    · have h1 : R • y ∉ ball (0 : E4) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]; push Not at hy ⊢; nlinarith
      rw [indicator_of_notMem h1, indicator_of_notMem (by simpa using hy), mul_zero]
  rw [hfun, integral_const_mul, abs_of_pos (inv_pos.2 hR4), smul_eq_mul] at hc
  exact (mul_left_cancel₀ (inv_pos.2 hR4).ne' hc).symm

/-- **`|∫_{|x|<R}(t+|x|²)^{-2} - π² log(R²/t)| ≤ 17π²/2`** in `ℝ⁴`, for `0 < t ≤ R²`. -/
theorem abs_integral_ball_four_sub_log_le {t R : ℝ} (ht : 0 < t) (hR : 0 < R) (htR : t ≤ R ^ 2) :
    |(∫ x in ball (0 : E4) R, (t + ‖x‖ ^ 2) ^ (-(2 : ℝ))) - π ^ 2 * Real.log (R ^ 2 / t)| ≤ 17 * π ^ 2 / 2 := by
  have hs : (∫ x in ball (0 : E4) R, (t + ‖x‖ ^ 2) ^ (-(2 : ℝ))) =
      ∫ y in ball (0 : E4) 1, (t / R ^ 2 + ‖y‖ ^ 2) ^ (-(2 : ℝ)) := integral_ball_scale_four ht.le hR
  have hc0 : 0 < t / R ^ 2 := by positivity
  have hc1 : t / R ^ 2 ≤ 1 := (div_le_one (by positivity)).2 htR
  have h := abs_integral_ball_add_sq_sub_log_le (volume : Measure E4) hc0 hc1
  rw [finrank_euclideanSpace_fin, volume_real_ball_euclid_four] at h
  have e1 : -(((4 : ℕ) : ℝ) / 2) = -(2 : ℝ) := by norm_num
  have e2 : (1 : ℝ) / (t / R ^ 2) = R ^ 2 / t := by field_simp
  rw [e1, e2] at h
  rw [hs]
  convert h using 2
  · push_cast; ring
  · push_cast; ring
