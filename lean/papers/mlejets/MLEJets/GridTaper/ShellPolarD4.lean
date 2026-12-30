import Mathlib

/-!
# Polar identity on the dyadic shell, `d = 4`

`∫_{|u| ≤ 1} |u|^{-4} 1_{|u| > 1/2} du = |S³| log 2 = 2π² log 2` (Mathlib polar coordinates
`MeasureTheory.integral_fun_norm_addHaar`, unit-ball volume `InnerProductSpace.volume_ball_of_dim_even`).

No `sorry`, no `axiom`.
-/

open MeasureTheory Set Metric Real

namespace Microergodic

theorem shell_integral_d4 :
    ∫ u in closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖u‖ ^ (-((4 : ℕ) : ℝ)) * ((if 1 / 2 < ‖u‖ then (1 : ℝ) else 0) * 1 ^ 2) = 2 * π ^ 2 * Real.log 2 := by
  set f : ℝ → ℝ := fun r => if r ≤ 1 then r ^ (-((4 : ℕ) : ℝ)) * (if 1 / 2 < r then 1 else 0) else 0
  have h1 : ∫ u in closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖u‖ ^ (-((4 : ℕ) : ℝ)) * ((if 1 / 2 < ‖u‖ then (1 : ℝ) else 0) * 1 ^ 2) = ∫ u : EuclideanSpace ℝ (Fin 4), f ‖u‖ := by
    rw [← integral_indicator measurableSet_closedBall]
    congr 1; funext u
    simp only [indicator, mem_closedBall, dist_zero_right, f, one_pow, mul_one]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 2 := by simp
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (ball 0 1) = π ^ 2 / 2 := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even hdim]
    simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ π ^ 2 / 2)]
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) - 1) • f y
      = Real.log 2 := by
    have hc : ∀ y ∈ Ioi (0 : ℝ), y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) - 1) • f y
        = (Ioc (1 / 2 : ℝ) 1).indicator (fun y => y⁻¹) y := by
      intro y hy
      have hy0 : 0 < y := hy
      simp only [finrank_euclideanSpace_fin, smul_eq_mul, f, indicator, mem_Ioc]
      rw [Real.rpow_neg hy0.le, Real.rpow_natCast]
      have hy3 : y ^ 3 ≠ 0 := pow_ne_zero 3 hy0.ne'
      have key : y ^ 3 * (y ^ 4)⁻¹ = y⁻¹ := by
        rw [show y ^ 4 = y ^ 3 * y by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hy3, one_mul]
      split_ifs <;> first
        | rfl | (simp only [mul_zero, zero_mul]; done) | (exfalso; tauto) | (exfalso; linarith)
        | (simp only [mul_one]; exact key) | (simp only [mul_one, inv_pow] at *; exact key)
        | (norm_num at *; linarith) | (exfalso; norm_num at *; linarith)
    rw [setIntegral_congr_fun measurableSet_Ioi hc, setIntegral_indicator measurableSet_Ioc,
      show Ioi (0 : ℝ) ∩ Ioc (1 / 2) 1 = Ioc (1 / 2) 1 by
        ext y; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; constructor
        · exact fun h => h.2
        · exact fun h => ⟨by linarith [h.1], h⟩,
      ← intervalIntegral.integral_of_le (by norm_num), integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  rw [h1, integral_fun_norm_addHaar volume f, hrad, hvol]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  push_cast; ring

end Microergodic
