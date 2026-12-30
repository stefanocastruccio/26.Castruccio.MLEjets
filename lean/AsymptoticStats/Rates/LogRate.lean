import Mathlib
import AsymptoticStats.Rates.StochasticOrder

/-!
# Rates are preserved by the logarithm at a positive point

`isBigOP_log_sub`: if `X_N - c = O_P(r_N)` with `c > 0` and `r_N → 0`, then `log X_N - log c = O_P(r_N)`.
(Used to pass from a pilot `μ̂_0` of a positive microergodic coefficient `μ_0` to the pilot `log μ̂_0` of a
log-parametrization, e.g. `ϑ = log(C_ν φ)` for the Matérn family.)

* `abs_log_sub_log_le`: `|log x - log c| ≤ 2|x - c|/c` for `|x - c| ≤ c/2`, `c > 0`.
-/

open MeasureTheory Filter Asymptotics
open scoped ENNReal Topology

namespace AsymptoticStats

/-- `|log x - log c| ≤ 2|x - c|/c` for `|x - c| ≤ c/2`, `c > 0`. -/
lemma abs_log_sub_log_le {x c : ℝ} (hc : 0 < c) (hx : |x - c| ≤ c / 2) :
    |Real.log x - Real.log c| ≤ 2 / c * |x - c| := by
  have hx' := abs_le.1 hx
  have hx0 : 0 < x := by linarith
  have hy : 0 < x / c := div_pos hx0 hc
  have e : Real.log x - Real.log c = Real.log (x / c) := (Real.log_div hx0.ne' hc.ne').symm
  rw [e]
  have h1 : Real.log (x / c) ≤ x / c - 1 := Real.log_le_sub_one_of_pos hy
  have h2 : Real.log (c / x) ≤ c / x - 1 := Real.log_le_sub_one_of_pos (div_pos hc hx0)
  have h3 : Real.log (c / x) = -Real.log (x / c) := by
    rw [← Real.log_inv, inv_div]
  rw [h3] at h2
  have e1 : x / c - 1 = (x - c) / c := by field_simp
  have e2 : c / x - 1 = -((x - c) / x) := by field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have hxc : c / 2 ≤ x := by linarith
  have h4 : |(x - c) / x| ≤ 2 / c * |x - c| := by
    rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    have : 2 / c * |x - c| * x ≥ 2 / c * |x - c| * (c / 2) :=
      mul_le_mul_of_nonneg_left hxc (by positivity)
    have e3 : 2 / c * |x - c| * (c / 2) = |x - c| := by field_simp
    linarith
  have h5 : |(x - c) / c| ≤ 2 / c * |x - c| := by
    rw [abs_div, abs_of_pos hc, div_eq_inv_mul]
    have : c⁻¹ ≤ 2 / c := by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hc.le
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  rw [abs_le]
  constructor
  · have := (abs_le.1 h4).1; linarith
  · have := (abs_le.1 h5).2; linarith

variable {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}

/-- **Log transfer of a rate**: `X_N - c = O_P(r_N)`, `c > 0`, `r_N → 0` give `log X_N - log c = O_P(r_N)`. -/
theorem isBigOP_log_sub {X : ∀ N, Ω N → ℝ} {c : ℝ} (hc : 0 < c) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hX : IsBigOP P atTop (fun N ω => X N ω - c) r) :
    IsBigOP P atTop (fun N ω => Real.log (X N ω) - Real.log c) r := by
  have hlo : IsLittleOP P atTop (fun N ω => X N ω - c) 1 := by
    refine hX.trans_isLittleO ?_
    exact (isLittleO_one_iff ℝ).2 hr
  intro δ hδ
  obtain ⟨M, hM⟩ := hX (δ / 2) (ENNReal.half_pos hδ.ne')
  have hc2 : (0 : ℝ) < c / 2 := by positivity
  have hsmall := (isLittleOP_iff.1 hlo) (c / 2) hc2 (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨2 / c * max M 0, ?_⟩
  filter_upwards [hM, hsmall] with N h1 h2
  calc P N {ω | 2 / c * max M 0 * ‖r N‖ < ‖Real.log (X N ω) - Real.log c‖}
      ≤ P N ({ω | M * ‖r N‖ < ‖X N ω - c‖} ∪ {ω | c / 2 * ‖(1 : ℕ → ℝ) N‖ < ‖X N ω - c‖}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hω ⊢
        by_contra hcon
        push Not at hcon
        have hl := abs_log_sub_log_le hc hcon.2
        have : |X N ω - c| ≤ max M 0 * |r N| :=
          hcon.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        have : 2 / c * |X N ω - c| ≤ 2 / c * (max M 0 * |r N|) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        linarith
    _ ≤ P N {ω | M * ‖r N‖ < ‖X N ω - c‖} + P N {ω | c / 2 * ‖(1 : ℕ → ℝ) N‖ < ‖X N ω - c‖} :=
        measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add h1 h2
    _ = δ := ENNReal.add_halves δ

end AsymptoticStats
