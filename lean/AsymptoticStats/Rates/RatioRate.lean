import Mathlib
import AsymptoticStats.Rates.LogRate

/-!
# Rates of a ratio at a positive denominator

`isBigOP_div_sub`: if `X_N - c = O_P(r_N)` with `c > 0`, `r_N → 0`, `|r_N| ≤ |s_N|` eventually, and
`Y_N - a = O_P(s_N)`, then `Y_N/X_N - a/c = O_P(s_N)`. (Used to pass from the companion estimates `(μ̂_0, μ̂_1)` to
a pilot of a ratio of coefficients, e.g. the Matérn range `α² = α_r² - μ_1/(pμ_0)`.)

* `abs_div_sub_div_le`: `|y/x - a/c| ≤ (2/c)|y - a| + (2|a|/c²)|x - c|` for `|x - c| ≤ c/2`, `c > 0`.
-/

open MeasureTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

namespace AsymptoticStats

lemma abs_div_sub_div_le {x y a c : ℝ} (hc : 0 < c) (hx : |x - c| ≤ c / 2) :
    |y / x - a / c| ≤ 2 / c * |y - a| + 2 * |a| / c ^ 2 * |x - c| := by
  have hx2 : c / 2 ≤ x := by linarith [(abs_le.1 hx).1]
  have hx0 : 0 < x := by linarith
  have e : y / x - a / c = (c * (y - a) - a * (x - c)) / (x * c) := by field_simp; ring
  have hnum : |c * (y - a) - a * (x - c)| ≤ c * |y - a| + |a| * |x - c| := by
    calc |c * (y - a) - a * (x - c)| ≤ |c * (y - a)| + |a * (x - c)| := abs_sub _ _
      _ = c * |y - a| + |a| * |x - c| := by rw [abs_mul, abs_mul, abs_of_pos hc]
  have hxc : 0 < x * c := mul_pos hx0 hc
  rw [e, abs_div, abs_of_pos hxc, div_le_iff₀ hxc]
  have hS : 0 ≤ c * |y - a| + |a| * |x - c| := by positivity
  have h1 : (2 / c * |y - a| + 2 * |a| / c ^ 2 * |x - c|) * (x * c) =
      (c * |y - a| + |a| * |x - c|) * (2 * x / c) := by field_simp
  have h2 : 1 ≤ 2 * x / c := by rw [le_div_iff₀ hc]; linarith
  rw [h1]
  nlinarith

variable {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}

/-- **Ratio transfer of a rate**: `X_N - c = O_P(r_N)`, `c > 0`, `r_N → 0`, `|r_N| ≤ |s_N|` eventually, and
`Y_N - a = O_P(s_N)` give `Y_N/X_N - a/c = O_P(s_N)`. -/
theorem isBigOP_div_sub {X Y : ∀ N, Ω N → ℝ} {a c : ℝ} (hc : 0 < c) {r s : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hrs : ∀ᶠ N in atTop, |r N| ≤ |s N|)
    (hX : IsBigOP P atTop (fun N ω => X N ω - c) r) (hY : IsBigOP P atTop (fun N ω => Y N ω - a) s) :
    IsBigOP P atTop (fun N ω => Y N ω / X N ω - a / c) s := by
  have hlo : IsLittleOP P atTop (fun N ω => X N ω - c) 1 := by
    refine hX.trans_isLittleO ?_
    exact (isLittleO_one_iff ℝ).2 hr
  intro δ hδ
  have hδ3 : 0 < δ / 3 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨Mx, hMx⟩ := hX (δ / 3) hδ3
  obtain ⟨My, hMy⟩ := hY (δ / 3) hδ3
  have hc2 : (0 : ℝ) < c / 2 := by positivity
  have hsmall := (isLittleOP_iff.1 hlo) (c / 2) hc2 (δ / 3) hδ3
  refine ⟨2 / c * max My 0 + 2 * |a| / c ^ 2 * max Mx 0, ?_⟩
  filter_upwards [hMx, hMy, hsmall, hrs] with N h1 h2 h3 h4
  calc P N {ω | (2 / c * max My 0 + 2 * |a| / c ^ 2 * max Mx 0) * ‖s N‖ < ‖Y N ω / X N ω - a / c‖}
      ≤ P N (({ω | Mx * ‖r N‖ < ‖X N ω - c‖} ∪ {ω | My * ‖s N‖ < ‖Y N ω - a‖}) ∪
          {ω | c / 2 * ‖(1 : ℕ → ℝ) N‖ < ‖X N ω - c‖}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hω ⊢
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨hx1, hy1⟩, hx2⟩ := hcon
        have hl := abs_div_sub_div_le (y := Y N ω) (a := a) hc hx2
        have hxr : |X N ω - c| ≤ max Mx 0 * |s N| :=
          hx1.trans (by
            calc Mx * |r N| ≤ max Mx 0 * |r N| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
              _ ≤ max Mx 0 * |s N| := mul_le_mul_of_nonneg_left h4 (le_max_right _ _))
        have hyr : |Y N ω - a| ≤ max My 0 * |s N| :=
          hy1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        have e1 : 2 / c * |Y N ω - a| ≤ 2 / c * (max My 0 * |s N|) :=
          mul_le_mul_of_nonneg_left hyr (by positivity)
        have e2 : 2 * |a| / c ^ 2 * |X N ω - c| ≤ 2 * |a| / c ^ 2 * (max Mx 0 * |s N|) :=
          mul_le_mul_of_nonneg_left hxr (by positivity)
        have : (2 / c * max My 0 + 2 * |a| / c ^ 2 * max Mx 0) * |s N| =
            2 / c * (max My 0 * |s N|) + 2 * |a| / c ^ 2 * (max Mx 0 * |s N|) := by ring
        linarith
    _ ≤ P N ({ω | Mx * ‖r N‖ < ‖X N ω - c‖} ∪ {ω | My * ‖s N‖ < ‖Y N ω - a‖}) +
          P N {ω | c / 2 * ‖(1 : ℕ → ℝ) N‖ < ‖X N ω - c‖} := measure_union_le _ _
    _ ≤ (P N {ω | Mx * ‖r N‖ < ‖X N ω - c‖} + P N {ω | My * ‖s N‖ < ‖Y N ω - a‖}) +
          P N {ω | c / 2 * ‖(1 : ℕ → ℝ) N‖ < ‖X N ω - c‖} := by gcongr; exact measure_union_le _ _
    _ ≤ δ / 3 + δ / 3 + δ / 3 := by gcongr
    _ = δ := ENNReal.add_thirds δ

end AsymptoticStats
