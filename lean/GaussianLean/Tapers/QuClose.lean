import GaussianLean.Tapers.CloseSplit

/-!
# Dyadic-shell summation of band-`L²` bounds (low-frequency part of `lem:quclose`(a))

* `shell_sum_le`: if `∫_{|ω|≤R} D ≤ A (hR)^e` for `1 ≤ R ≤ Ω₀` and the weight satisfies
  `w(ω) ≤ Ψ (Ω₀/max(1,|ω|))^s` on `|ω| < Ω₀`, `0 ≤ s < e`, then
  `∫_{|ω|<Ω₀} w D ≤ 2^s/(1 - 2^s/2^e) · Ψ A (hΩ₀)^e` (shells `Ω₀2^{-n-1} < max(1,|ω|) ≤ Ω₀2^{-n}`).
* `weight_le_of_power`: `B(1+|ω|)^{-s} ≤ BΩ₀^{-s}(Ω₀/max(1,|ω|))^s` (power weights).
* `one_add_log_sq_le_rpow`: `(1 + log x)² ≤ (1+1/η)² x^{2η}` for `x ≥ 1`, `η > 0` (log factors are
  absorbed in a slightly larger power).
* `logWeight_le`: `W_k(ω) ≤ (1 + log(2x))² W_k(Ω₀)` with `x = Ω₀/max(1,|ω|)`, `|k|, |ω| ≤ Ω₀`, `Ω₀ ≥ 1`,
  `W_k(ω) = (1 + |log((1+|ω|)/(1+|k|))|)²`.
* `lprM_low_shell_le`: the dyadic-shell sum of `lem_quL2` below `Ω₀ ≤ 1/h`:
  `∫_{|ω|<Ω₀} w |𝓜g - 𝓕g|² ≤ C Ψ (hΩ₀)^{2m+2} ‖g‖₂²`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

universe u

namespace GaussianLean.Taper

open MeasureTheory
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Dyadic-shell summation** of a family of band bounds `∫_{|ω|≤R} D ≤ A(hR)^e`, `1 ≤ R ≤ Ω₀`. -/
theorem shell_sum_le {D : V → ℝ≥0∞} (hD : Measurable D) {w : V → ℝ} {Ω₀ A h Ψ s : ℝ} {e : ℕ}
    (hΩ₀ : 1 ≤ Ω₀) (hA : 0 ≤ A) (hh : 0 ≤ h) (hΨ : 0 ≤ Ψ) (hs : 0 ≤ s) (hse : (2 : ℝ) ^ s < 2 ^ e)
    (hband : ∀ R : ℝ, 1 ≤ R → R ≤ Ω₀ →
      ∫⁻ ω in Metric.closedBall (0 : V) R, D ω ≤ ENNReal.ofReal (A * (h * R) ^ e))
    (hw : ∀ ω : V, ‖ω‖ < Ω₀ → w ω ≤ Ψ * (Ω₀ / max 1 ‖ω‖) ^ s) :
    ∫⁻ ω in {ω : V | ‖ω‖ < Ω₀}, ENNReal.ofReal (w ω) * D ω ≤
      ENNReal.ofReal (2 ^ s / (1 - 2 ^ s / 2 ^ e) * Ψ * A * (h * Ω₀) ^ e) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt Ω₀ (by norm_num : (1 : ℝ) < 2)
  set S := (Finset.range N).filter (fun n : ℕ => (2 : ℝ) ^ n ≤ Ω₀)
  set c : ℕ → ℝ := fun n => Ψ * ((2 : ℝ) ^ s) ^ (n + 1)
  have hc0 : ∀ n, 0 ≤ c n := fun n => by positivity
  have hΩpos : 0 < Ω₀ := by linarith
  -- pointwise domination by a finite sum of ball indicators
  have hpt : ∀ ω ∈ {ω : V | ‖ω‖ < Ω₀}, ENNReal.ofReal (w ω) * D ω ≤
      ∑ n ∈ S, ENNReal.ofReal (c n) *
        (Metric.closedBall (0 : V) (Ω₀ / 2 ^ n)).indicator D ω := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    set ρ := max 1 ‖ω‖
    have hρ1 : 1 ≤ ρ := le_max_left _ _
    have hρΩ : ρ ≤ Ω₀ := max_le hΩ₀ hω.le
    have hx1 : 1 ≤ Ω₀ / ρ := by rw [le_div_iff₀ (by linarith)]; linarith
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx1 (by norm_num : (1 : ℝ) < 2)
    have hxΩ : Ω₀ / ρ ≤ Ω₀ := div_le_self hΩpos.le hρ1
    have hnS : n ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hn1.trans hxΩ⟩
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hn1.trans_lt (hxΩ.trans_lt hN))
    have hball : ω ∈ Metric.closedBall (0 : V) (Ω₀ / 2 ^ n) := by
      rw [mem_closedBall_zero_iff, le_div_iff₀ (by positivity)]
      have : ρ * 2 ^ n ≤ Ω₀ := by rw [← le_div_iff₀' (by linarith)]; exact hn1
      nlinarith [le_max_right 1 ‖ω‖, pow_pos (by norm_num : (0 : ℝ) < 2) n]
    have hwle : w ω ≤ c n := by
      refine (hw ω hω).trans (mul_le_mul_of_nonneg_left ?_ hΨ)
      calc (Ω₀ / ρ) ^ s ≤ ((2 : ℝ) ^ (n + 1)) ^ s :=
            Real.rpow_le_rpow (by positivity) hn2.le hs
        _ = ((2 : ℝ) ^ s) ^ (n + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), mul_comm]
    calc ENNReal.ofReal (w ω) * D ω ≤ ENNReal.ofReal (c n) *
          (Metric.closedBall (0 : V) (Ω₀ / 2 ^ n)).indicator D ω := by
          rw [Set.indicator_of_mem hball]; gcongr
      _ ≤ _ := Finset.single_le_sum (f := fun n => ENNReal.ofReal (c n) *
          (Metric.closedBall (0 : V) (Ω₀ / 2 ^ n)).indicator D ω) (fun _ _ => zero_le) hnS
  refine (setLIntegral_mono' (measurableSet_lt measurable_norm measurable_const) hpt).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_finsetSum _ (fun n _ => (hD.indicator Metric.isClosed_closedBall.measurableSet).const_mul _)]
  -- each shell term
  set r : ℝ := (2 : ℝ) ^ s / 2 ^ e
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [div_lt_one (by positivity)]; exact hse
  have hterm : ∀ n ∈ S, ∫⁻ ω, ENNReal.ofReal (c n) *
      (Metric.closedBall (0 : V) (Ω₀ / 2 ^ n)).indicator D ω ≤
      ENNReal.ofReal (2 ^ s * Ψ * A * (h * Ω₀) ^ e * r ^ n) := by
    intro n hn
    simp only [S, Finset.mem_filter] at hn
    rw [lintegral_const_mul _ (hD.indicator Metric.isClosed_closedBall.measurableSet),
      lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    refine (mul_le_mul_right (hband _ (by rw [le_div_iff₀ h2n]; linarith [hn.2])
      (div_le_self hΩpos.le (one_le_pow₀ (by norm_num)))) _).trans ?_
    rw [← ENNReal.ofReal_mul (hc0 n)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [c, r]
    rw [div_pow, mul_div_assoc', div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n e, pow_succ]
    field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  have hgeo : ∑ n ∈ S, r ^ n ≤ 1 / (1 - r) := by
    calc ∑ n ∈ S, r ^ n ≤ ∑ n ∈ Finset.range N, r ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ r ^ 0 / (1 - r) := by
          rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hr0 hr1
      _ = 1 / (1 - r) := by rw [pow_zero]
  have hK : 0 ≤ 2 ^ s * Ψ * A * (h * Ω₀) ^ e := by positivity
  calc 2 ^ s * Ψ * A * (h * Ω₀) ^ e * ∑ n ∈ S, r ^ n ≤ 2 ^ s * Ψ * A * (h * Ω₀) ^ e * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hgeo hK
    _ = _ := by ring

/-- Power weights in the form required by `shell_sum_le`. -/
theorem weight_le_of_power {B s Ω₀ : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s) (hΩ₀ : 0 < Ω₀) (ω : V) :
    B * (1 + ‖ω‖) ^ (-s) ≤ B * Ω₀ ^ (-s) * (Ω₀ / max 1 ‖ω‖) ^ s := by
  have hρ : 0 < max 1 ‖ω‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [Real.div_rpow hΩ₀.le hρ.le, ← mul_div_assoc, ← Real.rpow_add hΩ₀, neg_add_cancel,
    Real.rpow_zero, one_div, ← Real.rpow_neg hρ.le]
  exact Real.rpow_le_rpow_of_nonpos hρ (max_le (by linarith [norm_nonneg ω]) (by linarith)) (by linarith)

/-- `(1 + log x)² ≤ (1 + 1/η)² x^{2η}` for `x ≥ 1`, `η > 0`. -/
theorem one_add_log_sq_le_rpow {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) :
    (1 + Real.log x) ^ 2 ≤ (1 + 1 / η) ^ 2 * x ^ (2 * η) := by
  have hx0 : 0 < x := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : 1 ≤ x ^ η := Real.one_le_rpow hx hη.le
  have hlog : Real.log x ≤ x ^ η / η := Real.log_le_rpow_div hx0.le hη
  have hb : 1 + Real.log x ≤ (1 + 1 / η) * x ^ η := by
    have : x ^ η / η = 1 / η * x ^ η := by ring
    nlinarith
  calc (1 + Real.log x) ^ 2 ≤ ((1 + 1 / η) * x ^ η) ^ 2 := pow_le_pow_left₀ (by linarith) hb 2
    _ = (1 + 1 / η) ^ 2 * x ^ (2 * η) := by
        rw [mul_pow, mul_comm 2 η, Real.rpow_mul hx0.le, Real.rpow_two]

/-- The logarithmic weight `W_k(ω) = (1 + |log((1+|ω|)/(1+|k|))|)²` is at most `(1 + log(2x))² W_k(Ω₀)`
below `Ω₀`, `x = Ω₀/max(1,|ω|)`. -/
theorem logWeight_le {a b Ω₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hΩ₀ : 1 ≤ Ω₀) (haΩ : a ≤ Ω₀) :
    (1 + |Real.log ((1 + a) / (1 + b))|) ^ 2 ≤
      (1 + Real.log (2 * (Ω₀ / max 1 a))) ^ 2 * (1 + |Real.log ((1 + Ω₀) / (1 + b))|) ^ 2 := by
  set ρ := max 1 a
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρΩ : ρ ≤ Ω₀ := max_le hΩ₀ haΩ
  have hρa : a ≤ ρ := le_max_right _ _
  set L := |Real.log ((1 + Ω₀) / (1 + b))|
  have hL : 0 ≤ L := abs_nonneg _
  -- log((1+a)/(1+b)) = log((1+Ω₀)/(1+b)) - log((1+Ω₀)/(1+a))
  have hsplit : Real.log ((1 + a) / (1 + b)) =
      Real.log ((1 + Ω₀) / (1 + b)) - Real.log ((1 + Ω₀) / (1 + a)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]; ring
  have hq1 : 1 ≤ (1 + Ω₀) / (1 + a) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hq2 : (1 + Ω₀) / (1 + a) ≤ 2 * (Ω₀ / ρ) := by
    rw [div_le_iff₀ (by positivity), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have hρ' : ρ ≤ 1 + a := max_le (by linarith) (by linarith)
    nlinarith [mul_le_mul (show 1 + Ω₀ ≤ 2 * Ω₀ by linarith) hρ' (by linarith) (by linarith)]
  have hlq : 0 ≤ Real.log ((1 + Ω₀) / (1 + a)) := Real.log_nonneg hq1
  have hlq2 : Real.log ((1 + Ω₀) / (1 + a)) ≤ Real.log (2 * (Ω₀ / ρ)) :=
    Real.log_le_log (by linarith) hq2
  have hl2 : 0 ≤ Real.log (2 * (Ω₀ / ρ)) := hlq.trans hlq2
  have habs : 1 + |Real.log ((1 + a) / (1 + b))| ≤ (1 + Real.log (2 * (Ω₀ / ρ))) * (1 + L) := by
    rw [hsplit]
    have := abs_sub (Real.log ((1 + Ω₀) / (1 + b))) (Real.log ((1 + Ω₀) / (1 + a)))
    rw [abs_of_nonneg hlq] at this
    nlinarith [mul_nonneg hl2 hL]
  calc (1 + |Real.log ((1 + a) / (1 + b))|) ^ 2 ≤ ((1 + Real.log (2 * (Ω₀ / ρ))) * (1 + L)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) habs 2
    _ = _ := by ring

/-- The logarithmic weight on the dyadic shell `2^iΩ₀ ≤ |ω| < 2^{i+1}Ω₀`:
`W_k(ω) ≤ (i+1)² · 4 W_k(Ω₀)` (hypothesis of `gd_lem_high_b_iv`). -/
theorem logWeight_le_high {a b Ω₀ : ℝ} (hb : 0 ≤ b) (hΩ₀ : 0 ≤ Ω₀) (i : ℕ) (hlo : 2 ^ i * Ω₀ ≤ a)
    (hhi : a < 2 ^ (i + 1) * Ω₀) :
    (1 + |Real.log ((1 + a) / (1 + b))|) ^ 2 ≤
      ((i : ℝ) + 1) ^ 2 * (4 * (1 + |Real.log ((1 + Ω₀) / (1 + b))|) ^ 2) := by
  have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hΩa : Ω₀ ≤ a := le_trans (le_mul_of_one_le_left hΩ₀ h2i) hlo
  have ha : 0 ≤ a := hΩ₀.trans hΩa
  set L := |Real.log ((1 + Ω₀) / (1 + b))|
  have hL : 0 ≤ L := abs_nonneg _
  have hsplit : Real.log ((1 + a) / (1 + b)) =
      Real.log ((1 + Ω₀) / (1 + b)) + Real.log ((1 + a) / (1 + Ω₀)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]; ring
  have hq1 : 1 ≤ (1 + a) / (1 + Ω₀) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hq2 : (1 + a) / (1 + Ω₀) ≤ 2 ^ (i + 1) := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ (i + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hlq : Real.log ((1 + a) / (1 + Ω₀)) ≤ (i : ℝ) + 1 := by
    calc Real.log ((1 + a) / (1 + Ω₀)) ≤ Real.log (2 ^ (i + 1)) := Real.log_le_log (by linarith) hq2
      _ = ((i : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ ((i : ℝ) + 1) * 1 := by
          gcongr; exact (Real.log_two_lt_d9.trans (by norm_num)).le
      _ = (i : ℝ) + 1 := mul_one _
  have hlq0 : 0 ≤ Real.log ((1 + a) / (1 + Ω₀)) := Real.log_nonneg hq1
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have habs : 1 + |Real.log ((1 + a) / (1 + b))| ≤ 2 * ((i : ℝ) + 1) * (1 + L) := by
    rw [hsplit]
    have := abs_add_le (Real.log ((1 + Ω₀) / (1 + b))) (Real.log ((1 + a) / (1 + Ω₀)))
    rw [abs_of_nonneg hlq0] at this
    nlinarith [mul_nonneg hi hL]
  calc (1 + |Real.log ((1 + a) / (1 + b))|) ^ 2 ≤ (2 * ((i : ℝ) + 1) * (1 + L)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) habs 2
    _ = _ := by ring

/-- Global bound on the logarithmic weight: `W_k(ω) ≤ (1 + log(1+|ω|))² (1 + log(1+|k|))²`. -/
theorem logWeight_le_global {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 + |Real.log ((1 + a) / (1 + b))|) ^ 2 ≤
      (1 + Real.log (1 + a)) ^ 2 * (1 + Real.log (1 + b)) ^ 2 := by
  have la : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log (1 + b) := Real.log_nonneg (by linarith)
  rw [Real.log_div (by positivity) (by positivity)]
  have habs : |Real.log (1 + a) - Real.log (1 + b)| ≤ Real.log (1 + a) + Real.log (1 + b) := by
    rw [abs_le]; constructor <;> linarith
  have h : 1 + |Real.log (1 + a) - Real.log (1 + b)| ≤ (1 + Real.log (1 + a)) * (1 + Real.log (1 + b)) := by
    nlinarith [mul_nonneg la lb]
  calc _ ≤ ((1 + Real.log (1 + a)) * (1 + Real.log (1 + b))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by ring

/-- `sup_{0<x≤2ε} x^{2b}(1 + log(2/x))² ≤ (1+1/b)² (2ε)^{2b} (1 + log(1/ε))²` for `0 < ε ≤ 1`, `b > 0`
(the last step of `lem:quclose`(a); `1 + log(1/ε) = log(e/ε)`). -/
theorem rpow_mul_one_add_log_sq_le {x ε b : ℝ} (hx : 0 < x) (hxε : x ≤ 2 * ε) (hε : ε ≤ 1) (hb : 0 < b) :
    x ^ (2 * b) * (1 + Real.log (2 / x)) ^ 2 ≤
      (1 + 1 / b) ^ 2 * (2 * ε) ^ (2 * b) * (1 + Real.log (1 / ε)) ^ 2 := by
  have hε0 : 0 < ε := by linarith
  set y := x / (2 * ε)
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by rw [div_le_one (by positivity)]; exact hxε
  have hxy : x = 2 * ε * y := by simp only [y]; field_simp
  have hlog : Real.log (2 / x) = Real.log (1 / ε) + Real.log (1 / y) := by
    rw [← Real.log_mul (by positivity) (by positivity), hxy]; congr 1; field_simp
  have l1 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have l2 : 0 ≤ Real.log (1 / y) := Real.log_nonneg (by rw [le_div_iff₀ hy0]; linarith)
  have hsq : (1 + Real.log (2 / x)) ^ 2 ≤ (1 + Real.log (1 / ε)) ^ 2 * (1 + Real.log (1 / y)) ^ 2 := by
    rw [hlog, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg l1 l2]) 2
  have hy : y ^ (2 * b) * (1 + Real.log (1 / y)) ^ 2 ≤ (1 + 1 / b) ^ 2 := by
    have := one_add_log_sq_le_rpow (x := 1 / y) (by rw [le_div_iff₀ hy0]; linarith) hb
    calc y ^ (2 * b) * (1 + Real.log (1 / y)) ^ 2 ≤ y ^ (2 * b) * ((1 + 1 / b) ^ 2 * (1 / y) ^ (2 * b)) := by
          gcongr
      _ = (1 + 1 / b) ^ 2 * (y * (1 / y)) ^ (2 * b) := by
          rw [Real.mul_rpow hy0.le (by positivity)]; ring
      _ = (1 + 1 / b) ^ 2 := by rw [mul_one_div_cancel hy0.ne', Real.one_rpow, mul_one]
  have hxp : x ^ (2 * b) = (2 * ε) ^ (2 * b) * y ^ (2 * b) := by
    rw [hxy, Real.mul_rpow (by positivity) hy0.le]
  rw [hxp]
  calc (2 * ε) ^ (2 * b) * y ^ (2 * b) * (1 + Real.log (2 / x)) ^ 2
      ≤ (2 * ε) ^ (2 * b) * y ^ (2 * b) * ((1 + Real.log (1 / ε)) ^ 2 * (1 + Real.log (1 / y)) ^ 2) := by
        gcongr
    _ = (2 * ε) ^ (2 * b) * (1 + Real.log (1 / ε)) ^ 2 * (y ^ (2 * b) * (1 + Real.log (1 / y)) ^ 2) := by ring
    _ ≤ (2 * ε) ^ (2 * b) * (1 + Real.log (1 / ε)) ^ 2 * (1 + 1 / b) ^ 2 := by gcongr
    _ = _ := by ring

theorem norm_angFT_le (g : V → ℂ) (ξ : V) : ‖angFT g ξ‖ ≤ ∫ x, ‖g x‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext x
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Dyadic-shell sum of `lem:quL2` below `Ω₀ ≤ 1/h`**: for any weight with
`w(ω) ≤ Ψ (Ω₀/max(1,|ω|))^s` on `|ω| < Ω₀`, `0 ≤ s < 2m+2`:
`∫_{|ω|<Ω₀} w |𝓜g - 𝓕g|² ≤ 2^s/(1-2^s/2^{2m+2}) · Ψ C (hΩ₀)^{2m+2} ‖g‖₂²`, `C` from `lem_quL2`. -/
theorem lprM_low_shell_le (CW : ℝ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → 0 < h → ∀ {Ω₀ : ℝ}, 1 ≤ Ω₀ → Ω₀ ≤ 1 / h →
      ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) → Measurable (angFT g) →
      ∀ {w : V → ℝ} {Ψ s : ℝ}, 0 ≤ Ψ → 0 ≤ s → (2 : ℝ) ^ s < 2 ^ (2 * m + 2) →
      (∀ ω : V, ‖ω‖ < Ω₀ → w ω ≤ Ψ * (Ω₀ / max 1 ‖ω‖) ^ s) →
        ∫⁻ ω in {ω : V | ‖ω‖ < Ω₀}, ENNReal.ofReal (w ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (2 ^ s / (1 - 2 ^ s / 2 ^ (2 * m + 2)) * Ψ * (C * ∫ x, ‖g x‖ ^ 2) *
            (h * Ω₀) ^ (2 * m + 2)) := by
  obtain ⟨C, hC, hq⟩ := lem_quL2.{u} (V := V) CW m
  refine ⟨C, hC, fun t u K₁ h κ hW hK₁ hh Ω₀ hΩ₀ hΩh g hg2 hg hgs hQ w Ψ s hΨ hs hse hw => ?_⟩
  have hI : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hPm : Measurable fun ω => lprM t u g ω - angFT g ω := (continuous_lprM t u g).measurable.sub hQ
  have hD : Measurable fun ω => ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 := hPm.eNorm.pow_const 2
  refine (shell_sum_le hD hΩ₀ (mul_nonneg hC hI) hh.le hΨ hs hse (fun R hR1 hRΩ => ?_) hw).trans
    (le_of_eq (by ring_nf))
  -- Bochner → lintegral on the ball
  have hbdd : IntegrableOn (fun ω => lprM t u g ω - angFT g ω) (Metric.closedBall (0 : V) R) := by
    have hc : ContinuousOn (lprM t u g) (Metric.closedBall (0 : V) R) := (continuous_lprM t u g).continuousOn
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn hc
    refine Measure.integrableOn_of_bounded (M := M + ∫ x, ‖g x‖) measure_closedBall_lt_top.ne
      hPm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).2 (Filter.Eventually.of_forall
      fun ω hω => (norm_sub_le _ _).trans (add_le_add (hM ω hω) (norm_angFT_le g ω)))
  have hsq : IntegrableOn (fun ω => ‖lprM t u g ω - angFT g ω‖ ^ 2) (Metric.closedBall (0 : V) R) := by
    have hc : ContinuousOn (lprM t u g) (Metric.closedBall (0 : V) R) := (continuous_lprM t u g).continuousOn
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn hc
    refine Measure.integrableOn_of_bounded (M := (M + ∫ x, ‖g x‖) ^ 2) measure_closedBall_lt_top.ne
      (hPm.norm.pow_const 2).aestronglyMeasurable ?_
    refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).2 (Filter.Eventually.of_forall
      fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hM ω hω) (norm_angFT_le g ω))) 2
  have heq : ∫⁻ ω in Metric.closedBall (0 : V) R, ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 =
      ENNReal.ofReal (∫ ω in Metric.closedBall (0 : V) R, ‖lprM t u g ω - angFT g ω‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq (Filter.Eventually.of_forall fun _ => by positivity)]
    refine lintegral_congr fun ω => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [heq]
  refine ENNReal.ofReal_le_ofReal ((hq t u K₁ h κ hW hK₁ hh hR1 (hRΩ.trans hΩh) g hg2 hg hgs).trans
    (le_of_eq (by ring)))

/-- **Assembled closeness bound, core form** (proof of `lem:quclose`(a),(b), any weight): below `Ω₀ ≤ 1/h`
the dyadic-shell sum of `lem:quL2` (`lprM_low_shell_le`), above `Ω₀` the `𝓜g` part by
`gd-lem:high`(b)(iv); the `𝓕g` tail above `Ω₀` is kept. -/
theorem close_shell_split_core (CW : ℝ) (m : ℕ) : ∃ C C₀ : ℝ, 0 ≤ C ∧ 0 ≤ C₀ ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → 0 < h → ∀ {Ω₀ : ℝ}, 1 ≤ Ω₀ → Ω₀ ≤ 1 / h →
      ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) → Measurable (angFT g) →
      ∀ {W f : V → ℝ} {Ψ s β Cf Wst : ℝ}, Measurable W → Measurable f → (∀ ω, 0 ≤ f ω) →
      0 ≤ Ψ → 0 ≤ s → (2 : ℝ) ^ s < 2 ^ (2 * m + 2) →
      (∀ ω : V, ‖ω‖ < Ω₀ → W ω * f ω ≤ Ψ * (Ω₀ / max 1 ‖ω‖) ^ s) →
      0 ≤ Cf → 0 ≤ Wst → (Module.finrank ℝ V : ℝ) < 2 * β →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      (∀ i : ℕ, ∀ ω : V, 2 ^ i * Ω₀ ≤ ‖ω‖ → ‖ω‖ < 2 ^ (i + 1) * Ω₀ → W ω ≤ ((i : ℝ) + 1) ^ 2 * Wst) →
        ∫⁻ ω, ENNReal.ofReal (W ω * f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (2 ^ s / (1 - 2 ^ s / 2 ^ (2 * m + 2)) * Ψ * (C * ∫ x, ‖g x‖ ^ 2) *
            (h * Ω₀) ^ (2 * m + 2)) +
          2 * ENNReal.ofReal (3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β * (Wst * Cf) *
            Ω₀ ^ (-(2 * β)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2)) +
          2 * ∫⁻ ω in {ω : V | Ω₀ ≤ ‖ω‖}, ENNReal.ofReal (W ω * f ω) * ‖angFT g ω‖ₑ ^ 2 := by
  obtain ⟨C, hC, hlow⟩ := lprM_low_shell_le.{u} (V := V) CW m
  obtain ⟨C₀, hC₀, hhigh⟩ := gd_lem_high_b_iv.{u} (V := V)
  refine ⟨C, C₀, hC, hC₀, fun t u K₁ h κ hW hK₁ hh Ω₀ hΩ₀ hΩh g hg2 hg hgs hQ W f Ψ s β Cf Wst
    hWm hfm hf0 hΨ hs hse hwl hCf hWst hβ hf hWs => ?_⟩
  set S : Set V := {ω | Ω₀ ≤ ‖ω‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hSc : Sᶜ = {ω : V | ‖ω‖ < Ω₀} := by ext ω; simp [S]
  rw [← lintegral_add_compl _ hS, hSc, add_comm, add_assoc]
  have hΩh' : Ω₀ * h ≤ 1 := by rwa [le_div_iff₀ hh] at hΩh
  refine add_le_add (hlow t u K₁ h κ hW hK₁ hh hΩ₀ hΩh g hg2 hg hgs hQ hΨ hs hse hwl) ?_
  have hsplit : ∫⁻ ω in S, ENNReal.ofReal (W ω * f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
      2 * (∫⁻ ω in S, ENNReal.ofReal (W ω * f ω) * ‖lprM t u g ω‖ₑ ^ 2) +
        2 * ∫⁻ ω in S, ENNReal.ofReal (W ω * f ω) * ‖angFT g ω‖ₑ ^ 2 := by
    have hm : Measurable fun ω => 2 * (ENNReal.ofReal (W ω * f ω) * ‖lprM t u g ω‖ₑ ^ 2) :=
      ((ENNReal.measurable_ofReal.comp (hWm.mul hfm)).mul
        ((continuous_lprM t u g).measurable.eNorm.pow_const 2)).const_mul 2
    rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
      ← lintegral_add_left hm]
    refine lintegral_mono fun ω => ?_
    calc ENNReal.ofReal (W ω * f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2
        ≤ ENNReal.ofReal (W ω * f ω) * (2 * ‖lprM t u g ω‖ₑ ^ 2 + 2 * ‖angFT g ω‖ₑ ^ 2) := by
          gcongr; exact enorm_sub_sq_le _ _
      _ = _ := by ring
  refine hsplit.trans (add_le_add ?_ le_rfl)
  gcongr
  exact hhigh t u K₁ h CW κ m hW g hg2 hgs (by linarith) hΩh' hCf hWst hβ hf0 hf hWs

/-- **Assembled closeness bound below and above `Ω₀ ≤ 1/h`** (proof of `lem:quclose`(a), any weight):
`close_shell_split_core` with the `𝓕g = G(· - k)` tail bounded by `tail_shift_le`. -/
theorem close_shell_split (CW : ℝ) (m : ℕ) : ∃ C C₀ : ℝ, 0 ≤ C ∧ 0 ≤ C₀ ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → 0 < h → ∀ {Ω₀ : ℝ}, 1 ≤ Ω₀ → Ω₀ ≤ 1 / h →
      ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) → Measurable (angFT g) →
      ∀ {W f : V → ℝ} {Ψ s β Cf Wst Ct : ℝ}, Measurable W → Measurable f → (∀ ω, 0 ≤ W ω) → (∀ ω, 0 ≤ f ω) →
      0 ≤ Ψ → 0 ≤ s → (2 : ℝ) ^ s < 2 ^ (2 * m + 2) →
      (∀ ω : V, ‖ω‖ < Ω₀ → W ω * f ω ≤ Ψ * (Ω₀ / max 1 ‖ω‖) ^ s) →
      0 ≤ Cf → 0 ≤ Wst → (Module.finrank ℝ V : ℝ) < 2 * β →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      (∀ i : ℕ, ∀ ω : V, 2 ^ i * Ω₀ ≤ ‖ω‖ → ‖ω‖ < 2 ^ (i + 1) * Ω₀ → W ω ≤ ((i : ℝ) + 1) ^ 2 * Wst) →
      (∀ ω, W ω * f ω ≤ Ct) →
      ∀ {G : V → ℂ} {CG N : ℝ} {k : V}, 0 ≤ N → (∀ ζ, ‖G ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-N)) →
      ‖k‖ ≤ Ω₀ / 2 → (∀ ω, angFT g ω = G (ω - k)) →
        ∫⁻ ω, ENNReal.ofReal (W ω * f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (2 ^ s / (1 - 2 ^ s / 2 ^ (2 * m + 2)) * Ψ * (C * ∫ x, ‖g x‖ ^ 2) *
            (h * Ω₀) ^ (2 * m + 2)) +
          2 * ENNReal.ofReal (3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β * (Wst * Cf) *
            Ω₀ ^ (-(2 * β)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2)) +
          2 * (ENNReal.ofReal (Ct * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * (1 + Ω₀) ^ (-N)) *
            ∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-N))) := by
  obtain ⟨C, C₀, hC, hC₀, hcore⟩ := close_shell_split_core.{u} (V := V) CW m
  refine ⟨C, C₀, hC, hC₀, fun t u K₁ h κ hW hK₁ hh Ω₀ hΩ₀ hΩh g hg2 hg hgs hQ W f Ψ s β Cf Wst Ct
    hWm hfm hW0 hf0 hΨ hs hse hwl hCf hWst hβ hf hWs hCt G CG N k hN hG hk hFG => ?_⟩
  refine (hcore t u K₁ h κ hW hK₁ hh hΩ₀ hΩh g hg2 hg hgs hQ hWm hfm hf0 hΨ hs hse hwl hCf hWst hβ hf
    hWs).trans (add_le_add le_rfl ?_)
  gcongr
  have := tail_shift_le (W := fun _ => (1 : ℝ)) (f := fun ω => W ω * f ω) (Cf := Ct) hN hG
    (Ω := Ω₀) hk (fun _ => zero_le_one) (fun _ => le_rfl) (fun ω => mul_nonneg (hW0 ω) (hf0 ω)) hCt
  simp only [one_mul] at this
  refine le_trans (le_of_eq ?_) this
  refine setLIntegral_congr_fun (measurableSet_le measurable_const measurable_norm) fun ω _ => ?_
  rw [hFG ω]

end GaussianLean.Taper
