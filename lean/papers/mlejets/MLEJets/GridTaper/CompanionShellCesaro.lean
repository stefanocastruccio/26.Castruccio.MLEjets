import MLEJets.GridTaper.CompanionShellSharp
/-!

* `fullSum d L K₀ R w = ∑_{K₀ ≤ |k| ≤ R} |k|^{-d} w(k̂)`;
* `fullSum_split`: `fullSum R = shellSum R + fullSum (R/2)` (`R ≥ 0`);
* `fullSum_dyadic`: `fullSum R = fullSum (R/2^n) + ∑_{i<n} shellSum (R/2^i)`;
* `tendsto_shellSum_real`: the sharp shell limit along `r → ∞` (real parameter).
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

noncomputable section

namespace Microergodic

variable {d : ℕ} {L K₀ : ℝ}

/-- The full lattice sum `∑_{K₀ ≤ |k| ≤ R} |k|^{-d} w(k̂)`. -/
def fullSum (d : ℕ) (L K₀ R : ℝ) (w : Freq d → ℝ) : ℝ :=
  ∑ m ∈ fullSet d L K₀ R, ‖freqPt L m‖ ^ (-(d : ℝ)) * w (‖freqPt L m‖⁻¹ • freqPt L m)

theorem fullSum_split (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R) (w : Freq d → ℝ) :
    fullSum d L K₀ R w = shellSum d L K₀ R w + fullSum d L K₀ (R / 2) w := by
  classical
  unfold fullSum shellSum
  rw [← Finset.sum_filter_add_sum_filter_not (fullSet d L K₀ R) (fun m => R / 2 < ‖freqPt L m‖)]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  rw [Finset.mem_filter, mem_fullSet hL, mem_fullSet hL, not_lt]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩

theorem fullSum_dyadic (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R) (w : Freq d → ℝ) (n : ℕ) :
    fullSum d L K₀ R w = fullSum d L K₀ (R / 2 ^ n) w +
      ∑ i ∈ Finset.range n, shellSum d L K₀ (R / 2 ^ i) w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, fullSum_split hL (by positivity : 0 ≤ R / 2 ^ n) w, Finset.sum_range_succ, div_div,
      ← pow_succ]
    ring

theorem fullSum_mono (hL : 0 < L) {w : Freq d → ℝ} (hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y)
    (hK : 0 < K₀) {R R' : ℝ} (h : R ≤ R') : fullSum d L K₀ R w ≤ fullSum d L K₀ R' w := by
  unfold fullSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m hm _ => ?_
  · rw [mem_fullSet hL] at hm ⊢; exact ⟨hm.1, hm.2.trans h⟩
  · have hm0 : 0 < ‖freqPt L m‖ := lt_of_lt_of_le hK ((mem_fullSet hL).1 hm).1
    exact mul_nonneg (Real.rpow_nonneg hm0.le _) (hw0 _ (normalize_mem_sphere (norm_pos_iff.1 hm0)))

theorem shellSum_nonneg (hL : 0 < L) {w : Freq d → ℝ} (hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y)
    (hK : 0 < K₀) (R : ℝ) : 0 ≤ shellSum d L K₀ R w := by
  unfold shellSum
  refine Finset.sum_nonneg fun m hm => ?_
  have hm0 : 0 < ‖freqPt L m‖ := lt_of_lt_of_le hK ((mem_fullSet hL).1 (Finset.mem_filter.1 hm).1).1
  exact mul_nonneg (Real.rpow_nonneg hm0.le _) (hw0 _ (normalize_mem_sphere (norm_pos_iff.1 hm0)))

/-- The sharp shell limit along the real parameter `r → ∞`. -/
theorem tendsto_shellSum_real (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀) {w : Freq d → ℝ}
    (hwc : ContinuousOn w (sphere 0 1)) (hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y) :
    Tendsto (fun r => shellSum d L K₀ r w) atTop
      (𝓝 ((L / (2 * π)) ^ d * ∫ u in closedBall (0 : Freq d) 1,
        ‖u‖ ^ (-(d : ℝ)) * ((if 1 / 2 < ‖u‖ then 1 else 0) * w (‖u‖⁻¹ • u)))) := by
  rw [tendsto_iff_seq_tendsto]
  intro R hRt
  -- shift to a positive sequence that agrees eventually
  set R' : ℕ → ℝ := fun N => max (R N) 1
  have hR'p : ∀ N, 0 < R' N := fun N => lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR't : Tendsto R' atTop atTop := tendsto_atTop_mono (fun N => le_max_left _ _) hRt
  have h := tendsto_shellSum hd hL hK hR'p hR't hwc hw0
  refine h.congr' ?_
  filter_upwards [hRt.eventually (eventually_ge_atTop 1)] with N hN
  simp only [Function.comp, R', max_eq_left hN]

/-- Dyadic index bookkeeping: with `n = ⌊log₂(R/r₁)⌋`, `r₁ ≤ R/2^n < 2r₁` and
`log₂ R - log₂ r₁ - 1 < n ≤ log₂ R - log₂ r₁`. -/
lemma dyadic_index {r₁ R : ℝ} (hr₁ : 0 < r₁) (hR : r₁ ≤ R) :
    r₁ ≤ R / 2 ^ ⌊Real.logb 2 (R / r₁)⌋₊ ∧ R / 2 ^ ⌊Real.logb 2 (R / r₁)⌋₊ < 2 * r₁ ∧
    Real.logb 2 R - Real.logb 2 r₁ - 1 < ⌊Real.logb 2 (R / r₁)⌋₊ ∧
    (⌊Real.logb 2 (R / r₁)⌋₊ : ℝ) ≤ Real.logb 2 R - Real.logb 2 r₁ := by
  have hRp : 0 < R := lt_of_lt_of_le hr₁ hR
  have hx : 1 ≤ R / r₁ := by rw [le_div_iff₀ hr₁]; linarith
  have hxp : 0 < R / r₁ := by positivity
  set ℓ := Real.logb 2 (R / r₁)
  have hℓ : 0 ≤ ℓ := Real.logb_nonneg (by norm_num) hx
  set n := ⌊ℓ⌋₊
  have h1 : (n : ℝ) ≤ ℓ := Nat.floor_le hℓ
  have h2 : ℓ < n + 1 := Nat.lt_floor_add_one ℓ
  have hdiv : ℓ = Real.logb 2 R - Real.logb 2 r₁ := Real.logb_div hRp.ne' hr₁.ne'
  have e1 : (2 : ℝ) ^ (n : ℝ) ≤ R / r₁ := by
    calc (2 : ℝ) ^ (n : ℝ) ≤ 2 ^ ℓ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = R / r₁ := Real.rpow_logb (by norm_num) (by norm_num) hxp
  have e2 : R / r₁ < (2 : ℝ) ^ ((n : ℝ) + 1) := by
    calc R / r₁ = 2 ^ ℓ := (Real.rpow_logb (by norm_num) (by norm_num) hxp).symm
      _ < 2 ^ ((n : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
  rw [Real.rpow_natCast] at e1
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one] at e2
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · rw [le_div_iff₀ h2n]; rw [le_div_iff₀ hr₁] at e1; linarith
  · rw [div_lt_iff₀ h2n]; rw [div_lt_iff₀ hr₁] at e2; linarith

/-- **Cesàro over dyadic shells**: if the sharp shell sums converge to `C`, then
`∑_{K₀ ≤ |k| ≤ R} |k|^{-d} w(k̂) / log₂ R → C`. -/
theorem tendsto_fullSum_div_logb (hL : 0 < L) (hK : 0 < K₀) {w : Freq d → ℝ}
    (hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y) {C : ℝ}
    (hS : Tendsto (fun r => shellSum d L K₀ r w) atTop (𝓝 C)) :
    Tendsto (fun R => fullSum d L K₀ R w / Real.logb 2 R) atTop (𝓝 C) := by
  have hlog : Tendsto (fun R : ℝ => Real.logb 2 R) atTop atTop := Real.tendsto_logb_atTop (by norm_num)
  have hinv : ∀ B : ℝ, Tendsto (fun R : ℝ => B / Real.logb 2 R) atTop (𝓝 0) := fun B =>
    (tendsto_const_nhds.div_atTop hlog)
  have hFn : ∀ R, 0 ≤ fullSum d L K₀ R w := fun R => by
    unfold fullSum
    refine Finset.sum_nonneg fun m hm => ?_
    have hm0 : 0 < ‖freqPt L m‖ := lt_of_lt_of_le hK ((mem_fullSet hL).1 hm).1
    exact mul_nonneg (Real.rpow_nonneg hm0.le _) (hw0 _ (normalize_mem_sphere (norm_pos_iff.1 hm0)))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · by_cases ha0 : a < 0
    · filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with R hR
      exact lt_of_lt_of_le ha0 (div_nonneg (hFn R) hR.le)
    push Not at ha0
    set m := (a + C) / 2
    have hm : m < C := by simp only [m]; linarith
    obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (hS.eventually (lt_mem_nhds hm))
    set r₁ := max r₀ 1
    have hr₁ : 0 < r₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hK' := (hinv (m * (Real.logb 2 r₁ + 1))).eventually (gt_mem_nhds (sub_pos.2 (show a < m by
      simp only [m]; linarith)))
    filter_upwards [hK', eventually_ge_atTop r₁, hlog.eventually (eventually_gt_atTop 0)] with R hB hR hlR
    obtain ⟨-, -, hn1, -⟩ := dyadic_index hr₁ hR
    set n := ⌊Real.logb 2 (R / r₁)⌋₊
    have hdy := fullSum_dyadic (K₀ := K₀) hL (lt_of_lt_of_le hr₁ hR).le w n
    have hsum : (n : ℝ) * m ≤ ∑ i ∈ Finset.range n, shellSum d L K₀ (R / 2 ^ i) w := by
      have := Finset.card_nsmul_le_sum (Finset.range n) (fun i => shellSum d L K₀ (R / 2 ^ i) w) m
        (fun i hi => (hr₀ _ ?_).le)
      · simpa [nsmul_eq_mul] using this
      · obtain ⟨h1, -⟩ := dyadic_index hr₁ hR
        have hi' : i ≤ n := (Finset.mem_range.1 hi).le
        refine le_trans (le_max_left r₀ 1) (h1.trans ?_)
        exact div_le_div_of_nonneg_left (lt_of_lt_of_le hr₁ hR).le (by positivity)
          (pow_le_pow_right₀ (by norm_num) hi')
    have hm0 : 0 ≤ m := by simp only [m]; linarith
    have hF : (Real.logb 2 R - (Real.logb 2 r₁ + 1)) * m ≤ fullSum d L K₀ R w := by
      rw [hdy]
      nlinarith [hFn (R / 2 ^ n)]
    rw [lt_div_iff₀ hlR]
    have : m * (Real.logb 2 r₁ + 1) / Real.logb 2 R * Real.logb 2 R = m * (Real.logb 2 r₁ + 1) :=
      div_mul_cancel₀ _ hlR.ne'
    nlinarith
  · set M := (b + C) / 2
    have hM : C < M := by simp only [M]; linarith
    have hC0 : 0 ≤ C := ge_of_tendsto hS (Eventually.of_forall fun r => shellSum_nonneg hL hw0 hK r)
    obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (hS.eventually (gt_mem_nhds hM))
    set r₁ := max r₀ 1
    have hr₁ : 0 < r₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hlr₁ : 0 ≤ Real.logb 2 r₁ := Real.logb_nonneg (by norm_num) (le_max_right _ _)
    set B := fullSum d L K₀ (2 * r₁) w
    have hK' := (hinv B).eventually (gt_mem_nhds (sub_pos.2 (show M < b by simp only [M]; linarith)))
    filter_upwards [hK', eventually_ge_atTop r₁, hlog.eventually (eventually_gt_atTop 0)] with R hB hR hlR
    obtain ⟨h1, h2, -, hn2⟩ := dyadic_index hr₁ hR
    set n := ⌊Real.logb 2 (R / r₁)⌋₊
    have hdy := fullSum_dyadic (K₀ := K₀) hL (lt_of_lt_of_le hr₁ hR).le w n
    have hsum : ∑ i ∈ Finset.range n, shellSum d L K₀ (R / 2 ^ i) w ≤ n * M := by
      have := Finset.sum_le_card_nsmul (Finset.range n) (fun i => shellSum d L K₀ (R / 2 ^ i) w) M
        (fun i hi => (hr₀ _ ?_).le)
      · simpa [nsmul_eq_mul] using this
      · have hi' : i ≤ n := (Finset.mem_range.1 hi).le
        refine le_trans (le_max_left r₀ 1) (h1.trans ?_)
        exact div_le_div_of_nonneg_left (lt_of_lt_of_le hr₁ hR).le (by positivity)
          (pow_le_pow_right₀ (by norm_num) hi')
    have hbase : fullSum d L K₀ (R / 2 ^ n) w ≤ B := fullSum_mono hL hw0 hK h2.le
    have hM0 : 0 ≤ M := by simp only [M]; linarith
    have hF : fullSum d L K₀ R w ≤ B + Real.logb 2 R * M := by
      rw [hdy]
      have : (n : ℝ) * M ≤ Real.logb 2 R * M := mul_le_mul_of_nonneg_right (by linarith) hM0
      linarith
    rw [div_lt_iff₀ hlR]
    have : B / Real.logb 2 R * Real.logb 2 R = B := div_mul_cancel₀ _ hlR.ne'
    nlinarith

/-- **Half-lattice sharp log constant**: for `w ≥ 0` continuous and even on the sphere, the half-set sum
`∑_{k ∈ 𝒦_R} |k|^{-d} w(k̂)` (`𝒦_R = freqSet`) satisfies `· / log R → C / (2 log 2)`, where
`C = (L/2π)^d ∫_{|u|≤1} |u|^{-d} 1_{|u|>1/2} w(û) du` is the sharp dyadic-shell constant. -/
theorem tendsto_halfSum_div_log (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀) {w : Freq d → ℝ}
    (hwc : ContinuousOn w (sphere 0 1)) (hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y)
    (hwe : ∀ y, w (-y) = w y) :
    Tendsto (fun R => (∑ m ∈ GaussianLean.freqSet d L K₀ R,
        ‖freqPt L m‖ ^ (-(d : ℝ)) * w (‖freqPt L m‖⁻¹ • freqPt L m)) / Real.log R) atTop
      (𝓝 (((L / (2 * π)) ^ d * ∫ u in closedBall (0 : Freq d) 1,
        ‖u‖ ^ (-(d : ℝ)) * ((if 1 / 2 < ‖u‖ then 1 else 0) * w (‖u‖⁻¹ • u))) / (2 * Real.log 2))) := by
  have h := (tendsto_fullSum_div_logb hL hK hw0 (tendsto_shellSum_real hd hL hK hwc hw0)).div_const
    (2 * Real.log 2)
  refine h.congr fun R => ?_
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [sum_freqSet_half hL hK (fun m => by simp only [freqPt_neg, norm_neg, smul_neg, hwe])]
  unfold fullSum Real.logb
  field_simp

end Microergodic
