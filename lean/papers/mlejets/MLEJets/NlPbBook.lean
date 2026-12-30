import MLEJets.LowerBand
import GaussianLean.Lattice.LogGrowthIntegrals

/-!
# `prop:nlorders`: the bookkeeping of `E_lat`, `E_diag` into the format of `eq:pb-lower`

Paper: `supp/part2.tex`, proof of `prop:nlorders`, *The lower bound in direction `v`* (`M = 1`): with the power
envelopes `m = C₀∑_a|v_a|w_{γ_a}`, `o = m w_1` and `B(v) = ∑_a v_a²b_a(K')²`, `b_a(K)² = ∫_{1≤|ω|≤K}w_{γ_a}²`,

  `(1-η)E_lat + η⁻¹E_diag ≤ (η⁻¹C'qτ_R² + o(1))B(v)`, uniformly in `v`, for fixed `ρ`, `R`, `η`.

Here every coordinate has `γ_a ∈ [0,d/2]` (no distinguished boundary coordinate), and
* `bSqP_tendsto_atTop`: `b_a(K)² → ∞` for `0 ≤ γ_a ≤ d/2` (the critical case from the logarithmic lower bound
  `GaussianLean.log_le_integral_annulus_wpow`);
* `sum_sq_mul_le_ratio`: `∑v_a²X_a ≤ (∑_a|X_a/b_a|)∑v_a²b_a`;
* `wpow_ratio_tendsto`: the three per-coordinate error masses `ϑ_a(K)`, `∫_{1/2≤|ω|≤2K}w_{2γ_a+1}`, `∫_N w_{2γ_a}` are
  `o(b_a(K)²)` (subcritical: `vartheta_isLittleO`, `tendsto_integral_wpow_half_ratio`, `shell_sub_div_bSqP`; critical:
  bounded numerators `vartheta_bdd_crit`, `integral_wpow_half_crit_bdd`, `latN_wpow_le`);
* **`nl_err_le`**: the displayed bound (`elat_power_le`, `lem_tv_sum_power`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The constant of the critical logarithmic lower bound, `d|B₁|/2^d`. -/
def cLogCrit (m : ℕ) : ℝ := (m : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin m))).real (Metric.ball 0 1) / 2 ^ m

lemma cLogCrit_pos (hd : 0 < d) : 0 < cLogCrit d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : 0 < (volume : Measure E).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold cLogCrit; positivity

/-- **Critical order from below**: `(d|B₁|/2^d) log K ≤ b(K)² = ∫_{1≤|ω|≤K} w_{d/2}²` for `K ≥ 1`. -/
theorem log_le_bSqP_crit (hd : 0 < d) {K : ℝ} (hK : 1 ≤ K) : cLogCrit d * Real.log K ≤ bSqP d ((d : ℝ) / 2) K := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 := log_le_integral_annulus_wpow (volume : Measure E) hK
  rw [finrank_euclideanSpace_fin] at h1
  rw [bSqP_eq, show 2 * ((d : ℝ) / 2) = d by ring]
  refine h1.trans (setIntegral_mono_set (integrableOn_wpow_closedAnnulus _ _ _ _)
    (Eventually.of_forall fun x => wpow_nonneg _ x) (Eventually.of_forall fun x hx => ?_))
  exact ⟨hx.1, le_of_lt hx.2⟩

/-- `b_a(K)² → ∞` for `0 ≤ γ ≤ d/2`. -/
theorem bSqP_tendsto_atTop (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) :
    Tendsto (fun K => bSqP d γ K) atTop atTop := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rcases hγd.lt_or_eq with hlt | heq
  · have h := integral_wpow_tendsto_atTop (volume : Measure E) hγ (by rw [finrank_euclideanSpace_fin]; exact hlt)
    simpa only [bSqP_eq] using h
  · have hγe : γ = (d : ℝ) / 2 := by linarith
    refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.const_mul_atTop (cLogCrit_pos hd))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with K hK
    rw [hγe]; exact log_le_bSqP_crit hd hK

/-- `∑_a v_a²X_a ≤ (∑_a|X_a/b_a|)∑_a v_a²b_a` for `b > 0`. -/
lemma sum_sq_mul_le_ratio {q : ℕ} (v X b : Fin q → ℝ) (hb : ∀ a, 0 < b a) :
    ∑ a, v a ^ 2 * X a ≤ (∑ a, |X a / b a|) * ∑ a, v a ^ 2 * b a := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : |X a / b a| ≤ ∑ c, |X c / b c| :=
    Finset.single_le_sum (f := fun c => |X c / b c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have h2 : X a = X a / b a * b a := by field_simp [(hb a).ne']
  have h3 : X a / b a * b a ≤ |X a / b a| * b a := mul_le_mul_of_nonneg_right (le_abs_self _) (hb a).le
  have h4 := mul_le_mul_of_nonneg_right h1 (hb a).le
  calc v a ^ 2 * X a ≤ v a ^ 2 * (|X a / b a| * b a) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left (by simpa [h2.symm] using h3) (sq_nonneg _)
    _ ≤ v a ^ 2 * ((∑ c, |X c / b c|) * b a) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = _ := by ring

/-- A bounded nonnegative sequence over a divergent one tends to `0`. -/
lemma div_tendsto_zero_of_bdd {X b : ℕ → ℝ} {C : ℝ} (hX0 : ∀ᶠ n in atTop, 0 ≤ X n)
    (hXC : ∀ᶠ n in atTop, X n ≤ C) (hb : Tendsto b atTop atTop) : Tendsto (fun n => X n / b n) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => C / b n) atTop (𝓝 0) := Tendsto.div_atTop tendsto_const_nhds hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hX0, hb.eventually_gt_atTop 0] with n h1 h2; exact div_nonneg h1 h2.le
  · filter_upwards [hXC, hb.eventually_gt_atTop 0] with n h1 h2; exact div_le_div_of_nonneg_right h1 h2.le

/-- **The three error masses are `o(b(K)²)`** for `0 ≤ γ ≤ d/2`, `K_n → ∞`, fixed `r ≥ 0`, `r < ρ_n ≤ K_n`. -/
theorem wpow_ratio_tendsto (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) {Kp : ℕ → ℝ}
    (hK : Tendsto Kp atTop atTop) {r : ℝ} {ρ : ℕ → ℝ} (hr : 0 ≤ r) (hρK : ∀ᶠ n in atTop, r < ρ n ∧ ρ n ≤ Kp n) :
    Tendsto (fun n => varthetaP d γ (Kp n) / bSqP d γ (Kp n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (∫ ω in (closedAnnulus (1 / 2) (2 * Kp n) : Set E), (1 + ‖ω‖) ^ (-(2 * γ + 1))) /
      bSqP d γ (Kp n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (∫ ω in latN d (ρ n) (Kp n) r, (1 + ‖ω‖) ^ (-(2 * γ))) / bSqP d γ (Kp n)) atTop (𝓝 0) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hb := (bSqP_tendsto_atTop hd hγ hγd).comp hK
  rcases hγd.lt_or_eq with hlt | heq
  · have hlt' : γ < (d : ℝ) / 2 := by linarith
    refine ⟨(vartheta_isLittleO hγ hlt').comp hK, ?_, shell_sub_div_bSqP hd hγ hlt' hr hK hρK⟩
    have h := tendsto_integral_wpow_half_ratio (volume : Measure E) hγ (by rw [finrank_euclideanSpace_fin]; exact hlt)
      one_pos
    simpa only [Function.comp_def, bSqP_eq] using h.comp hK
  · have hγe : γ = (d : ℝ) / 2 := by linarith
    refine ⟨div_tendsto_zero_of_bdd (C := 2 * d * (volume : Measure E).real (Metric.ball 0 1))
      (Eventually.of_forall fun n => setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => by positivity)
      (Eventually.of_forall fun n => by rw [hγe]; exact vartheta_bdd_crit hd _) hb,
      div_tendsto_zero_of_bdd (C := d * (volume : Measure E).real (Metric.ball 0 1) * ((1 / 4 : ℝ) ^ (-(1 : ℝ)) / 1))
      (Eventually.of_forall fun n => setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => by positivity)
      (Eventually.of_forall fun n => ?_) hb,
      div_tendsto_zero_of_bdd (C := 2 * (Vd d * ((2 * r + 1) * 1)))
      (Eventually.of_forall fun n => integral_nonneg fun ω => by positivity) ?_ hb⟩
    · have h := integral_wpow_half_crit_bdd (volume : Measure E) one_pos (2 * Kp n)
      rw [finrank_euclideanSpace_fin] at h
      rwa [show 2 * γ + 1 = (d : ℝ) + 1 by rw [hγe]; ring]
    · filter_upwards [hρK] with n hn
      have h := latN_wpow_le hd (2 * γ) hr hn.1 hn.2
      have hm : max ((d : ℝ) - 1 - 2 * γ) 0 = 0 := max_eq_right (by rw [hγe]; linarith)
      rwa [hm, Real.rpow_zero] at h

set_option maxHeartbeats 800000 in
/-- **`E_lat`, `E_diag` in the format of `eq:pb-lower`**: for fixed `r ≥ 0`, `ρ_n ≥ 1` with `r < ρ_n ≤ K'_n`, `R`, `η ∈ (0,1]`, `τ`, with
`K'_n → ∞` and `ε'_n → 0`, uniformly in `v`:
`(1-η)E_lat + η⁻¹E_diag ≤ (η⁻¹C'qτ² + o(1))∑_a v_a²b_a(K')²`; `C'` depends only on the constants of `E_diag`. -/
theorem nl_err_le (hd : 0 < d) {q : ℕ} (γ : Fin q → ℝ) (hγ : ∀ a, 0 ≤ γ a ∧ 2 * γ a ≤ d) {Cc Cb C₀ : ℝ}
    (hCc : 0 ≤ Cc) (hCb : 0 ≤ Cb) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (Kp ε' ρ : ℕ → ℝ) (r R η τ : ℝ), Tendsto Kp atTop atTop → Tendsto ε' atTop (𝓝 0) →
      0 ≤ r → (∀ᶠ n in atTop, r < ρ n ∧ ρ n ≤ Kp n) → (∀ n, 1 ≤ ρ n) → 0 < η → η ≤ 1 →
      ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
        (1 - η) * ElatC d Cc r (ρ n) (Kp n) 0 (powM C₀ (fun a => |v a|) γ) (powO C₀ (fun a => |v a|) γ) +
          η⁻¹ * EdiagC d Cb R τ (ε' n) (ρ n) (Kp n) (powM C₀ (fun a => |v a|) γ) (powO C₀ (fun a => |v a|) γ) ≤
        (η⁻¹ * (C' * q) * τ ^ 2 + o n) * ∑ a, v a ^ 2 * bSqP d (γ a) (Kp n) := by
  have hγ' : ∀ a, 0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2 := fun a => ⟨(hγ a).1, by linarith [(hγ a).2]⟩
  obtain ⟨C', hC', hpow⟩ := lem_tv_sum_power (d := d) Cb C₀ hCb
  refine ⟨C', hC', fun Kp ε' ρ r R η τ hK hε' hr hrρ hρ hη0 hη1 => ?_⟩
  set b : Fin q → ℕ → ℝ := fun a n => bSqP d (γ a) (Kp n)
  set A : Fin q → ℕ → ℝ := fun a n =>
    (∫ ω in (closedAnnulus (1 / 2) (2 * Kp n) : Set E), (1 + ‖ω‖) ^ (-(2 * γ a + 1))) +
      ∫ ω in latN d (ρ n) (Kp n) r, (1 + ‖ω‖) ^ (-(2 * γ a))
  set Θ : Fin q → ℕ → ℝ := fun a n => varthetaP d (γ a) (Kp n)
  have hrat := fun a => wpow_ratio_tendsto hd (hγ a).1 (hγ a).2 hK hr hrρ
  have hA : ∀ a, Tendsto (fun n => A a n / b a n) atTop (𝓝 0) := fun a => by
    have := (hrat a).2.1.add (hrat a).2.2
    simpa only [A, b, add_div, add_zero] using this
  set cE : ℝ := Cc * C₀ ^ 2 * q
  set o : ℕ → ℝ := fun n => cE * ∑ a, |A a n / b a n| +
    η⁻¹ * (C' * q) * (R ^ 2 * ∑ a, |Θ a n / b a n| + ε' n ^ 2)
  have hsum : ∀ F : Fin q → ℕ → ℝ, (∀ a, Tendsto (F a) atTop (𝓝 0)) →
      Tendsto (fun n => ∑ a, |F a n|) atTop (𝓝 0) := fun F hF => by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun a _ => (hF a).abs
    simpa using this
  refine ⟨o, ?_, ?_⟩
  · have h1 := (hsum _ hA).const_mul cE
    have h2 := ((hsum (fun a n => Θ a n / b a n) fun a => (hrat a).1).const_mul (R ^ 2)).add (hε'.pow 2)
    have h3 := h2.const_mul (η⁻¹ * (C' * q))
    simpa [o] using h1.add h3
  have hbpos : ∀ᶠ n in atTop, ∀ a, 0 < b a n :=
    eventually_all.2 fun a => ((bSqP_tendsto_atTop hd (hγ a).1 (hγ a).2).comp hK).eventually_gt_atTop 0
  filter_upwards [hbpos, hK.eventually_ge_atTop 2] with n hbn hK2 v
  set S : ℝ := ∑ a, v a ^ 2 * b a n
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hbn a).le
  have habs : ∀ a, |v a| ^ 2 = v a ^ 2 := fun a => sq_abs _
  -- `E_lat`
  have hEl := elat_power_le (d := d) hCc C₀ (fun a => |v a|) γ (r := r) (K := Kp n) (hρ n)
  simp only [habs] at hEl
  have hEl' : ElatC d Cc r (ρ n) (Kp n) 0 (powM C₀ (fun a => |v a|) γ) (powO C₀ (fun a => |v a|) γ) ≤
      cE * (∑ a, |A a n / b a n|) * S := by
    refine hEl.trans ?_
    rw [mul_assoc cE]
    exact mul_le_mul_of_nonneg_left (sum_sq_mul_le_ratio v (fun a => A a n) (fun a => b a n) hbn)
      (by positivity)
  have hElnn : 0 ≤ cE * (∑ a, |A a n / b a n|) * S :=
    mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) hS
  have hEl1 : (1 - η) * ElatC d Cc r (ρ n) (Kp n) 0 (powM C₀ (fun a => |v a|) γ) (powO C₀ (fun a => |v a|) γ) ≤
      cE * (∑ a, |A a n / b a n|) * S := by
    have h1η : 0 ≤ 1 - η := by linarith
    calc _ ≤ (1 - η) * (cE * (∑ a, |A a n / b a n|) * S) := mul_le_mul_of_nonneg_left hEl' h1η
      _ ≤ _ := by nlinarith
  -- `E_diag`
  have hEd := hpow q (fun a => |v a|) γ hγ' R τ (ε' n) (ρ n) (Kp n) (hρ n) hK2
  simp only [habs] at hEd
  have hsplit : ∑ a, v a ^ 2 * (R ^ 2 * Θ a n + (τ ^ 2 + ε' n ^ 2) * b a n) =
      R ^ 2 * ∑ a, v a ^ 2 * Θ a n + (τ ^ 2 + ε' n ^ 2) * S := by
    simp only [S, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hΘ := sum_sq_mul_le_ratio v (fun a => Θ a n) (fun a => b a n) hbn
  have hEd' : EdiagC d Cb R τ (ε' n) (ρ n) (Kp n) (powM C₀ (fun a => |v a|) γ) (powO C₀ (fun a => |v a|) γ) ≤
      C' * q * (τ ^ 2 * S + (R ^ 2 * ∑ a, |Θ a n / b a n| + ε' n ^ 2) * S) := by
    refine hEd.trans ?_
    rw [show (∑ a, v a ^ 2 * (R ^ 2 * varthetaP d (γ a) (Kp n) + (τ ^ 2 + ε' n ^ 2) * bSqP d (γ a) (Kp n))) =
      R ^ 2 * ∑ a, v a ^ 2 * Θ a n + (τ ^ 2 + ε' n ^ 2) * S from hsplit]
    have hCq : 0 ≤ C' * q := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hCq
    have := mul_le_mul_of_nonneg_left hΘ (sq_nonneg R)
    nlinarith
  have hηi : 0 ≤ η⁻¹ := inv_nonneg.2 hη0.le
  have hEd1 := mul_le_mul_of_nonneg_left hEd' hηi
  calc _ ≤ cE * (∑ a, |A a n / b a n|) * S +
        η⁻¹ * (C' * q * (τ ^ 2 * S + (R ^ 2 * ∑ a, |Θ a n / b a n| + ε' n ^ 2) * S)) := add_le_add hEl1 hEd1
    _ = (η⁻¹ * (C' * q) * τ ^ 2 + o n) * S := by simp only [o]; ring

/-- **The band at the slowly growing inner radius `ρ_n = max(2, log K'_n)`**: `b_a(ρ_n)²/b_a(K'_n)² → 0` for
`0 ≤ γ_a ≤ d/2` (`bSqP_sub_ratio_tendsto`; critical: `bSqP_crit_div_log_tendsto`, `log_le_bSqP_crit`). -/
theorem bSqP_logRho_ratio (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) {Kp : ℕ → ℝ}
    (hK : Tendsto Kp atTop atTop) :
    Tendsto (fun n => bSqP d γ (max 2 (Real.log (Kp n))) / bSqP d γ (Kp n)) atTop (𝓝 0) := by
  set ρ : ℕ → ℝ := fun n => max 2 (Real.log (Kp n))
  have hρ1 : ∀ n, 1 ≤ ρ n := fun n => le_trans (by norm_num) (le_max_left _ _)
  have hL : Tendsto (fun n => Real.log (Kp n)) atTop atTop := Real.tendsto_log_atTop.comp hK
  have hlog : Tendsto (fun n => Real.log (ρ n) / Real.log (Kp n)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL
    refine h.congr' ?_
    filter_upwards [hL.eventually_ge_atTop 2] with n hn
    simp only [Function.comp, pow_one, one_mul, add_zero, ρ, max_eq_right hn]
  rcases hγd.lt_or_eq with hlt | heq
  · exact bSqP_sub_ratio_tendsto hd hγ (by linarith) hK hρ1 (rho_add_one_div_tendsto hK hρ1 hlog)
  · have hγe : γ = (d : ℝ) / 2 := by linarith
    subst hγe
    have hc := cLogCrit_pos hd
    have h := (bSqP_crit_div_log_tendsto hd hK (Eventually.of_forall fun n => le_max_left _ _) hlog).const_mul
      (cLogCrit d)⁻¹
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · exact Eventually.of_forall fun n => div_nonneg
        (setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _)
        (setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _)
    · filter_upwards [hK.eventually_gt_atTop 1] with n hn
      have hl : 0 < Real.log (Kp n) := Real.log_pos hn
      have hb := log_le_bSqP_crit hd hn.le
      have hbp : 0 < bSqP d ((d : ℝ) / 2) (Kp n) := lt_of_lt_of_le (by positivity) hb
      have hnum : 0 ≤ bSqP d ((d : ℝ) / 2) (ρ n) :=
        setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
      rw [div_le_iff₀ hbp]
      calc bSqP d ((d : ℝ) / 2) (ρ n) = (cLogCrit d)⁻¹ * (bSqP d ((d : ℝ) / 2) (ρ n) / Real.log (Kp n)) *
            (cLogCrit d * Real.log (Kp n)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-- **The band term is `o(B(v))`**: with `|s_a| ≤ Cw_{γ_a}` on `|ω| ≥ 1` and `b_a(ρ_n)²/b_a(K'_n)² → 0`,
`∫_{1≤|ω|≤ρ_n}s_v² ≤ o(1)∑_a v_a²b_a(K'_n)²` uniformly in `v` (`band_integral_le`). -/
theorem nl_band_le (hd : 0 < d) {q : ℕ} (γ : Fin q → ℝ) (hγ : ∀ a, 0 ≤ γ a ∧ 2 * γ a ≤ d) {C : ℝ}
    (s : Fin q → E → ℝ) (hs : ∀ a ω, 1 ≤ ‖ω‖ → |s a ω| ≤ C * wP (γ a) ω) {Kp ρ : ℕ → ℝ}
    (hK : Tendsto Kp atTop atTop)
    (hrat : ∀ a, Tendsto (fun n => bSqP d (γ a) (ρ n) / bSqP d (γ a) (Kp n)) atTop (𝓝 0)) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ,
      ∫ ω in (closedAnnulus 1 (ρ n) : Set E), (∑ a, v a * s a ω) ^ 2 ≤ o n * ∑ a, v a ^ 2 * bSqP d (γ a) (Kp n) := by
  refine ⟨fun n => ∑ a, |q * C ^ 2 * bSqP d (γ a) (ρ n) / bSqP d (γ a) (Kp n)|, ?_, ?_⟩
  · have := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun a _ =>
      (((hrat a).const_mul (q * C ^ 2)).abs)
    simpa [mul_div_assoc] using this
  · filter_upwards [eventually_all.2 fun a =>
      ((bSqP_tendsto_atTop hd (hγ a).1 (hγ a).2).comp hK).eventually_gt_atTop 0] with n hn v
    exact (band_integral_le γ s hs v (ρ n)).trans
      (sum_sq_mul_le_ratio v (fun a => q * C ^ 2 * bSqP d (γ a) (ρ n)) (fun a => bSqP d (γ a) (Kp n)) hn)

end MLEJets.Part1Lower
