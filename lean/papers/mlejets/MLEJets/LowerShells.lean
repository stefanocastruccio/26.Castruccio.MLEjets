import MLEJets.LowerStep3Power
import GaussianLean.Lattice.ShellBounds

/-!
# `gd-thm:lower`, Steps 2–3 for power envelopes with `L = log K`: the shell and critical-order inputs discharged

Paper: `supp/part1.tex`, proof of Theorem `gd-thm:lower` (step *Trace bound*): "the shells `N` carry
`∫_N m² ≤ C∑_a v_a²(ρ^{d-1-2γ_a} + K^{d-1-2γ_a})`" and "`∫_{1≤|ω|≤K} w_{γ_a}² ≤ C log K` for `a = J`";
`supp/tool_test.tex`, Lemma `lem:tv-sum`(c) (shells `N` of the fixed width `r_L`, the cell diameter of `Λ`).

* `bSqP_crit_le_log`: `b_J(K)² = ∫_{1≤|ω|≤K} w_{d/2}² ≤ 2d|B₁| log K` for `K ≥ 2`;
* `shell_crit_div_log`: `∫_{N_n} w_d / log K_n → 0` (fixed width `r`, `r < ρ_n ≤ K_n`, `K_n → ∞`);
* `shell_sub_div_bSqP`: `∫_{N_n} w_{2γ} / b_γ(K_n)² → 0` for `0 ≤ γ < d/2`;
* `lower_step3_power_logK`: `lower_step3_power` with `L = log K`, the shells `N = latN d ρ K r` of fixed width,
  and the named inputs `b_J(K)² ≤ C_JL`, `∫_N w_d = o(L)`, `∫_N w_{2γ_a} = o(b_a(K)²)` all discharged
  (`C_J = 2d|B₁|`). Remaining hypotheses are the paper's: `K → ∞`, `1 ≤ ρ`, `r < ρ ≤ K` eventually, `ε' → 0`,
  `b̃_a² ≥ c_bb_a²`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1

/-- `|B₁|`-constant `V_d = d|B₁|` of `ℝ^d`. -/
abbrev Vd (d : ℕ) : ℝ := d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)

lemma Vd_nonneg (d : ℕ) : 0 ≤ Vd d := by unfold Vd; positivity

/-- **Critical order**: `b_J(K)² = ∫_{1≤|ω|≤K} w_{d/2}² ≤ 2d|B₁| log K` for `K ≥ 2`. -/
theorem bSqP_crit_le_log {d : ℕ} (hd : 0 < d) {K : ℝ} (hK : 2 ≤ K) :
    bSqP d ((d : ℝ) / 2) K ≤ 2 * Vd d * Real.log K := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := integral_wpow_crit_le_log (volume : Measure (EuclideanSpace ℝ (Fin d))) (K := K) (by linarith)
  rw [finrank_euclideanSpace_fin] at h
  rw [bSqP_eq, show 2 * ((d : ℝ) / 2) = d by ring]
  refine h.trans ?_
  have hlog : Real.log (K + 1) ≤ 2 * Real.log K := by
    rw [← Real.log_rpow (by linarith), Real.rpow_two]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have := mul_le_mul_of_nonneg_left hlog (Vd_nonneg d)
  unfold Vd at this ⊢; linarith

/-- The shells `latN d ρ K r` carry `∫ w_s ≤ 2V_d(2r+1)(2+K+r)^{max(d-1-s,0)}` for `0 ≤ r < ρ ≤ K`. -/
theorem latN_wpow_le {d : ℕ} (hd : 0 < d) (s : ℝ) {ρ K r : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hρK : ρ ≤ K) :
    ∫ ω in latN d ρ K r, (1 + ‖ω‖) ^ (-s) ≤
      2 * (Vd d * ((2 * r + 1) * (2 + K + r) ^ max ((d : ℝ) - 1 - s) 0)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := integral_wpow_two_shells_le (volume : Measure (EuclideanSpace ℝ (Fin d))) s hr hrρ hρK
  rw [finrank_euclideanSpace_fin] at h
  exact h

/-- **Critical shells**: `∫_{N_n} w_d / log K_n → 0` (fixed width `r ≥ 0`, eventually `r < ρ_n ≤ K_n`). -/
theorem shell_crit_div_log {d : ℕ} (hd : 0 < d) {K ρ : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hK : Tendsto K atTop atTop) (hρ : ∀ᶠ n in atTop, r < ρ n ∧ ρ n ≤ K n) :
    Tendsto (fun n => (∫ ω in latN d (ρ n) (K n) r, (1 + ‖ω‖) ^ (-(2 * ((d : ℝ) / 2)))) / Real.log (K n))
      atTop (𝓝 0) := by
  have hL : Tendsto (fun n => Real.log (K n)) atTop atTop := Real.tendsto_log_atTop.comp hK
  set B : ℝ := 2 * (Vd d * ((2 * r + 1) * 1))
  have hinv : Tendsto (fun n => B * (Real.log (K n))⁻¹) atTop (𝓝 (B * 0)) :=
    hL.inv_tendsto_atTop.const_mul B
  rw [mul_zero] at hinv
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [hL.eventually_gt_atTop 0] with n hn
    exact div_nonneg (setIntegral_nonneg (latN_isCompact _ _ _).isClosed.measurableSet
      fun ω _ => wpow_nonneg (E := EuclideanSpace ℝ (Fin d)) _ ω) hn.le
  · filter_upwards [hL.eventually_gt_atTop 0, hρ] with n hn hρn
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hn.le)
    have h := latN_wpow_le hd (2 * ((d : ℝ) / 2)) hr hρn.1 hρn.2
    rwa [show max ((d : ℝ) - 1 - 2 * ((d : ℝ) / 2)) 0 = 0 by
      rw [max_eq_right (by linarith)], Real.rpow_zero] at h

/-- **Subcritical shells**: `∫_{N_n} w_{2γ} / b_γ(K_n)² → 0` for `0 ≤ γ < d/2` (fixed width `r ≥ 0`, eventually
`r < ρ_n ≤ K_n`, `K_n → ∞`). -/
theorem shell_sub_div_bSqP {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : γ < (d : ℝ) / 2)
    {K ρ : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hK : Tendsto K atTop atTop) (hρ : ∀ᶠ n in atTop, r < ρ n ∧ ρ n ≤ K n) :
    Tendsto (fun n => (∫ ω in latN d (ρ n) (K n) r, (1 + ‖ω‖) ^ (-(2 * γ))) / bSqP d γ (K n)) atTop (𝓝 0) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set e : ℝ := max ((d : ℝ) - 1 - 2 * γ) 0
  set q : ℝ := (d : ℝ) - 2 * γ
  have hq : 0 < q := by simp only [q]; linarith
  have he : 0 ≤ e := le_max_right _ _
  have heq : e < q := max_lt (by simp only [q]; linarith) hq
  -- lower bound for `b²`
  set c : ℝ := 2 ^ (-(2 * γ)) * Vd d / q
  have hV : 0 < Vd d := by
    unfold Vd
    have h1 : (0 : ℝ) < d := Nat.cast_pos.2 hd
    have h2 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    positivity
  have hc : 0 < c := by simp only [c]; positivity
  have hlow : ∀ K : ℝ, 1 ≤ K → c * (K ^ q - 1) ≤ bSqP d γ K := fun K hK1 => by
    have h := bSq_wpow_ge (volume : Measure (EuclideanSpace ℝ (Fin d))) hγ
      (by rw [finrank_euclideanSpace_fin]; linarith) hK1
    rw [finrank_euclideanSpace_fin, Real.one_rpow] at h
    rw [bSqP_eq]
    refine le_trans (le_of_eq ?_) h
    simp only [c, Vd, q]; field_simp
  set B : ℝ := 2 * (Vd d * (2 * r + 1)) / c
  have hlim := ((tendsto_add_rpow_div_rpow_sub_one he heq (by linarith : (0 : ℝ) ≤ 2 + r)).comp hK).const_mul B
  rw [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hK.eventually_ge_atTop 2] with n hn
    refine div_nonneg (setIntegral_nonneg (latN_isCompact _ _ _).isClosed.measurableSet
      fun ω _ => wpow_nonneg (E := EuclideanSpace ℝ (Fin d)) _ ω) ?_
    exact (setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _)
  · have hKq : ∀ᶠ n in atTop, 2 ≤ K n ^ q := ((tendsto_rpow_atTop hq).comp hK).eventually_ge_atTop 2
    filter_upwards [hK.eventually_ge_atTop 2, hρ, hKq] with n hn hρn hq2
    have hden : 0 < c * (K n ^ q - 1) := mul_pos hc (by linarith)
    have hb := hlow (K n) (by linarith)
    have hsh := latN_wpow_le hd (2 * γ) hr hρn.1 hρn.2
    have hS0 : 0 ≤ ∫ ω in latN d (ρ n) (K n) r, (1 + ‖ω‖) ^ (-(2 * γ)) :=
      setIntegral_nonneg (latN_isCompact _ _ _).isClosed.measurableSet
        fun ω _ => wpow_nonneg (E := EuclideanSpace ℝ (Fin d)) _ ω
    calc (∫ ω in latN d (ρ n) (K n) r, (1 + ‖ω‖) ^ (-(2 * γ))) / bSqP d γ (K n)
        ≤ (∫ ω in latN d (ρ n) (K n) r, (1 + ‖ω‖) ^ (-(2 * γ))) / (c * (K n ^ q - 1)) :=
          div_le_div_of_nonneg_left hS0 hden hb
      _ ≤ 2 * (Vd d * ((2 * r + 1) * (2 + K n + r) ^ e)) / (c * (K n ^ q - 1)) :=
          div_le_div_of_nonneg_right hsh hden.le
      _ = B * (Function.comp (fun K : ℝ => (2 + r + K) ^ e / (K ^ q - 1)) K n) := by
          simp only [B, Function.comp]
          rw [show 2 + K n + r = 2 + r + K n by ring]
          field_simp

/-- **Steps 2–3 of `gd-thm:lower` (power envelopes) with `L = log K` and fixed-width shells**: `lower_step3_power`
with the named inputs `b_J(K)² ≤ C_JL`, `∫_N w_d = o(L)` and `∫_N w_{2γ_a} = o(b_a(K)²)` discharged
(`C_J = 2d|B₁|`, `N = latN d ρ K r`, `r = r_L` fixed). -/
theorem lower_step3_power_logK {d q : ℕ} (hd : 0 < d) (J : Fin q) (γ : Fin q → ℝ) (hγJ : γ J = (d : ℝ) / 2)
    (hγ : ∀ a, a ≠ J → 0 ≤ γ a ∧ γ a < (d : ℝ) / 2) {C Cd C₀ : ℝ} (hC : 0 ≤ C) (hCd : 0 ≤ Cd) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (K ρ ε' : ℕ → ℝ) (r : ℝ) (bt : ℕ → Fin q → ℝ) (R τ cb : ℝ), 0 ≤ r → 0 < cb →
      Tendsto K atTop atTop → (∀ n, 1 ≤ ρ n) → (∀ᶠ n in atTop, r < ρ n ∧ ρ n ≤ K n) →
      (∀ᶠ n in atTop, ∀ a, a ≠ J → cb * bSqP d (γ a) (K n) ≤ bt n a ^ 2) →
      Tendsto ε' atTop (𝓝 0) →
      ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v J = 1 →
        ElatC d C r (ρ n) (K n) 0 (powM C₀ (fun a => |v a|) γ) (powO C₀ (fun a => |v a|) γ) ≤
            o n * (Real.log (K n) + xco (J := J) (bt n) v ⬝ᵥ xco (J := J) (bt n) v) ∧
        EdiagC d Cd R τ (ε' n) (ρ n) (K n) (powM C₀ (fun a => |v a|) γ) (powO C₀ (fun a => |v a|) γ) ≤
            q * (C' * R ^ 2 * (2 * d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)) +
              (C' * max (2 * Vd d) cb⁻¹ * τ ^ 2 + o n) * Real.log (K n) +
              (C' * max (2 * Vd d) cb⁻¹ * τ ^ 2 + o n) *
                (xco (J := J) (bt n) v ⬝ᵥ xco (J := J) (bt n) v)) := by
  obtain ⟨C', hC', h⟩ := lower_step3_power hd J γ hγJ hγ hC hCd
  refine ⟨C', hC', fun K ρ ε' r bt R τ cb hr hcb hK hρ hρK hbt hε' => ?_⟩
  have hbJ : ∀ᶠ n in atTop, bSqP d (γ J) (K n) ≤ 2 * Vd d * Real.log (K n) := by
    filter_upwards [hK.eventually_ge_atTop 2] with n hn
    rw [hγJ]; exact bSqP_crit_le_log hd hn
  have hNJ := shell_crit_div_log hd hr hK hρK
  rw [← hγJ] at hNJ
  exact h K ρ (fun n => Real.log (K n)) ε' (fun _ => r) bt R τ (2 * Vd d) cb (by have := Vd_nonneg d; linarith)
    hcb hK hρ (Real.tendsto_log_atTop.comp hK) hbJ hbt hε' hNJ
    (fun a ha => shell_sub_div_bSqP hd (hγ a ha).1 (hγ a ha).2 hr hK hρK)

end MLEJets.Part1Lower
