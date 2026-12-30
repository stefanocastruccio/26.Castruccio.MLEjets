import MLEJets.Bridge.VerCore_57c

/-!
# `thm:lk-verify`: (F1), (F2), (F4) in the truncated case
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace MLEJets.Verify57c

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric
open scoped ENNReal

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- `e_n ≤ exp(1+|C₂||C|)` for `|ω| ≤ X^{C₂}`. -/
lemma eW_band {κ : ℕ → ℝ} {n : ℕ} {X C C₂ : ℝ} (hX : 1 ≤ X) (hκ0 : 0 ≤ κ n) (hκ1 : κ n ≤ 1) (hl : κ n * Real.log X ≤ C)
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ‖ω‖ ≤ X ^ C₂) : eW_57c κ n ω ≤ Real.exp (1 + |C₂| * |C|) := by
  have hX0 : 0 < X := by linarith
  have h4 : X ^ C₂ ≤ X ^ |C₂| := Real.rpow_le_rpow_of_exponent_le hX (le_abs_self _)
  have h5 : 1 ≤ X ^ |C₂| := Real.one_le_rpow hX (abs_nonneg _)
  have hW : 1 + ‖ω‖ ≤ 2 * X ^ |C₂| := by linarith
  have hW1 := one_le_W ω
  unfold eW_57c
  rw [Real.rpow_def_of_pos (by linarith)]
  refine Real.exp_le_exp.2 ?_
  have h6 : Real.log (1 + ‖ω‖) ≤ Real.log 2 + |C₂| * Real.log X := by
    calc _ ≤ Real.log (2 * X ^ |C₂|) := Real.log_le_log (by linarith) hW
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hX0]
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  calc Real.log (1 + ‖ω‖) * κ n ≤ (Real.log 2 + |C₂| * Real.log X) * κ n := mul_le_mul_of_nonneg_right h6 hκ0
    _ = Real.log 2 * κ n + |C₂| * (κ n * Real.log X) := by ring
    _ ≤ 1 * 1 + |C₂| * |C| := by
        refine add_le_add (mul_le_mul hl2 hκ1 hκ0 zero_le_one)
          (mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) (abs_nonneg _))
    _ = _ := by ring

/-- Growth of the envelopes. -/
lemma env_growth {X C Cs kb D μm k W : ℝ} (hX : 1 ≤ X) (hCs : 0 ≤ Cs) (hkb : 0 < kb) (hW : 1 ≤ W) (hD0 : 0 ≤ D) (hD : D ≤ X ^ C)
    (hm0 : 0 ≤ μm) (hm : μm ≤ C * Real.log X + C * Real.log W) (hk : k ≤ kb / 4)
    (hXl : Cs * |C| * (1 + 1 / (kb / 4)) ≤ X) :
    Cs * (D * μm * W ^ k) ≤ X ^ (|C| + 2) * W ^ (kb / 2) := by
  set s := kb / 4
  have hs : 0 < s := by positivity
  have hX0 : 0 < X := by linarith
  have hW0 : 0 < W := by linarith
  have hWs : 1 ≤ W ^ s := Real.one_le_rpow hW hs.le
  have hlX : Real.log X ≤ X := (Real.log_le_sub_one_of_pos hX0).trans (by linarith)
  have hlX0 := Real.log_nonneg hX
  have hlW0 := Real.log_nonneg hW
  have hlW : Real.log W ≤ W ^ s / s := Real.log_le_rpow_div hW0.le hs
  have h7 : Real.log X + Real.log W ≤ X * ((1 + 1 / s) * W ^ s) := by
    calc _ ≤ X + W ^ s / s := add_le_add hlX hlW
      _ ≤ X * W ^ s + X * (W ^ s / s) :=
          add_le_add (le_mul_of_one_le_right hX0.le hWs) (le_mul_of_one_le_left (by positivity) hX)
      _ = _ := by ring
  have h8 : μm ≤ |C| * (X * ((1 + 1 / s) * W ^ s)) := by
    calc μm ≤ C * (Real.log X + Real.log W) := by linarith
      _ ≤ |C| * (Real.log X + Real.log W) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
  have h9 : W ^ k ≤ W ^ s := Real.rpow_le_rpow_of_exponent_le hW hk
  have h10 : D ≤ X ^ |C| := hD.trans (Real.rpow_le_rpow_of_exponent_le hX (le_abs_self _))
  calc Cs * (D * μm * W ^ k) ≤ Cs * (X ^ |C| * (|C| * (X * ((1 + 1 / s) * W ^ s))) * W ^ s) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul h10 h8 hm0 (by positivity)) h9 (by positivity)
          (by positivity)) hCs
    _ = (Cs * |C| * (1 + 1 / s)) * (X ^ |C| * X * (W ^ s * W ^ s)) := by ring
    _ ≤ X * (X ^ |C| * X * (W ^ s * W ^ s)) := mul_le_mul_of_nonneg_right hXl (by positivity)
    _ = _ := by
        rw [← Real.rpow_add hW0, Real.rpow_add hX0, Real.rpow_two]; simp only [s]; ring_nf

variable {𝒟 : VerData_57c q N d} {𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ}
  {κ : ℕ → ℝ} {γ' Cb : ℝ} {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))}

/-- `M_a 1_Ω`. -/
def envI (𝒟 : VerData_57c q N d) (m : ℕ → Fin q → EuclideanSpace ℝ (Fin d) → ℝ) (κ : ℕ → ℝ) (Cs : ℝ) (n : ℕ) (a : Fin q) :
    EuclideanSpace ℝ (Fin d) → ℝ := (𝒟.Ω n).indicator (envM_57c 𝒟 m κ Cs n a)

/-- **The tail and band facts**: `C₂` with, for large `n` and every jet coordinate `a`, tails beyond `n^{C₂}` at most `1/n`. -/
lemma trunc_facts (hS : Std_57c 𝒟 𝒰 H) (ht : V2trunc_57c 𝒟 𝒰 H m κ) {tr : Prop} (h3 : V3_57c 𝒟 tr 𝒰 μ m) {Cs : ℝ} (hCs : 0 ≤ Cs) :
    ∃ C₂ : ℝ, (∀ᶠ n in atTop, varkappa_55e (𝒟.F n) 𝒟.s (𝒟.t n) ≠ ∞) ∧
      (∃ Eb : ℝ, 0 < Eb ∧ ∀ᶠ n in atTop, ∀ ω : EuclideanSpace ℝ (Fin d), ‖ω‖ ≤ (𝒟.sz n : ℝ) ^ C₂ → eW_57c κ n ω ≤ Eb) ∧
      (∀ᶠ n in atTop, ∀ a, 𝒟.noise ≠ some a →
        varkappa_55e (𝒟.F n) 𝒟.s (𝒟.t n) * ∫⁻ ω in {ω | (𝒟.sz n : ℝ) ^ C₂ < ‖ω‖},
          ENNReal.ofReal (envI 𝒟 m κ Cs n a ω ^ 2 * 𝒟.F n ω) ≤ ENNReal.ofReal ((𝒟.sz n : ℝ) ^ (-(1 : ℝ))) ∧
        ∫⁻ ω in {ω | (𝒟.sz n : ℝ) ^ C₂ < ‖ω‖}, ENNReal.ofReal (envI 𝒟 m κ Cs n a ω ^ 2)
          ∂(muT_55e (𝒟.F n) 𝒟.s (𝒟.t n)) ≤ ENNReal.ofReal ((𝒟.sz n : ℝ) ^ (-(1 : ℝ))) ∧
        ∫⁻ ω in {ω | (𝒟.sz n : ℝ) ^ C₂ < ‖ω‖}, ENNReal.ofReal (envI 𝒟 m κ Cs n a ω ^ 4)
          ∂(muT_55e (𝒟.F n) 𝒟.s (𝒟.t n)) ≤ ENNReal.ofReal ((𝒟.sz n : ℝ) ^ (-(1 : ℝ)))) ∧
      ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
        varkappa_55e (𝒟.F n) 𝒟.s (𝒟.t n) * ∫⁻ ω in {ω | (𝒟.sz n : ℝ) ^ C₂ < ‖ω‖}, ENNReal.ofReal (𝒟.F n ω) ≤
          ENNReal.ofReal ((𝒟.sz n : ℝ) ^ (-(1 : ℝ))) ∧
        varkappa_55e (𝒟.F n) 𝒟.s (𝒟.t n) * ∫⁻ ω in {ω | (𝒟.sz n : ℝ) ^ C₂ < ‖ω‖},
          ENNReal.ofReal ((1 + (𝒟.Ω n).indicator (𝒟.ru n (u, η)) ω) * 𝒟.F n ω) ≤ ENNReal.ofReal ((𝒟.sz n : ℝ) ^ (-(1 : ℝ))) ∧
        varkappa_55e (𝒟.F n) 𝒟.s (𝒟.t n) * ∫⁻ ω in {ω | (𝒟.sz n : ℝ) ^ C₂ < ‖ω‖},
          ENNReal.ofReal ((𝒟.Ω n).indicator (𝒟.ru n (u, η)) ω ^ 2 * 𝒟.F n ω) ≤ ENNReal.ofReal ((𝒟.sz n : ℝ) ^ (-(1 : ℝ))) := by
  obtain ⟨hκ0, hκt, C, β₀, hβ, hκl, hru, -, hF, hvk, hmg, hΔC⟩ := ht
  set kb := (2 * β₀ - d) / 4 with hkb
  have hkb0 : 0 < kb := by simp only [kb]; linarith
  have hδ : 0 < (2 * β₀ - d) / 2 := by linarith
  set K4 := 2 * (|C| + 2) with hK4
  have hK4' : 1 ≤ K4 := by have := abs_nonneg C; simp only [K4]; linarith
  obtain ⟨C₂, hT⟩ := truncation_55e (d := d) (β₀ := β₀) hδ C C 1 K4
  have hT := hT kb (by simp only [kb]; linarith)
  have hszt : Tendsto (fun n => (𝒟.sz n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hS.sz_top
  have hκ1 : ∀ᶠ n in atTop, κ n ≤ min 1 (kb / 4) := hκt.eventually (Iic_mem_nhds (by positivity))
  refine ⟨C₂, ?_, ⟨Real.exp (1 + |C₂| * |C|), Real.exp_pos _, ?_⟩, ?_, ?_⟩
  · filter_upwards [hvk] with n hn using ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn
  · filter_upwards [hκl, hκ1, hszt.eventually_ge_atTop 1] with n h1 h2 h3 ω hω
    exact eW_band h3 (hκ0 n) (h2.trans (min_le_left _ _)) h1 hω
  · filter_upwards [hκ1, hF, hvk, hmg, hΔC, hS.Δ_pos, hS.sz_top.eventually_ge_atTop 2,
      hszt.eventually_ge_atTop (Cs * |C| * (1 + 1 / (kb / 4))), hS.good] with n k1 k2 k3 k4 k5 k6 k7 k8 hG a ha
    have hX2 : (2 : ℝ) ≤ 𝒟.sz n := by exact_mod_cast k7
    have hX : (1 : ℝ) ≤ 𝒟.sz n := by linarith
    have hm0 := (h3.1 a ha).2.1 n
    have hmeas : Measurable (envI 𝒟 m κ Cs n a) := by
      refine Measurable.indicator ?_ hG.Ω_meas
      have := (h3.1 a ha).1 n
      unfold envM_57c eW_57c; fun_prop
    have hW := one_le_W (d := d)
    have hg0 : ∀ ω, 0 ≤ envI 𝒟 m κ Cs n a ω := fun ω => indicator_nonneg (fun ω _ => by
      have := (k6 a).le; have := hm0 ω; unfold envM_57c eW_57c; positivity) ω
    have hg1 : ∀ ω, envI 𝒟 m κ Cs n a ω ≤ (𝒟.sz n : ℝ) ^ (|C| + 2) * (1 + ‖ω‖) ^ (kb / 2) := by
      intro ω
      by_cases hω : ω ∈ 𝒟.Ω n
      · unfold envI; rw [indicator_of_mem hω]
        exact env_growth hX hCs hkb0 (hW ω) (k6 a).le (k5 a ha) (hm0 ω) (k4 a ha ω hω) (k1.trans (min_le_right _ _)) k8
      · unfold envI; rw [indicator_of_notMem hω]; positivity
    have hy1 : ∀ ω : EuclideanSpace ℝ (Fin d), 1 ≤ (𝒟.sz n : ℝ) ^ (|C| + 2) * (1 + ‖ω‖) ^ (kb / 2) := fun ω =>
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hX (by positivity)) (Real.one_le_rpow (hW ω) (by positivity))
    have hy2 : ∀ ω : EuclideanSpace ℝ (Fin d), ((𝒟.sz n : ℝ) ^ (|C| + 2) * (1 + ‖ω‖) ^ (kb / 2)) ^ 2 =
        (𝒟.sz n : ℝ) ^ K4 * (1 + ‖ω‖) ^ kb := fun ω => by
      have := hW ω
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (kb / 2)), ← Real.rpow_mul (by linarith),
        ← Real.rpow_mul (by linarith)]
      congr 2 <;> push_cast <;> ring
    have A := hT (𝒟.sz n) k7 (𝒟.t n) 𝒟.s (𝒟.F n) _ hG.F_meas hmeas hG.F_nonneg k2 k3 (fun ω => by
      rw [abs_of_nonneg (hg0 ω), ← hy2]
      exact (hg1 ω).trans (by nlinarith [hy1 ω]))
    have A' := hT (𝒟.sz n) k7 (𝒟.t n) 𝒟.s (𝒟.F n) _ hG.F_meas (hmeas.pow_const 2) hG.F_nonneg k2 k3 (fun ω => by
      rw [abs_of_nonneg (sq_nonneg _), ← hy2]; exact pow_le_pow_left₀ (hg0 ω) (hg1 ω) 2)
    simp only [← pow_mul] at A'
    exact ⟨A.1, A.2, A'.2⟩
  · filter_upwards [hκ1, hF, hvk, hru, hS.sz_top.eventually_ge_atTop 2, hS.r_meas, hS.r_pos,
      hszt.eventually_ge_atTop (|C| + 2), hS.good] with n k1 k2 k3 k4 k7 k9 k10 k8 hG u hu η hη
    have hX2 : (2 : ℝ) ≤ 𝒟.sz n := by exact_mod_cast k7
    have hX : (1 : ℝ) ≤ 𝒟.sz n := by linarith
    have hW := one_le_W (d := d)
    set r := (𝒟.Ω n).indicator (𝒟.ru n (u, η)) with hrdef
    have hrm : Measurable r := (k9 u hu η hη).indicator hG.Ω_meas
    have hkb1 : ∀ ω : EuclideanSpace ℝ (Fin d), 1 ≤ (1 + ‖ω‖) ^ kb := fun ω => Real.one_le_rpow (hW ω) hkb0.le
    have hr0 : ∀ ω, 0 ≤ 1 + r ω := fun ω => by
      by_cases hω : ω ∈ 𝒟.Ω n
      · simp only [r]; rw [indicator_of_mem hω]; exact k10 u hu η hη ω hω
      · simp only [r]; rw [indicator_of_notMem hω]; norm_num
    have hrup : ∀ ω, 1 + r ω ≤ (|C| + 1) * (1 + ‖ω‖) ^ kb := fun ω => by
      by_cases hω : ω ∈ 𝒟.Ω n
      · simp only [r]; rw [indicator_of_mem hω]
        have h5 : eW_57c κ n ω ≤ (1 + ‖ω‖) ^ kb :=
          Real.rpow_le_rpow_of_exponent_le (hW ω) (k1.trans ((min_le_right _ _).trans (by linarith)))
        have h6 : 0 ≤ eW_57c κ n ω := by have := hW ω; unfold eW_57c; positivity
        calc _ ≤ C * eW_57c κ n ω := k4 u hu η hη ω hω
          _ ≤ |C| * eW_57c κ n ω := mul_le_mul_of_nonneg_right (le_abs_self _) h6
          _ ≤ |C| * (1 + ‖ω‖) ^ kb := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
          _ ≤ _ := by linarith [hkb1 ω]
      · simp only [r]; rw [indicator_of_notMem hω]
        have := mul_nonneg (abs_nonneg C) (zero_le_one.trans (hkb1 ω))
        linarith [hkb1 ω]
    have hXK : (𝒟.sz n : ℝ) ≤ (𝒟.sz n : ℝ) ^ K4 := by
      calc (𝒟.sz n : ℝ) = (𝒟.sz n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX hK4'
    have hZ : ∀ ω : EuclideanSpace ℝ (Fin d), 1 + (|C| + 1) * (1 + ‖ω‖) ^ kb ≤ (𝒟.sz n : ℝ) ^ K4 * (1 + ‖ω‖) ^ kb :=
      fun ω => by
        calc _ ≤ (|C| + 2) * (1 + ‖ω‖) ^ kb := by linarith [hkb1 ω]
          _ ≤ _ := mul_le_mul_of_nonneg_right (k8.trans hXK) (by linarith [hkb1 ω])
    have hZ1 : ∀ ω : EuclideanSpace ℝ (Fin d), 1 ≤ (𝒟.sz n : ℝ) ^ K4 * (1 + ‖ω‖) ^ kb := fun ω => by
      have : 0 ≤ (|C| + 1) * (1 + ‖ω‖) ^ kb := (hr0 ω).trans (hrup ω)
      linarith [hZ ω]
    have T1 := (hT (𝒟.sz n) k7 (𝒟.t n) 𝒟.s (𝒟.F n) (fun _ => 1) hG.F_meas measurable_const hG.F_nonneg k2 k3
      (fun ω => by rw [abs_one]; exact hZ1 ω)).1
    have T2 := (hT (𝒟.sz n) k7 (𝒟.t n) 𝒟.s (𝒟.F n) (fun ω => √(1 + r ω)) hG.F_meas (by fun_prop) hG.F_nonneg k2 k3
      (fun ω => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by linarith [hZ1 ω])]
        have h9 : 1 + r ω ≤ (𝒟.sz n : ℝ) ^ K4 * (1 + ‖ω‖) ^ kb := (hrup ω).trans (by linarith [hZ ω])
        nlinarith [hZ1 ω])).1
    have T3 := (hT (𝒟.sz n) k7 (𝒟.t n) 𝒟.s (𝒟.F n) r hG.F_meas hrm hG.F_nonneg k2 k3 (fun ω => by
        refine le_trans (abs_le.2 ⟨?_, ?_⟩) (hZ ω) <;> linarith [hr0 ω, hrup ω])).1
    simp only [one_pow, one_mul] at T1
    simp only [Real.sq_sqrt (hr0 _)] at T2
    exact ⟨T1, T2, T3⟩

lemma quadF_ind {F : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} {n : ℕ} {t : Fin n → EuclideanSpace ℝ (Fin d)}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hoff : ∀ ω ∉ Ω, F ω = 0) (r : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ) (a : Fin n → ℂ) :
    quadF_57c F s t (Ω.indicator r) ρ a = quadF_57c F s t r ρ a := by
  unfold quadF_57c
  congr 1
  refine lintegral_congr fun ω => ?_
  by_cases hω : ω ∈ Ω
  · rw [indicator_of_mem hω]
  · rw [hoff ω hω, mul_zero, mul_zero]

/-- **(F1), (F2), (F4) in the truncated case**, for a measure `μ ≤ Kμ_T`. -/
theorem trunc_core (hS : Std_57c 𝒟 𝒰 H) (h2 : V2_57c 𝒟 𝒰 H m γ' κ Cb) (ht : V2trunc_57c 𝒟 𝒰 H m κ) (h3 : V3_57c 𝒟 True 𝒰 μ m)
    (hμΩ : ∀ᶠ n in atTop, ∀ᵐ ω ∂(μ n), ω ∈ 𝒟.Ω n)
    (hμT : ∃ K : ℝ, ∀ᶠ n in atTop, μ n ≤ ENNReal.ofReal K • muT_55e (𝒟.F n) 𝒟.s (𝒟.t n)) :
    F1_57c 𝒟 𝒰 H ∧ F2_57c 𝒟 𝒰 H ∧ F4_57c 𝒟 μ (envM_57c 𝒟 m κ (Cst Cb)) := by
  have hC1 : 1 ≤ Cst Cb := le_max_left _ _
  have hC0 : 0 < Cst Cb := by linarith
  have hκ0 := ht.1
  obtain ⟨C₂, hvk, ⟨Eb, hEb, hband⟩, htM, htr⟩ := trunc_facts hS ht h3 hC0.le
  have hszt : Tendsto (fun n => (𝒟.sz n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hS.sz_top
  have hinv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (𝒟.sz n : ℝ) ^ (-(1 : ℝ)) ≤ ε := fun ε hε =>
    ((tendsto_rpow_neg_atTop one_pos).comp hszt).eventually (Iic_mem_nhds hε)
  -- `Δm → 0` on bands
  have hsm : ∀ a, 𝒟.noise ≠ some a → ∀ A : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ ω ∈ 𝒟.Ω n, ‖ω‖ ≤ (𝒟.sz n : ℝ) ^ A →
      𝒟.Δ n a * m n a ω ≤ ε := by
    intro a ha A ε hε
    rcases (h3.1 a ha).2.2.2 with h | h
    · exact (h ε hε).mono fun n hn ω hω _ => hn ω hω
    · exact h.2.2 A ε hε
  have hsM : ∀ a, 𝒟.noise ≠ some a → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ ω ∈ 𝒟.Ω n, ‖ω‖ ≤ (𝒟.sz n : ℝ) ^ C₂ →
      envM_57c 𝒟 m κ (Cst Cb) n a ω ≤ ε := by
    intro a ha ε hε
    filter_upwards [hsm a ha C₂ (ε / (Cst Cb * Eb)) (by positivity), hband, hS.Δ_pos] with n h1 h4 h5 ω hω hωA
    have hx : 0 ≤ 𝒟.Δ n a * m n a ω := mul_nonneg (h5 a).le ((h3.1 a ha).2.1 n ω)
    have he := zero_le_one.trans (one_le_eW (d := d) hκ0 n ω)
    calc _ ≤ Cst Cb * ((ε / (Cst Cb * Eb)) * Eb) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (h1 ω hω hωA) (h4 ω hωA) he (by positivity)) hC0.le
      _ = ε := by field_simp
  have hE := (bounds_57c hκ0 (fun a ha => (h3.1 a ha).2.1) hS.Δ_pos h2).1
  have hM0 : ∀ᶠ n in atTop, ∀ a, 𝒟.noise ≠ some a → ∀ ω, 0 ≤ envM_57c 𝒟 m κ (Cst Cb) n a ω := by
    filter_upwards [hS.Δ_pos] with n hn a ha ω
    have := (hn a).le
    have := (h3.1 a ha).2.1 n ω
    have := zero_le_one.trans (one_le_eW (d := d) hκ0 n ω)
    unfold envM_57c; positivity
  -- `∫M^k` below and above the cut
  obtain ⟨K, hK⟩ := hμT
  have hsplit : ∀ a, 𝒟.noise ≠ some a → ∀ k : ℕ, k = 2 ∨ k = 4 → ∀ᶠ n in atTop,
      ∫⁻ ω, ENNReal.ofReal (envM_57c 𝒟 m κ (Cst Cb) n a ω ^ k) ∂(μ n) ≤
        ENNReal.ofReal ((Cst Cb * Eb) ^ k) * ∫⁻ ω, ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ k) ∂(μ n) +
          ENNReal.ofReal K * ENNReal.ofReal ((𝒟.sz n : ℝ) ^ (-(1 : ℝ))) := by
    intro a ha k hk
    filter_upwards [hband, hS.Δ_pos, htM, hK, hμΩ] with n h1 h4 h5 h6 h7
    set S : Set (EuclideanSpace ℝ (Fin d)) := {ω | (𝒟.sz n : ℝ) ^ C₂ < ‖ω‖}
    have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
    rw [← lintegral_add_compl _ hSm, add_comm]
    refine add_le_add ?_ ?_
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans (setLIntegral_mono' hSm.compl fun ω hω => ?_) (setLIntegral_le_lintegral _ _)
      have hx : 0 ≤ 𝒟.Δ n a * m n a ω := mul_nonneg (h4 a).le ((h3.1 a ha).2.1 n ω)
      have he := zero_le_one.trans (one_le_eW (d := d) hκ0 n ω)
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hC0.le (mul_nonneg hx he)) ?_ k)
      calc _ ≤ Cst Cb * (𝒟.Δ n a * m n a ω * Eb) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1 ω (not_lt.1 hω)) hx) hC0.le
        _ = _ := by ring
    · calc _ = ∫⁻ ω in S, ENNReal.ofReal (envI 𝒟 m κ (Cst Cb) n a ω ^ k) ∂(μ n) := by
            refine lintegral_congr_ae (ae_restrict_of_ae (h7.mono fun ω hω => ?_))
            show _ = ENNReal.ofReal (envI 𝒟 m κ (Cst Cb) n a ω ^ k)
            unfold envI; rw [indicator_of_mem hω]
        _ ≤ ENNReal.ofReal K * ∫⁻ ω in S, ENNReal.ofReal (envI 𝒟 m κ (Cst Cb) n a ω ^ k)
              ∂(muT_55e (𝒟.F n) 𝒟.s (𝒟.t n)) := by
            refine (lintegral_mono' (Measure.restrict_mono le_rfl h6) le_rfl).trans ?_
            rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
        _ ≤ _ := by
            refine mul_le_mul_right ?_ _
            rcases hk with rfl | rfl
            · exact (h5 a ha).2.1
            · exact (h5 a ha).2.2
  refine ⟨?_, fun T ε hε => ?_, fun a ha => ⟨?_, ?_, ?_, fun A ε hε => ?_⟩, fun e he => ⟨(h3.2 e he).2.1, (h3.2 e he).2.2⟩⟩
  · -- (F1)
    obtain ⟨c', C', hc', hrn⟩ := rn_range h3
    obtain ⟨-, -, C, β₀, -, -, -, hr, -⟩ := ht
    obtain ⟨cA, CA, hcA, hr⟩ := hr C₂
    set c := min (min cA c') 1
    have hc : 0 < c := lt_min (lt_min hcA hc') one_pos
    set B := |CA| + |C'| + 1
    have hB1 : 1 ≤ B := by have := abs_nonneg CA; have := abs_nonneg C'; simp only [B]; linarith
    refine ⟨c / 2, 2 * B + 1, by positivity, ?_⟩
    filter_upwards [hr, hrn, hvk, htr, hS.r_meas, hS.r_pos, hinv (1 / 2) (by norm_num), hS.good] with n h1 h4 h5 h6 h7 h8 h9 hG u hu η hη
    obtain ⟨t1, t2, t3⟩ := h6 u hu η hη
    set r := (𝒟.Ω n).indicator (𝒟.ru n (u, η)) with hrdef
    have hrm : Measurable r := (h7 u hu η hη).indicator hG.Ω_meas
    have hr0 : ∀ ω, 0 ≤ 1 + r ω := fun ω => by
      by_cases hω : ω ∈ 𝒟.Ω n
      · simp only [r]; rw [indicator_of_mem hω]; exact h8 u hu η hη ω hω
      · simp only [r]; rw [indicator_of_notMem hω]; norm_num
    have hrb : ∀ ω, ‖ω‖ ≤ (𝒟.sz n : ℝ) ^ C₂ → c ≤ 1 + r ω ∧ 1 + r ω ≤ B := fun ω hωA => by
      by_cases hω : ω ∈ 𝒟.Ω n
      · simp only [r]; rw [indicator_of_mem hω]
        have := h1 u hu η hη ω hω hωA
        exact ⟨((min_le_left _ _).trans (min_le_left _ _)).trans this.1,
          by have := abs_nonneg C'; simp only [B]; linarith [le_abs_self CA]⟩
      · simp only [r]; rw [indicator_of_notMem hω, add_zero]; exact ⟨min_le_right _ _, hB1⟩
    have hρ := h4 u hu
    have hρ' : c ≤ 1 + 𝒟.rn n u ∧ 1 + 𝒟.rn n u ≤ B := ⟨((min_le_left _ _).trans (min_le_right _ _)).trans hρ.1,
      by have := abs_nonneg CA; simp only [B]; linarith [le_abs_self C', hρ.2]⟩
    constructor
    · intro a
      have h := spec_trunc_57c hG.F_meas hG.F_int hG.F_nonneg h5 hrm hr0 hc.le (zero_le_one.trans hB1) hrb hρ'
        (t1.trans (ENNReal.ofReal_le_ofReal h9))
        (t2.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (h9.trans (by norm_num)))) a
      rw [quadF_ind hG.F_off] at h
      exact ⟨h.1, h.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)⟩
    · refine (sigma_mono_57c (Ω := 𝒟.Ω n) hG.F_nonneg hG.F_off (h := fun ω => |r ω|) (fun ω hω => ?_) _).trans
        (sigma_trunc_57c hG.F_meas hG.F_nonneg (g := fun ω => |r ω|) (by fun_prop) (A := (𝒟.sz n : ℝ) ^ C₂) (B1 := B ^ 2)
          (B2 := 1) (B3 := B ^ 2) (by linarith) (sq_nonneg _) zero_le_one (fun ω hω => ?_) ?_ ?_ ?_)
      · simp only [r]; rw [indicator_of_mem hω]
      · rw [sq_abs]
        have := (hrb ω hω).2
        exact sq_le_sq' (by linarith [hr0 ω]) (by linarith)
      · simp only [sq_abs]; exact t3.trans (ENNReal.ofReal_le_ofReal (h9.trans (by norm_num)))
      · exact sq_le_sq' (by linarith [hρ'.1]) (by linarith [hρ'.2])
      · nlinarith
  · -- (F2)
    have h6 : ∀ᶠ n in atTop, ∀ a, 𝒟.noise ≠ some a → ∀ ω ∈ 𝒟.Ω n, ‖ω‖ ≤ (𝒟.sz n : ℝ) ^ C₂ →
        envM_57c 𝒟 m κ (Cst Cb) n a ω ≤ ε / 2 := by
      rw [eventually_all]; intro a
      by_cases ha : 𝒟.noise = some a
      · exact Eventually.of_forall fun n h => absurd ha h
      · filter_upwards [hsM a ha (ε / 2) (by positivity)] with n hn _ using hn
    have h7 : ∀ᶠ n in atTop, ∀ a, 𝒟.noise = some a → |𝒟.rnd n a| ≤ ε := by
      rw [eventually_all]; intro a
      by_cases ha : 𝒟.noise = some a
      · filter_upwards [rnd_small hS.s_pos h3 hS.Δ_pos hε ha] with n hn _ using hn
      · exact Eventually.of_forall fun n h => absurd h ha
    filter_upwards [h6, h7, hE, htM, hM0, hinv (ε ^ 2 / 2) (by positivity), hS.good] with n h6 h7 h8 h9 h10 h11 hG u hu _ η hη a
    by_cases ha : 𝒟.noise = some a
    · refine sigma_le_57c hG.F_nonneg hG.F_off hε.le (fun ω hω => ?_) (h7 a ha)
      rw [((h8 ω hω).2 u hu η hη).2.2 a ha, abs_zero]; exact hε.le
    · have hmeas : Measurable (envI 𝒟 m κ (Cst Cb) n a) := by
        refine Measurable.indicator ?_ hG.Ω_meas
        have := (h3.1 a ha).1 n
        unfold envM_57c eW_57c; fun_prop
      refine (sigma_mono_57c (Ω := 𝒟.Ω n) hG.F_nonneg hG.F_off (h := envI 𝒟 m κ (Cst Cb) n a) (fun ω hω => ?_) _).trans
        (sigma_trunc_57c hG.F_meas hG.F_nonneg hmeas (A := (𝒟.sz n : ℝ) ^ C₂) (B1 := (ε / 2) ^ 2) (B2 := ε ^ 2 / 2)
          (B3 := 0) hε.le (sq_nonneg _) (by positivity) (fun ω hω => ?_)
          ((h9 a ha).1.trans (ENNReal.ofReal_le_ofReal h11)) ?_ ?_)
      · unfold envI; rw [indicator_of_mem hω]; exact ((h8 ω hω).2 u hu η hη).1 a ha
      · by_cases hωΩ : ω ∈ 𝒟.Ω n
        · unfold envI; rw [indicator_of_mem hωΩ]; exact pow_le_pow_left₀ (h10 a ha ω) (h6 a ha ω hωΩ hω) 2
        · unfold envI; rw [indicator_of_notMem hωΩ, zero_pow two_ne_zero]; positivity
      · rw [rnd_jet ha]; norm_num
      · nlinarith [sq_nonneg ε]
  · filter_upwards [hM0] with n hn using hn a ha
  · obtain ⟨C2, hC2⟩ := (h3.1 a ha).2.2.1
    refine ⟨(Cst Cb * Eb) ^ 2 * |C2| + |K| * 1, ?_⟩
    filter_upwards [hsplit a ha 2 (Or.inl rfl), hC2, hinv 1 one_pos] with n h1 h4 h5
    refine h1.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (abs_nonneg K)]
    exact add_le_add (mul_le_mul_right (h4.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))) _)
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _)) (ENNReal.ofReal_le_ofReal h5))
  · -- fourth moments
    have h4 : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 4) ∂(μ n)) atTop (𝓝 0) := by
      rcases (h3.1 a ha).2.2.2 with h | h
      · -- from the sup norm: the bounded-case argument
        obtain ⟨C2, hC2⟩ := (h3.1 a ha).2.2.1
        rw [ENNReal.tendsto_nhds_zero]
        intro ε hε
        rcases eq_or_ne ε ∞ with rfl | hεt
        · exact Eventually.of_forall fun n => le_top
        set e := ε.toReal
        have he0 : 0 < e := ENNReal.toReal_pos hε.ne' hεt
        have hK' : 0 < |C2| + 1 := by positivity
        filter_upwards [h (√(e / (|C2| + 1))) (by positivity), hC2, hS.Δ_pos, hμΩ] with n h4 h5 h6 h7
        calc ∫⁻ ω, ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 4) ∂(μ n)
            ≤ ∫⁻ ω, ENNReal.ofReal (e / (|C2| + 1)) * ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 2) ∂(μ n) := by
              refine lintegral_mono_ae (h7.mono fun ω hω => ?_)
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hx : 0 ≤ 𝒟.Δ n a * m n a ω := mul_nonneg (h6 a).le ((h3.1 a ha).2.1 n ω)
              have h8 := pow_le_pow_left₀ hx (h4 ω hω) 2
              rw [Real.sq_sqrt (by positivity)] at h8
              calc _ = (𝒟.Δ n a * m n a ω) ^ 2 * (𝒟.Δ n a * m n a ω) ^ 2 := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
          _ = ENNReal.ofReal (e / (|C2| + 1)) * ∫⁻ ω, ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 2) ∂(μ n) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (e / (|C2| + 1)) * ENNReal.ofReal |C2| :=
              mul_le_mul_right (h5.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))) _
          _ ≤ ε := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hεt]
              refine ENNReal.ofReal_le_ofReal ?_
              calc e / (|C2| + 1) * |C2| = e * (|C2| / (|C2| + 1)) := by ring
                _ ≤ e * 1 := mul_le_mul_of_nonneg_left ((div_le_one hK').2 (by linarith)) he0.le
                _ = e := mul_one _
      · exact h.2.1
    have h8 : Tendsto (fun n => ENNReal.ofReal ((Cst Cb * Eb) ^ 4) *
        ∫⁻ ω, ENNReal.ofReal ((𝒟.Δ n a * m n a ω) ^ 4) ∂(μ n) +
          ENNReal.ofReal K * ENNReal.ofReal ((𝒟.sz n : ℝ) ^ (-(1 : ℝ)))) atTop (𝓝 0) := by
      have h9 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((Cst Cb * Eb) ^ 4)) h4 (Or.inr ENNReal.ofReal_ne_top)
      have h10 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K)
        (ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop one_pos).comp hszt)) (Or.inr ENNReal.ofReal_ne_top)
      simpa using h9.add h10
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h8 (Eventually.of_forall fun _ => bot_le)
      (hsplit a ha 4 (Or.inr rfl))
  · -- `sup_{|ω| ≤ A}M_a → 0`
    have hCE : 0 < Cst Cb * (1 + |A|) := by positivity
    filter_upwards [hsm a ha 1 (ε / (Cst Cb * (1 + |A|))) (by positivity), hszt.eventually_ge_atTop A, hS.Δ_pos,
      ht.2.1.eventually (Iic_mem_nhds one_pos)] with n h1 h4 h5 h6 ω hω hωA
    have hx : 0 ≤ 𝒟.Δ n a * m n a ω := mul_nonneg (h5 a).le ((h3.1 a ha).2.1 n ω)
    have h7 : eW_57c κ n ω ≤ 1 + |A| := by
      calc _ ≤ (1 + ‖ω‖) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_W ω) h6
        _ ≤ _ := by rw [Real.rpow_one]; linarith [le_abs_self A]
    have he := zero_le_one.trans (one_le_eW (d := d) hκ0 n ω)
    calc _ ≤ Cst Cb * ((ε / (Cst Cb * (1 + |A|))) * (1 + |A|)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (h1 ω hω ?_) h7 he (by positivity)) hC0.le
          rw [Real.rpow_one]; exact hωA.trans h4
      _ = ε := by field_simp

end MLEJets.Verify57c
