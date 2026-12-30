import MLEJets.GammaSAssEFG

/-!
# `cor:matern`(c): `α²` is learned at rate `h^{d/2-2}` (`d ≥ 5`)

Paper: `sections/part1.tex`, `cor:matern`(c): "If `d ≥ 5`, all parameters are jet terms, `α²` is learned at rate
`h^{d/2-2}`". The Whittle information of the range coordinate (`a = α²`) satisfies
`J_{h,aa} · h^{d-4} → c_D ∫_{[-π,π]^d} gLim_a² > 0`, `c_D = |D|/{2(2π)^d}`, along every `h → 0⁺`; the
efficient standard deviation `Δ_{h,aa} = J_{h,aa}^{-1/2}` is therefore `≍ h^{d/2-2}`.

* **`Jh_aa_rate_d5`**: the limit and its positivity.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Partials19b

open Real Filter Topology MeasureTheory GaussianLean

variable {d : ℕ}

/-- **`cor:matern`(c), the rate of `α²`**: `J_{h,aa}h^{d-4} → c_D∫gLim_a² > 0` for `d ≥ 5`. -/
theorem Jh_aa_rate_d5 (hd5 : 5 ≤ d) {Dv a₀ β₀ : ℝ} (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hh : Tendsto hs atTop (𝓝[>] 0)) :
    0 < Dv / (2 * (2 * π) ^ d) * ∫ w, gLim (d := d) β₀ w 1 ^ 2 ∂μc d ∧
    Tendsto (fun n => Jh d Dv a₀ β₀ (hs n) 1 1 * hs n ^ (d - 4)) atTop
      (𝓝 (Dv / (2 * (2 * π) ^ d) * ∫ w, gLim (d := d) β₀ w 1 ^ 2 ∂μc d)) := by
  have hd : 0 < d := by omega
  have H := gammaSInputs_concrete (S := Set.univ) hDv hβ ha hpos hh (Or.inl hd5)
  obtain ⟨hgpos, -, -⟩ := gammaS_b_gram hd hβ ha hh H
  have hcD : 0 < Dv / (2 * (2 * π) ^ d) := by have := pi_pos; positivity
  refine ⟨mul_pos hcD (hgpos 1 (Set.mem_univ _)), ?_⟩
  obtain ⟨D, hD, hdom⟩ := H.dom
  have hlim := gSymb_tendsto_ae hd hβ ha hh (a₀ := a₀) (β₀ := β₀)
  have hM : Tendsto (fun n => ∫ w, gSymb a₀ β₀ (hs n) w 1 * gSymb a₀ β₀ (hs n) w 1 ∂μc d) atTop
      (𝓝 (∫ w, gLim (d := d) β₀ w 1 * gLim β₀ w 1 ∂μc d)) :=
    tendsto_integral_mul_of_dominated (H.meas 1 (Set.mem_univ _)) (H.meas 1 (Set.mem_univ _)) (hlim 1) (hlim 1)
      (hdom 1 (Set.mem_univ _)) (hdom 1 (Set.mem_univ _)) hD
  have hsq : (fun w => gLim (d := d) β₀ w 1 ^ 2) = fun w => gLim β₀ w 1 * gLim β₀ w 1 := funext fun w => sq _
  rw [hsq]
  refine (hM.const_mul (Dv / (2 * (2 * π) ^ d))).congr fun n => ?_
  have hn := hpos n
  rw [Jh_eq hd hβ ha hn]
  have hscl : scl (hs n) 1 = hs n ^ 2 := rfl
  rw [hscl]
  have hpow : (hs n ^ d)⁻¹ * (hs n ^ 2 * hs n ^ 2) * hs n ^ (d - 4) = 1 := by
    have : hs n ^ 2 * hs n ^ 2 * hs n ^ (d - 4) = hs n ^ d := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [mul_assoc, this, inv_mul_cancel₀ (pow_ne_zero _ hn.ne')]
  calc Dv / (2 * (2 * π) ^ d) * ∫ w, gSymb a₀ β₀ (hs n) w 1 * gSymb a₀ β₀ (hs n) w 1 ∂μc d
      = Dv / (2 * (2 * π) ^ d) * ((hs n ^ d)⁻¹ * (hs n ^ 2 * hs n ^ 2) * hs n ^ (d - 4)) *
          ∫ w, gSymb a₀ β₀ (hs n) w 1 * gSymb a₀ β₀ (hs n) w 1 ∂μc d := by rw [hpow, mul_one]
    _ = _ := by ring

end MLEJets.Partials19b

namespace MLEJets.Partials19b

open Real Filter Topology MeasureTheory GaussianLean

variable {d : ℕ}

/-- **`cor:matern`(a), `ν` unknown: `β` is learned at rate `n^{-1/2}`** (the Whittle information of the smoothness
coordinate grows like `h^{-d} ≍ n`): `J_{h,ββ} h^d → c_D∫gLim_β² > 0` along every `h → 0⁺`, `d ≥ 2`. -/
theorem Jh_bb_rate (hd2 : 2 ≤ d) {Dv a₀ β₀ : ℝ} (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hh : Tendsto hs atTop (𝓝[>] 0)) :
    0 < Dv / (2 * (2 * π) ^ d) * ∫ w, gLim (d := d) β₀ w 2 ^ 2 ∂μc d ∧
    Tendsto (fun n => Jh d Dv a₀ β₀ (hs n) 2 2 * hs n ^ d) atTop
      (𝓝 (Dv / (2 * (2 * π) ^ d) * ∫ w, gLim (d := d) β₀ w 2 ^ 2 ∂μc d)) := by
  have hd : 0 < d := by omega
  have hS : (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := by simp
  have H := gammaSInputs_concrete (S := {0, 2}) hDv hβ ha hpos hh (Or.inr ⟨hd2, le_rfl⟩)
  obtain ⟨hgpos, -, -⟩ := gammaS_b_gram hd hβ ha hh H
  have hcD : 0 < Dv / (2 * (2 * π) ^ d) := by have := pi_pos; positivity
  refine ⟨mul_pos hcD (hgpos 2 hS), ?_⟩
  obtain ⟨D, hD, hdom⟩ := H.dom
  have hlim := gSymb_tendsto_ae hd hβ ha hh (a₀ := a₀) (β₀ := β₀)
  have hM : Tendsto (fun n => ∫ w, gSymb a₀ β₀ (hs n) w 2 * gSymb a₀ β₀ (hs n) w 2 ∂μc d) atTop
      (𝓝 (∫ w, gLim (d := d) β₀ w 2 * gLim β₀ w 2 ∂μc d)) :=
    tendsto_integral_mul_of_dominated (H.meas 2 hS) (H.meas 2 hS) (hlim 2) (hlim 2)
      (hdom 2 hS) (hdom 2 hS) hD
  have hsq : (fun w => gLim (d := d) β₀ w 2 ^ 2) = fun w => gLim β₀ w 2 * gLim β₀ w 2 := funext fun w => sq _
  rw [hsq]
  refine (hM.const_mul (Dv / (2 * (2 * π) ^ d))).congr fun n => ?_
  have hn := hpos n
  rw [Jh_eq hd hβ ha hn]
  have hscl : scl (hs n) 2 = 1 := rfl
  rw [hscl]
  have hpow : (hs n ^ d)⁻¹ * (1 * 1) * hs n ^ d = 1 := by
    rw [mul_one, mul_one, inv_mul_cancel₀ (pow_ne_zero _ hn.ne')]
  calc Dv / (2 * (2 * π) ^ d) * ∫ w, gSymb a₀ β₀ (hs n) w 2 * gSymb a₀ β₀ (hs n) w 2 ∂μc d
      = Dv / (2 * (2 * π) ^ d) * ((hs n ^ d)⁻¹ * (1 * 1) * hs n ^ d) *
          ∫ w, gSymb a₀ β₀ (hs n) w 2 * gSymb a₀ β₀ (hs n) w 2 ∂μc d := by rw [hpow, mul_one]
    _ = _ := by ring

end MLEJets.Partials19b

namespace MLEJets.Partials19b

open Real Filter Topology MeasureTheory GaussianLean

variable {d : ℕ}

/-- `|log ρ₀(w)| ≤ log(dπ²+1) + 8‖w‖^{-1/4}` (a sharper form of `abs_log_rhoE_zero_le`, square integrable in every
dimension `d ≥ 1`). -/
lemma abs_log_rhoE_zero_le' {w : Fin d → ℝ} (hw : ‖w‖ ≤ π) (hw0 : w ≠ 0) :
    |Real.log (rhoE w 0)| ≤ Real.log (d * π ^ 2 + 1) + 8 * ‖w‖ ^ (-(1 / 4 : ℝ)) := by
  have hρ0 := rhoE_pos hw hw0 0
  have hup := rhoE_zero_le_const hw
  have hlo := norm_sq_le_rhoE_zero w
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hL : 0 ≤ Real.log (d * π ^ 2 + 1) := Real.log_nonneg (by have := pi_pos; nlinarith [sq_nonneg π])
  have hr : 0 ≤ 8 * ‖w‖ ^ (-(1 / 4 : ℝ)) := by positivity
  by_cases h1 : 1 ≤ rhoE w 0
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have := Real.log_le_log hρ0 (by linarith : rhoE w 0 ≤ d * π ^ 2 + 1)
    linarith
  · push Not at h1
    rw [abs_of_neg (Real.log_neg hρ0 h1), ← Real.log_inv]
    have h4 := Real.log_le_rpow_div (inv_pos.2 hρ0).le (by norm_num : (0:ℝ) < 1 / 8)
    have e : (rhoE w 0)⁻¹ ^ (1 / 8 : ℝ) = rhoE w 0 ^ (-(1 / 8 : ℝ)) := by
      rw [Real.inv_rpow hρ0.le, Real.rpow_neg hρ0.le]
    have h5 : rhoE w 0 ^ (-(1 / 8 : ℝ)) ≤ ‖w‖ ^ (-(1 / 4 : ℝ)) := by
      calc rhoE w 0 ^ (-(1 / 8 : ℝ)) ≤ (‖w‖ ^ 2) ^ (-(1 / 8 : ℝ)) :=
            rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)
        _ = ‖w‖ ^ (-(1 / 4 : ℝ)) := by
            rw [← rpow_natCast, ← rpow_mul hn.le]; norm_num
    rw [e] at h4
    have : (rhoE w 0 ^ (-(1 / 8 : ℝ))) / (1 / 8) = 8 * rhoE w 0 ^ (-(1 / 8 : ℝ)) := by ring
    linarith

/-- **`GammaSInputs` for `S ⊆ {τᶜ, β}` in every dimension `d ≥ 1`** (`gammaSInputs_of_scale_indep` needs `d ≥ 2`
because its dominating function `C + 4‖w‖^{-1/2}` is not square integrable in `d = 1`; here `C + 8‖w‖^{-1/4}`). -/
theorem gammaSInputs_tb_d1 (hd : 1 ≤ d) {Dv a₀ β₀ : ℝ} (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hh : Tendsto hs atTop (𝓝[>] 0)) :
    GammaSInputs d a₀ β₀ hs (fun n => Jh d Dv a₀ β₀ (hs n)) {0, 2} := by
  have hd0 : 0 < d := by omega
  obtain ⟨K, hK, hK2⟩ := abs_gSymb_two_le hβ ha (d := d)
  set L := Real.log (d * π ^ 2 + 1)
  have hL : 0 ≤ L := Real.log_nonneg (by have := pi_pos; nlinarith [sq_nonneg π])
  set a := 1 + K + L
  have hev : ∀ᶠ n in atTop, 0 < hs n ∧ hs n ≤ 1 := by
    have h1 : ∀ᶠ n in atTop, 0 < hs n := hh.eventually self_mem_nhdsWithin
    have h2 : ∀ᶠ n in atTop, hs n < 1 :=
      (tendsto_nhdsWithin_iff.1 hh).1.eventually (gt_mem_nhds one_pos)
    filter_upwards [h1, h2] with n a b using ⟨a, b.le⟩
  have hint : Integrable (fun w : Fin d → ℝ => (a + 8 * ‖w‖ ^ (-(1 / 4 : ℝ))) ^ 2) (μc d) := by
    have i1 := integrable_norm_rpow_cell hd0 (s := 1 / 2) (by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith)
    have hmeas : Measurable fun w : Fin d → ℝ => (a + 8 * ‖w‖ ^ (-(1 / 4 : ℝ))) ^ 2 := by fun_prop
    refine Integrable.mono' (((integrable_const (a ^ 2)).add (i1.const_mul 64)).const_mul 2)
      hmeas.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hq : (‖w‖ ^ (-(1 / 4 : ℝ))) ^ 2 = ‖w‖ ^ (-(1 / 2 : ℝ)) := by
      rw [← rpow_natCast, ← rpow_mul (norm_nonneg _)]; norm_num
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (a - 8 * ‖w‖ ^ (-(1 / 4 : ℝ))), hq]
  refine ⟨Jh_scale hd0 hDv hβ ha hpos, fun i _ => Eventually.of_forall fun n =>
    gSymb_aestronglyMeasurable hd0 hβ ha _ i, ⟨fun w => a + 8 * ‖w‖ ^ (-(1 / 4 : ℝ)), hint, ?_⟩,
    fun c _ h => gLim_indep hd0 hβ c h⟩
  intro i hi
  filter_upwards [hev] with n hn
  obtain ⟨hn0, hn1⟩ := hn
  filter_upwards [ae_cell_ne_zero hd0] with w hw'
  obtain ⟨-, hw, hw0⟩ := hw'
  have p1 : 0 ≤ 8 * ‖w‖ ^ (-(1 / 4 : ℝ)) := by positivity
  have hlog := abs_log_rhoE_zero_le' hw hw0
  rcases hi with rfl | rfl
  · simp only [gSymb, Matrix.cons_val_zero, abs_one]
    simp only [a]; linarith
  · have := hK2 (hs n) hn0 hn1 w hw hw0
    simp only [a]; linarith

/-- **`cor:matern`(a), `ν` unknown: `β` is learned at rate `n^{-1/2}` in every dimension `d ≥ 1`**. -/
theorem Jh_bb_rate_d1 (hd : 1 ≤ d) {Dv a₀ β₀ : ℝ} (hDv : 0 < Dv) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hh : Tendsto hs atTop (𝓝[>] 0)) :
    0 < Dv / (2 * (2 * π) ^ d) * ∫ w, gLim (d := d) β₀ w 2 ^ 2 ∂μc d ∧
    Tendsto (fun n => Jh d Dv a₀ β₀ (hs n) 2 2 * hs n ^ d) atTop
      (𝓝 (Dv / (2 * (2 * π) ^ d) * ∫ w, gLim (d := d) β₀ w 2 ^ 2 ∂μc d)) := by
  have hd0 : 0 < d := by omega
  have hS : (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := by simp
  have H := gammaSInputs_tb_d1 hd hDv hβ ha hpos hh
  obtain ⟨hgpos, -, -⟩ := gammaS_b_gram hd0 hβ ha hh H
  have hcD : 0 < Dv / (2 * (2 * π) ^ d) := by have := pi_pos; positivity
  refine ⟨mul_pos hcD (hgpos 2 hS), ?_⟩
  obtain ⟨D, hD, hdom⟩ := H.dom
  have hlim := gSymb_tendsto_ae hd0 hβ ha hh (a₀ := a₀) (β₀ := β₀)
  have hM : Tendsto (fun n => ∫ w, gSymb a₀ β₀ (hs n) w 2 * gSymb a₀ β₀ (hs n) w 2 ∂μc d) atTop
      (𝓝 (∫ w, gLim (d := d) β₀ w 2 * gLim β₀ w 2 ∂μc d)) :=
    tendsto_integral_mul_of_dominated (H.meas 2 hS) (H.meas 2 hS) (hlim 2) (hlim 2)
      (hdom 2 hS) (hdom 2 hS) hD
  have hsq : (fun w => gLim (d := d) β₀ w 2 ^ 2) = fun w => gLim β₀ w 2 * gLim β₀ w 2 := funext fun w => sq _
  rw [hsq]
  refine (hM.const_mul (Dv / (2 * (2 * π) ^ d))).congr fun n => ?_
  have hn := hpos n
  rw [Jh_eq hd0 hβ ha hn]
  have hscl : scl (hs n) 2 = 1 := rfl
  rw [hscl]
  have hpow : (hs n ^ d)⁻¹ * (1 * 1) * hs n ^ d = 1 := by
    rw [mul_one, mul_one, inv_mul_cancel₀ (pow_ne_zero _ hn.ne')]
  calc Dv / (2 * (2 * π) ^ d) * ∫ w, gSymb a₀ β₀ (hs n) w 2 * gSymb a₀ β₀ (hs n) w 2 ∂μc d
      = Dv / (2 * (2 * π) ^ d) * ((hs n ^ d)⁻¹ * (1 * 1) * hs n ^ d) *
          ∫ w, gSymb a₀ β₀ (hs n) w 2 * gSymb a₀ β₀ (hs n) w 2 ∂μc d := by rw [hpow, mul_one]
    _ = _ := by ring

end MLEJets.Partials19b
