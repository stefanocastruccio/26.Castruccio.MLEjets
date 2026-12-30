import MLEJets.GammaSScale

/-!
# `thm:gammaS`(b), `d = 4`: the decoupling bounds for the concrete Whittle information

Paper: `supp/part3.tex`, proof of Theorem `thm:gammaS`(a) and (b) (`d = 4`: `a` is a boundary coordinate, (a) applies
since `|s_a| ≤ Cm_2`, and `J_{h,aa}` is computed in Example `ex:matern`).

For `J_h = Jh 4 Dv a₀ β₀ h`:
* `Jh_cross_le`: `|J_{h,ab}| ≤ Ch^{-2} = C(h^{-d})^{1/2}` for `b ∈ {τᶜ, β}`, `0 < h ≤ 1`
  (`|g_a| ≤ β₀|w|^{-2}`, `|g_b| ≤ A + 4|w|^{-1/2}`, and `|w|^{-2}`, `|w|^{-5/2}` are integrable on `[-π,π]^4`);
* `Jh_diag_ge`: `J_{h,bb} ≥ ch^{-4}` eventually, for `b ∈ {τᶜ, β}` (`∫g_β² → ∫Λ₀² > 0`);
* `Jh_aa_ge_of_asymp`: `J_{h,aa} ≥ c log(1/h)` eventually, from `∫_{C_h}s_a² ∼ 2π²β₀²log(1/h)`;
* `gammaSDecouple_concrete`: `GammaSDecouple` from that asymptotic alone;
* `gammaS_b_d4_concrete'`: **`thm:gammaS`(b) for `d = 4` with the single input `∫_{C_h}s_a² ∼ 2π²β₀²log(1/h)`**.
-/

namespace MLEJets.Partials19b

open Real Filter Topology MeasureTheory Matrix Metric
open GaussianLean GaussianLean.Skeleton

variable {d : ℕ}

lemma mem_zero_two {b : Fin 3} (hb : b ∈ ({0, 2} : Set (Fin 3))) : b = 0 ∨ b = 2 := by
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hb

/-- `|g_b| ≤ A + 4‖w‖^{-1/2}` for `b ∈ {τᶜ, β}`, `0 < h ≤ 1`, `w ∈ [-π,π]^d∖{0}`. -/
lemma abs_gSymb_tb_le {β₀ a₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) :
    ∃ A, 0 ≤ A ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ w : Fin d → ℝ, ‖w‖ ≤ π → w ≠ 0 →
      ∀ b ∈ ({0, 2} : Set (Fin 3)), |gSymb a₀ β₀ h w b| ≤ A + 4 * ‖w‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K, hK, hK2⟩ := abs_gSymb_two_le hβ ha (d := d)
  set L := Real.log (d * π ^ 2 + 1)
  have hL : 0 ≤ L := Real.log_nonneg (by have := pi_pos; nlinarith [sq_nonneg π])
  refine ⟨1 + K + L, by positivity, fun h h0 h1 w hw hw0 b hb => ?_⟩
  have p1 : 0 ≤ 4 * ‖w‖ ^ (-(1 / 2 : ℝ)) := by positivity
  rcases mem_zero_two hb with rfl | rfl
  · simp only [gSymb, Matrix.cons_val_zero, abs_one]; linarith
  · have := hK2 h h0 h1 w hw hw0
    have := abs_log_rhoE_zero_le hw hw0
    linarith

lemma scl_one_mul {h : ℝ} {b : Fin 3} (hb : b ∈ ({0, 2} : Set (Fin 3))) : scl h 1 * scl h b = h ^ 2 := by
  rcases mem_zero_two hb with rfl | rfl <;> simp [scl]

lemma scl_mul_self {h : ℝ} {b : Fin 3} (hb : b ∈ ({0, 2} : Set (Fin 3))) : scl h b * scl h b = 1 := by
  rcases mem_zero_two hb with rfl | rfl <;> simp [scl]

/-- **Cross entries, `d = 4`**: `|J_{h,ab}| ≤ Ch^{-2}` for `b ∈ {τᶜ, β}`, `0 < h ≤ 1`. -/
lemma Jh_cross_le {Dv a₀ β₀ : ℝ} (hβ : (4 : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) :
    ∃ C, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ b ∈ ({0, 2} : Set (Fin 3)), |Jh 4 Dv a₀ β₀ h 1 b| ≤ C * (h ^ 2)⁻¹ := by
  have hβ' : ((4 : ℕ) : ℝ) < 2 * β₀ := by exact_mod_cast hβ
  have hβ0 : 0 < β₀ := by linarith
  obtain ⟨A, hA, hAb⟩ := abs_gSymb_tb_le hβ' ha
  set Φ : (Fin 4 → ℝ) → ℝ := fun w => β₀ * A * ‖w‖ ^ (-(2 : ℝ)) + 4 * β₀ * ‖w‖ ^ (-(5 / 2 : ℝ))
  have hΦ : Integrable Φ (μc 4) :=
    ((integrable_norm_rpow_cell (by norm_num) (s := 2) (by norm_num)).const_mul _).add
      ((integrable_norm_rpow_cell (by norm_num) (s := 5 / 2) (by norm_num)).const_mul _)
  refine ⟨|Dv / (2 * (2 * π) ^ 4)| * ∫ w, Φ w ∂μc 4, fun h h0 h1 b hb => ?_⟩
  rw [Jh_eq (by norm_num) hβ' ha h0, scl_one_mul hb]
  have hI : |∫ w, gSymb a₀ β₀ h w 1 * gSymb a₀ β₀ h w b ∂μc 4| ≤ ∫ w, Φ w ∂μc 4 := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hΦ ?_
    filter_upwards [ae_cell_ne_zero (by norm_num : 0 < 4)] with w hw'
    obtain ⟨-, hw, hw0⟩ := hw'
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hg1 := (abs_gSymb_one_le hβ' ha h hw hw0).trans (inv_rhoE_zero_le hβ0.le hw0)
    have h2 := hAb h h0 h1 w hw hw0 b hb
    rw [Real.norm_eq_abs, abs_mul]
    have e : ‖w‖ ^ (-(2 : ℝ)) * ‖w‖ ^ (-(1 / 2 : ℝ)) = ‖w‖ ^ (-(5 / 2 : ℝ)) := by
      rw [← rpow_add hn]; norm_num
    calc |gSymb a₀ β₀ h w 1| * |gSymb a₀ β₀ h w b|
        ≤ (β₀ * ‖w‖ ^ (-(2 : ℝ))) * (A + 4 * ‖w‖ ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hg1 h2 (abs_nonneg _) (by positivity)
      _ = Φ w := by simp only [Φ]; rw [← e]; ring
  have hh4 : (h ^ 4)⁻¹ * h ^ 2 = (h ^ 2)⁻¹ := by field_simp
  rw [show Dv / (2 * (2 * π) ^ 4) * (h ^ 4)⁻¹ * h ^ 2 * ∫ w, gSymb a₀ β₀ h w 1 * gSymb a₀ β₀ h w b ∂μc 4 =
      Dv / (2 * (2 * π) ^ 4) * ((h ^ 4)⁻¹ * h ^ 2) * ∫ w, gSymb a₀ β₀ h w 1 * gSymb a₀ β₀ h w b ∂μc 4 by ring,
    hh4, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (h ^ 2)⁻¹)]
  have : 0 ≤ (h ^ 2)⁻¹ := by positivity
  calc |Dv / (2 * (2 * π) ^ 4)| * (h ^ 2)⁻¹ * |∫ w, gSymb a₀ β₀ h w 1 * gSymb a₀ β₀ h w b ∂μc 4|
      ≤ |Dv / (2 * (2 * π) ^ 4)| * (h ^ 2)⁻¹ * ∫ w, Φ w ∂μc 4 :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by ring

/-- **Diagonal entries `τᶜ, β`, `d = 4`**: `J_{h,bb} ≥ ch^{-4}` eventually. -/
lemma Jh_diag_ge {Dv a₀ β₀ : ℝ} (hDv : 0 < Dv) (hβ : (4 : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) {hs : ℕ → ℝ}
    (hpos : ∀ n, 0 < hs n) (hh : Tendsto hs atTop (𝓝[>] 0)) :
    ∃ c, 0 < c ∧ ∀ b ∈ ({0, 2} : Set (Fin 3)), ∀ᶠ n in atTop, c * (hs n ^ 4)⁻¹ ≤ Jh 4 Dv a₀ β₀ (hs n) b b := by
  have hβ' : ((4 : ℕ) : ℝ) < 2 * β₀ := by exact_mod_cast hβ
  have H := gammaSInputs_concrete hDv hβ' ha hpos hh (S := {0, 2}) (Or.inr ⟨by norm_num, le_rfl⟩)
  have h2 : (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := by simp
  obtain ⟨hposI, -, -⟩ := gammaS_b_gram (by norm_num) hβ' ha hh H
  set I := ∫ w, gLim (d := 4) β₀ w 2 ^ 2 ∂μc 4
  have hI : 0 < I := hposI 2 h2
  obtain ⟨D, hD, hdom⟩ := H.dom
  have hconv := tendsto_integral_mul_of_dominated (H.meas 2 h2) (H.meas 2 h2)
    (gSymb_tendsto_ae (by norm_num) hβ' ha hh 2) (gSymb_tendsto_ae (by norm_num) hβ' ha hh 2)
    (hdom 2 h2) (hdom 2 h2) hD
  have hIeq : ∫ w, gLim (d := 4) β₀ w 2 * gLim β₀ w 2 ∂μc 4 = I := by
    simp only [I, sq]
  rw [hIeq] at hconv
  have hev : ∀ᶠ n in atTop, I / 2 ≤ ∫ w, gSymb a₀ β₀ (hs n) w 2 * gSymb a₀ β₀ (hs n) w 2 ∂μc 4 :=
    ((tendsto_order.1 hconv).1 _ (by linarith)).mono fun n hn => hn.le
  set cD := Dv / (2 * (2 * π) ^ 4)
  have hcD : 0 < cD := by have := pi_pos; positivity
  refine ⟨cD * min ((2 * π) ^ 4) (I / 2), mul_pos hcD (lt_min (by have := pi_pos; positivity) (by linarith)),
    fun b hb => ?_⟩
  rcases mem_zero_two hb with rfl | rfl
  · refine Eventually.of_forall fun n => ?_
    rw [Jh_eq (by norm_num) hβ' ha (hpos n), scl_mul_self hb]
    have e : ∫ w, gSymb a₀ β₀ (hs n) w 0 * gSymb a₀ β₀ (hs n) w 0 ∂μc 4 = (2 * π) ^ 4 := by
      simp only [gSymb, Matrix.cons_val_zero, mul_one]; exact integral_one_cell 4
    rw [e]
    have hx : 0 < (hs n ^ 4)⁻¹ := by have := hpos n; positivity
    calc cD * min ((2 * π) ^ 4) (I / 2) * (hs n ^ 4)⁻¹ ≤ cD * (2 * π) ^ 4 * (hs n ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hcD.le) hx.le
      _ = _ := by simp only [cD]; ring
  · filter_upwards [hev] with n hn
    rw [Jh_eq (by norm_num) hβ' ha (hpos n), scl_mul_self hb]
    have hx : 0 < (hs n ^ 4)⁻¹ := by have := hpos n; positivity
    have := min_le_right ((2 * π) ^ 4) (I / 2)
    calc cD * min ((2 * π) ^ 4) (I / 2) * (hs n ^ 4)⁻¹
        ≤ cD * (∫ w, gSymb a₀ β₀ (hs n) w 2 * gSymb a₀ β₀ (hs n) w 2 ∂μc 4) * (hs n ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hcD.le) hx.le
      _ = _ := by simp only [cD]; ring

/-- **`J_{h,aa} ≥ c log(1/h)`** eventually, from `∫_{C_h}s_a² ∼ 2π²β₀²log(1/h)`. -/
lemma Jh_aa_ge_of_asymp {Dv a₀ β₀ : ℝ} (hDv : 0 < Dv) (hβ0 : 0 < β₀) {hs : ℕ → ℝ}
    (hh : Tendsto hs atTop (𝓝[>] 0))
    (hIa : Tendsto (fun n => (∫ ω in cellH 4 (hs n), sSymb a₀ β₀ (hs n) ω 1 ^ 2) /
      (2 * π ^ 2 * β₀ ^ 2 * Real.log (1 / hs n))) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, Dv / (2 * (2 * π) ^ 4) * (π ^ 2 * β₀ ^ 2) * Real.log (1 / hs n) ≤ Jh 4 Dv a₀ β₀ (hs n) 1 1 := by
  have hL : Tendsto (fun n => Real.log (1 / hs n)) atTop atTop := by
    simp_rw [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh)
  filter_upwards [hL.eventually_gt_atTop 0, (tendsto_order.1 hIa).1 (1 / 2) (by norm_num)] with n hn hr
  have hden : 0 < 2 * π ^ 2 * β₀ ^ 2 * Real.log (1 / hs n) := by have := pi_pos; positivity
  rw [lt_div_iff₀ hden] at hr
  have hcD : 0 < Dv / (2 * (2 * π) ^ 4) := by have := pi_pos; positivity
  simp only [Jh, Matrix.of_apply, ← sq]
  have := mul_le_mul_of_nonneg_left hr.le hcD.le
  nlinarith

/-- **`GammaSDecouple` for the concrete `J_h`, `d = 4`**, from `∫_{C_h}s_a² ∼ 2π²β₀²log(1/h)` alone. -/
theorem gammaSDecouple_concrete {Dv a₀ β₀ : ℝ} (hDv : 0 < Dv) (hβ : (4 : ℝ) < 2 * β₀) (ha : 0 ≤ a₀)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hh : Tendsto hs atTop (𝓝[>] 0))
    (hIa : Tendsto (fun n => (∫ ω in cellH 4 (hs n), sSymb a₀ β₀ (hs n) ω 1 ^ 2) /
      (2 * π ^ 2 * β₀ ^ 2 * Real.log (1 / hs n))) atTop (𝓝 1)) :
    GammaSDecouple 4 hs fun n => Jh 4 Dv a₀ β₀ (hs n) := by
  have hβ0 : 0 < β₀ := by linarith
  obtain ⟨C, hC⟩ := Jh_cross_le (Dv := Dv) hβ ha
  obtain ⟨c₁, hc₁, hdiag⟩ := Jh_diag_ge hDv hβ ha hpos hh
  set c₂ := Dv / (2 * (2 * π) ^ 4) * (π ^ 2 * β₀ ^ 2)
  have hc₂ : 0 < c₂ := by have := pi_pos; positivity
  have h1 : ∀ᶠ n in atTop, hs n ≤ 1 :=
    ((tendsto_order.1 (tendsto_nhdsWithin_iff.1 hh).1).2 1 one_pos).mono fun n hn => hn.le
  have hrp : ∀ n, hs n ^ (-((4 : ℕ) : ℝ)) = (hs n ^ 4)⁻¹ := fun n => by
    rw [rpow_neg (hpos n).le, rpow_natCast]
  have hsq : ∀ n, √(hs n ^ (-((4 : ℕ) : ℝ))) = (hs n ^ 2)⁻¹ := fun n => by
    rw [hrp, show (hs n ^ 4)⁻¹ = ((hs n ^ 2)⁻¹) ^ 2 by ring, Real.sqrt_sq (by have := hpos n; positivity)]
  refine ⟨⟨min c₁ c₂, C, lt_min hc₁ hc₂, ?_, fun b hb => ⟨?_, ?_⟩⟩⟩
  · filter_upwards [Jh_aa_ge_of_asymp hDv hβ0 hh hIa,
      (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh)).eventually_ge_atTop 0] with n hn hl
    have hl' : 0 ≤ Real.log (1 / hs n) := by simpa [one_div] using hl
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hl') hn
  · filter_upwards [h1] with n hn
    rw [hsq]; exact hC (hs n) (hpos n) hn b hb
  · filter_upwards [hdiag b hb] with n hn
    rw [hrp]
    have : 0 < (hs n ^ 4)⁻¹ := by have := hpos n; positivity
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) this.le) hn

/-- **`thm:gammaS`(b), `d = 4`, concrete `J_h`**: `Δ_hJ_hΔ_h → gamma4 ρ₀` (positive definite, `|ρ₀| < 1`) and
`J_{h,aa} ∼ |D|β₀²log(1/h)/(16π²)`, with the single input `∫_{C_h}s_a² ∼ 2π²β₀²log(1/h)` (Example `ex:matern`). -/
theorem gammaS_b_d4_concrete' {Dv a₀ β₀ : ℝ} (hDv : 0 < Dv) (hβ : (4 : ℝ) < 2 * β₀) (ha : 0 ≤ a₀)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hh : Tendsto hs atTop (𝓝[>] 0))
    (hIa : Tendsto (fun n => (∫ ω in cellH 4 (hs n), sSymb a₀ β₀ (hs n) ω 1 ^ 2) /
      (2 * π ^ 2 * β₀ ^ 2 * Real.log (1 / hs n))) atTop (𝓝 1)) :
    (∀ a b, Tendsto (fun n => normd (Jh 4 Dv a₀ β₀ (hs n)) a b) atTop (𝓝 (gamma4 (rho0 4 β₀) a b))) ∧
    (gamma4 (rho0 4 β₀)).PosDef ∧ |rho0 4 β₀| < 1 ∧
    Tendsto (fun n => Jh 4 Dv a₀ β₀ (hs n) 1 1 / (Dv * β₀ ^ 2 * Real.log (1 / hs n) / (16 * π ^ 2))) atTop
      (𝓝 1) :=
  gammaS_b_d4_concrete hDv hβ ha hpos hh (gammaSDecouple_concrete hDv hβ ha hpos hh hIa) hIa

end MLEJets.Partials19b
