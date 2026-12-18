import MLEJets.GammaSD4
import GaussianLean.Lattice.LogGrowthIntegrals
import GaussianLean.Elementary.PiLpTransfer

/-!
# `thm:gammaS`(b), `d = 4`: the `ex:matern` asymptotic `∫_{C_h}s_a² ∼ 2π²β₀²log(1/h)` (`a₀ > 0`)

Paper: `supp/part3.tex`, Example `ex:matern` and the proof of Theorem `thm:gammaS`(b) for `d = 4`.

With `ω = w/h`, `∫_{C_h}s_a² = ∫_{[-π,π]^4}g_a²` (`g_a = h^{-2}s_a(w/h)`, `integral_sSymb_one_sq`). Writing
`x_q = a₀h² + |w+2πq|²` and `u_q = x_q^{-β₀}`, `g_a = -β₀∑u_qx_q^{-1}/∑u_q`, so (`gSymb_one_add_bounds`)
`0 ≤ g_a + β₀x_0^{-1} ≤ β₀x_0^{β₀-1}∑_{q≠0}u_q ≤ E` uniformly in `h ≤ 1`, `w ∈ [-π,π]^4∖{0}`. Hence
`|g_a² - β₀²x_0^{-2}| ≤ E² + 2Eβ₀|w|^{-2}` (integrable in `d = 4`), and `∫_{[-π,π]^4}x_0^{-2}` differs from the
Euclidean unit-ball integral `∫_{|u|<1}(c+|u|²)^{-2}` (`c = a₀h²`) by at most `(2π)^4`. In polar coordinates
(library `abs_integral_ball_add_sq_sub_log_le`, `|B₁| = π²/2` in `ℝ⁴`) the latter is `π²log(1/c) + O(1)
= 2π²log(1/h) + O(1)`.

* `abs_integral_gSymb_one_sq_sub_log_le`: `|∫_{[-π,π]^4}g_a² - 2π²β₀²log(1/h)| ≤ K` for `0 < h ≤ 1`, `a₀h² ≤ 1`;
* `tendsto_integral_sSymb_one_sq_div_log`: **`∫_{C_h}s_a² / (2π²β₀²log(1/h)) → 1`** (the input `hIa`);
* `gammaS_b_d4_final`: **`thm:gammaS`(b) for `d = 4`, concrete `J_h`, no named input** (`a₀ > 0`).

All class 1.
-/

namespace MLEJets.Partials19b

open Real Filter Topology MeasureTheory Matrix Metric
open GaussianLean GaussianLean.Skeleton

variable {d : ℕ}

/-- **The `a`-symbol near its leading term**: `0 ≤ g_a + β₀x_0^{-1} ≤ E` on `[-π,π]^d∖{0}` for `h² ≤ 1`
(`x_0 = a₀h² + |w|²`, `β₀ ≥ 1`), `E` depending only on `d, a₀, β₀`. -/
lemma gSymb_one_add_bounds {β₀ a₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (hβ1 : 1 ≤ β₀) (ha : 0 ≤ a₀) :
    ∃ E, 0 ≤ E ∧ ∀ h : ℝ, h ^ 2 ≤ 1 → ∀ w : Fin d → ℝ, ‖w‖ ≤ π → w ≠ 0 →
      0 ≤ gSymb a₀ β₀ h w 1 + β₀ * (a₀ * h ^ 2 + rhoE w 0)⁻¹ ∧
      gSymb a₀ β₀ h w 1 + β₀ * (a₀ * h ^ 2 + rhoE w 0)⁻¹ ≤ E := by
  obtain ⟨B, hB, hBt⟩ := gLim_tail_bounds hβ
  have hβ0 : 0 < β₀ := by linarith
  have hp := pi_pos
  set M := (a₀ + d * π ^ 2) ^ (β₀ - 1)
  have hM : 0 ≤ M := rpow_nonneg (by positivity) _
  refine ⟨β₀ * B * M, by positivity, fun h hh1 w hw hw0 => ?_⟩
  obtain ⟨hx, su, sa, -, hS⟩ := gSymb_summable hβ ha h hw hw0
  obtain ⟨s1, -, -⟩ := matern_summable hβ hw hw0
  have hρ := rhoE_pos hw hw0
  have ha2 : 0 ≤ a₀ * h ^ 2 := mul_nonneg ha (sq_nonneg h)
  set x : (Fin d → ℤ) → ℝ := fun q => a₀ * h ^ 2 + rhoE w q with hx_def
  set S := ∑' q, x q ^ (-β₀) with hS_def
  set T := ∑' q, x q ^ (-β₀) * (x q)⁻¹ with hT_def
  have hx0 := hx 0
  have hu0 : 0 < x 0 ^ (-β₀) := rpow_pos_of_pos hx0 _
  have hxq : ∀ q, x 0 ≤ x q := fun q => by simp only [x]; linarith [rhoE_zero_le hw q]
  have hT1 : T ≤ S * (x 0)⁻¹ := by
    rw [hS_def, ← tsum_mul_right]
    exact sa.tsum_le_tsum (fun q => mul_le_mul_of_nonneg_left (inv_anti₀ hx0 (hxq q)) (rpow_nonneg (hx q).le _))
      (su.mul_right _)
  have hT2 : x 0 ^ (-β₀) * (x 0)⁻¹ ≤ T :=
    sa.le_tsum 0 fun q _ => mul_nonneg (rpow_nonneg (hx q).le _) (inv_nonneg.2 (hx q).le)
  have hSu : x 0 ^ (-β₀) ≤ S := su.le_tsum 0 fun q _ => rpow_nonneg (hx q).le _
  have hS1 : S - x 0 ^ (-β₀) ≤ B := by
    have hf : Summable fun q => rhoE w q ^ (-β₀) - x q ^ (-β₀) := s1.sub su
    have hfn : ∀ q, 0 ≤ rhoE w q ^ (-β₀) - x q ^ (-β₀) := fun q =>
      sub_nonneg.2 (rpow_le_rpow_of_nonpos (hρ q) (by simp only [x]; linarith) (by linarith))
    have h1 := hf.le_tsum 0 fun q _ => hfn q
    rw [s1.tsum_sub su] at h1
    have h2 := (hBt w hw hw0).1
    linarith
  have hg : gSymb a₀ β₀ h w 1 = -β₀ * T / S := by
    simp only [gSymb, Matrix.cons_val_one, Matrix.cons_val_zero]; rfl
  have he : gSymb a₀ β₀ h w 1 + β₀ * (x 0)⁻¹ = β₀ * (S * (x 0)⁻¹ - T) / S := by
    rw [hg]; field_simp; ring
  change 0 ≤ gSymb a₀ β₀ h w 1 + β₀ * (x 0)⁻¹ ∧ gSymb a₀ β₀ h w 1 + β₀ * (x 0)⁻¹ ≤ β₀ * B * M
  rw [he]
  refine ⟨div_nonneg (mul_nonneg hβ0.le (by linarith)) hS.le, ?_⟩
  -- `S x_0⁻¹ - T ≤ (S - u_0)x_0⁻¹ ≤ B x_0⁻¹` and `x_0⁻¹/S ≤ x_0⁻¹/u_0 = x_0^{β₀-1} ≤ M`
  have hx0i : 0 < (x 0)⁻¹ := inv_pos.2 hx0
  have h1 : S * (x 0)⁻¹ - T ≤ B * (x 0)⁻¹ := by nlinarith
  have h2 : (x 0)⁻¹ / S ≤ (x 0)⁻¹ / x 0 ^ (-β₀) := div_le_div_of_nonneg_left hx0i.le hu0 hSu
  have h3 : (x 0)⁻¹ / x 0 ^ (-β₀) = x 0 ^ (β₀ - 1) := by
    rw [rpow_sub_one hx0.ne', rpow_neg hx0.le, div_inv_eq_mul, div_eq_mul_inv, mul_comm]
  have hxle : x 0 ≤ a₀ + d * π ^ 2 := by
    have := rhoE_zero_le_const hw
    have : a₀ * h ^ 2 ≤ a₀ := by nlinarith
    simp only [x]; linarith
  have h4 : x 0 ^ (β₀ - 1) ≤ M := rpow_le_rpow hx0.le hxle (by linarith)
  calc β₀ * (S * (x 0)⁻¹ - T) / S ≤ β₀ * (B * (x 0)⁻¹) / S := by gcongr
    _ = β₀ * B * ((x 0)⁻¹ / S) := by ring
    _ ≤ β₀ * B * M := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← h3] at h4; exact h2.trans h4

/-- **Change of variables**: `∫_{C_h}s_a² = ∫_{[-π,π]^4}g_a²`. -/
lemma integral_sSymb_one_sq {a₀ β₀ h : ℝ} (hβ : (4 : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) (hh : 0 < h) :
    ∫ ω in cellH 4 h, sSymb a₀ β₀ h ω 1 ^ 2 = ∫ w, gSymb a₀ β₀ h w 1 ^ 2 ∂μc 4 := by
  rw [integral_cellH hh]
  have hae : (fun w => sSymb a₀ β₀ h (h⁻¹ • w) 1 ^ 2) =ᵐ[μc 4] fun w => h ^ 4 * gSymb a₀ β₀ h w 1 ^ 2 := by
    filter_upwards [ae_cell_ne_zero (by norm_num : 0 < 4)] with w hw'
    obtain ⟨-, hw, hw0⟩ := hw'
    rw [sSymb_inv_smul (by exact_mod_cast hβ) ha hh hw hw0]
    simp only [scl, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  rw [integral_congr_ae hae, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

-- `volume_real_ball_euclid_four`: in the library (`Lattice/LogGrowthIntegrals`, round-26 merge).

/-- `rhoE (ofLp u) 0 = ‖u‖²` (the Euclidean norm). -/
lemma rhoE_ofLp_zero (u : EuclideanSpace ℝ (Fin d)) : rhoE (WithLp.ofLp u) 0 = ‖u‖ ^ 2 := by
  rw [rhoE_zero_eq, EuclideanSpace.real_norm_sq_eq]

/-- **The leading term over the cell**: `|∫_{[-π,π]^4}(c+|w|²)^{-2} - π²log(1/c)| ≤ 17π²/2 + (2π)^4`,
`0 < c ≤ 1`. -/
lemma abs_integral_cell_inv_sq_sub_log_le {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    |∫ w, ((c + rhoE w 0) ^ 2)⁻¹ ∂μc 4 - π ^ 2 * Real.log (1 / c)| ≤ 17 * π ^ 2 / 2 + (2 * π) ^ 4 := by
  have hp := pi_pos
  set P : Set (EuclideanSpace ℝ (Fin 4)) := WithLp.ofLp ⁻¹' cell 4
  set G : EuclideanSpace ℝ (Fin 4) → ℝ := fun u => ((c + ‖u‖ ^ 2) ^ 2)⁻¹
  have hG0 : ∀ u, 0 ≤ G u := fun u => by positivity
  have hcont : Continuous G :=
    ((continuous_const.add (continuous_norm.pow 2)).pow 2).inv₀ fun u =>
      (pow_pos (add_pos_of_pos_of_nonneg hc0 (sq_nonneg _)) 2).ne'
  have hmp := PiLp.volume_preserving_ofLp (ι := Fin 4)
  have hPm : MeasurableSet P := measurableSet_Icc.preimage (WithLp.measurable_ofLp 2 _)
  have hPvol : volume P = volume (cell 4) := hmp.measure_preimage measurableSet_Icc.nullMeasurableSet
  have hPfin : volume P ≠ ⊤ := by rw [hPvol]; exact isCompact_Icc.measure_lt_top.ne
  -- transfer
  have htr : ∫ w, ((c + rhoE w 0) ^ 2)⁻¹ ∂μc 4 = ∫ u in P, G u := by
    rw [← MLEJets.PcLower.setIntegral_ofLp (cell 4) (fun w => ((c + rhoE w 0) ^ 2)⁻¹)]
    refine setIntegral_congr_fun hPm fun u _ => ?_
    simp only [G, rhoE_ofLp_zero]
  have hball : ball (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊆ P := fun u hu => by
    have h1 : ‖(WithLp.ofLp u : Fin 4 → ℝ)‖ < π :=
      (MLEJets.PcLower.norm_ofLp_le u).trans_lt ((mem_ball_zero_iff.1 hu).trans (by linarith [pi_gt_three]))
    exact ball_subset_cell le_rfl (mem_ball_zero_iff.2 h1)
  have hGint : IntegrableOn G P := by
    refine Measure.integrableOn_of_bounded (M := (c ^ 2)⁻¹) hPfin hcont.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (hG0 u)]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hc0.le (by nlinarith [sq_nonneg ‖u‖]) 2)
  have h1int : IntegrableOn (fun _ => (1 : ℝ)) P := integrableOn_const hPfin
  have hsplit : ∫ u in P, G u = (∫ u in ball (0 : EuclideanSpace ℝ (Fin 4)) 1, G u) + ∫ u in P \ ball 0 1, G u := by
    conv_lhs => rw [show P = ball 0 1 ∪ (P \ ball 0 1) from (Set.union_sdiff_cancel hball).symm]
    exact setIntegral_union Set.disjoint_sdiff_right (hPm.diff measurableSet_ball) (hGint.mono_set hball)
      (hGint.mono_set Set.sdiff_subset)
  have hout0 : 0 ≤ ∫ u in P \ ball 0 1, G u := setIntegral_nonneg (hPm.diff measurableSet_ball) fun u _ => hG0 u
  have hout : ∫ u in P \ ball 0 1, G u ≤ (2 * π) ^ 4 := by
    have hle : ∫ u in P \ ball 0 1, G u ≤ ∫ u in P \ ball 0 1, (1 : ℝ) :=
      setIntegral_mono_on (hGint.mono_set Set.sdiff_subset) (h1int.mono_set Set.sdiff_subset)
        (hPm.diff measurableSet_ball) fun u hu => by
          have hu1 : 1 ≤ ‖u‖ := by
            have := hu.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
    have hle2 : ∫ u in P \ ball 0 1, (1 : ℝ) ≤ ∫ u in P, (1 : ℝ) :=
      setIntegral_mono_set h1int (ae_of_all _ fun _ => zero_le_one) (Eventually.of_forall Set.sdiff_subset)
    have he : ∫ u in P, (1 : ℝ) = (2 * π) ^ 4 := by
      rw [MLEJets.PcLower.setIntegral_ofLp (cell 4) (fun _ => (1 : ℝ))]; exact integral_one_cell 4
    linarith
  -- polar coordinates on the unit ball
  have hlib := abs_integral_ball_add_sq_sub_log_le (volume : Measure (EuclideanSpace ℝ (Fin 4))) hc0 hc1
  rw [finrank_euclideanSpace_fin, volume_real_ball_euclid_four] at hlib
  have hGe : ∫ u in ball (0 : EuclideanSpace ℝ (Fin 4)) 1, (c + ‖u‖ ^ 2) ^ (-(((4 : ℕ) : ℝ) / 2)) =
      ∫ u in ball (0 : EuclideanSpace ℝ (Fin 4)) 1, G u := by
    refine setIntegral_congr_fun measurableSet_ball fun u _ => ?_
    simp only [G]
    rw [show -(((4 : ℕ) : ℝ) / 2) = -(2 : ℝ) by norm_num, rpow_neg (by positivity), rpow_two]
  rw [hGe] at hlib
  rw [htr, hsplit]
  have e : (4 : ℕ) * (π ^ 2 / 2) / 2 * Real.log (1 / c) = π ^ 2 * Real.log (1 / c) := by push_cast; ring
  rw [e] at hlib
  rw [abs_le] at hlib ⊢
  constructor <;> nlinarith [hlib.1, hlib.2]

/-- **`|∫_{[-π,π]^4}g_a² - 2π²β₀²log(1/h)| ≤ K`** for `0 < h ≤ 1`, `a₀h² ≤ 1` (`a₀ > 0`). -/
theorem abs_integral_gSymb_one_sq_sub_log_le {a₀ β₀ : ℝ} (hβ : (4 : ℝ) < 2 * β₀) (ha : 0 < a₀) :
    ∃ K, ∀ h : ℝ, 0 < h → h ≤ 1 → a₀ * h ^ 2 ≤ 1 →
      |∫ w, gSymb a₀ β₀ h w 1 ^ 2 ∂μc 4 - 2 * π ^ 2 * β₀ ^ 2 * Real.log (1 / h)| ≤ K := by
  have hp := pi_pos
  have hβ' : ((4 : ℕ) : ℝ) < 2 * β₀ := by exact_mod_cast hβ
  have hβ0 : 0 < β₀ := by linarith
  obtain ⟨E, hE, hEb⟩ := gSymb_one_add_bounds hβ' (by linarith) ha.le
  set Φ : (Fin 4 → ℝ) → ℝ := fun w => 2 * E * β₀ * ‖w‖ ^ (-(2 : ℝ)) + E ^ 2
  have hΦ : Integrable Φ (μc 4) :=
    ((integrable_norm_rpow_cell (by norm_num) (s := 2) (by norm_num)).const_mul _).add (integrable_const _)
  refine ⟨(∫ w, Φ w ∂μc 4) + β₀ ^ 2 * (17 * π ^ 2 / 2 + (2 * π) ^ 4 + π ^ 2 * |Real.log a₀|),
    fun h hh hh1 hc1 => ?_⟩
  set c := a₀ * h ^ 2
  have hc0 : 0 < c := by positivity
  have hh21 : h ^ 2 ≤ 1 := by nlinarith
  set F : (Fin 4 → ℝ) → ℝ := fun w => ((c + rhoE w 0) ^ 2)⁻¹
  have hFb : ∀ w, ‖F w‖ ≤ (c ^ 2)⁻¹ := fun w => by
    have := rhoE_zero_eq w
    have h0 : 0 ≤ rhoE w 0 := by rw [this]; positivity
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hc0.le (by linarith) 2)
  have hFm : Measurable F := (((measurable_const.add (measurable_rhoE 0)).pow_const 2)).inv
  have hFi : Integrable F (μc 4) := (integrable_const ((c ^ 2)⁻¹)).mono' hFm.aestronglyMeasurable
    (ae_of_all _ hFb)
  -- pointwise
  have hpt : ∀ᵐ w ∂μc 4, |gSymb a₀ β₀ h w 1| ≤ E + β₀ * c⁻¹ ∧
      ‖gSymb a₀ β₀ h w 1 ^ 2 - β₀ ^ 2 * F w‖ ≤ Φ w := by
    filter_upwards [ae_cell_ne_zero (by norm_num : 0 < 4)] with w hw'
    obtain ⟨-, hw, hw0⟩ := hw'
    obtain ⟨he0, heE⟩ := hEb h hh21 w hw hw0
    have hr0 := rhoE_pos hw hw0 0
    set y := (c + rhoE w 0)⁻¹
    have hy0 : 0 ≤ y := by positivity
    have hyc : y ≤ c⁻¹ := inv_anti₀ hc0 (by linarith)
    have hyw : y ≤ ‖w‖ ^ (-(2 : ℝ)) := by
      have := inv_rhoE_zero_le (β₀ := 1) zero_le_one hw0
      rw [one_mul, one_mul] at this
      exact (inv_anti₀ hr0 (by linarith)).trans this
    set g := gSymb a₀ β₀ h w 1
    have hF : F w = y ^ 2 := by simp only [F, y, inv_pow]
    have hβy : 0 ≤ β₀ * y := by positivity
    constructor
    · rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left hyc hβ0.le]
    · rw [Real.norm_eq_abs, hF, abs_le]
      set e := g + β₀ * y
      have hg : g = e - β₀ * y := by ring
      have hey : e * (β₀ * y) ≤ E * (β₀ * ‖w‖ ^ (-(2 : ℝ))) :=
        mul_le_mul heE (mul_le_mul_of_nonneg_left hyw hβ0.le) hβy hE
      simp only [Φ]
      rw [hg]
      constructor <;> nlinarith [mul_nonneg he0 hβy, mul_le_mul heE heE he0 hE]
  have hgm := (gSymb_aestronglyMeasurable (by norm_num) hβ' ha.le h 1).pow 2
  have hgi : Integrable (fun w => gSymb a₀ β₀ h w 1 ^ 2) (μc 4) :=
    (integrable_const ((E + β₀ * c⁻¹) ^ 2)).mono' hgm (hpt.mono fun w hw => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hw.1 2)
  have hr1 : |∫ w, gSymb a₀ β₀ h w 1 ^ 2 ∂μc 4 - β₀ ^ 2 * ∫ w, F w ∂μc 4| ≤ ∫ w, Φ w ∂μc 4 := by
    rw [← integral_const_mul, ← integral_sub hgi (hFi.const_mul _), ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hΦ (hpt.mono fun w hw => hw.2)
  have hr2 := abs_integral_cell_inv_sq_sub_log_le hc0 hc1
  have hlog : Real.log (1 / c) = 2 * Real.log (1 / h) - Real.log a₀ := by
    simp only [c, one_div, Real.log_inv, Real.log_mul ha.ne' (by positivity : h ^ 2 ≠ 0), Real.log_pow]
    push_cast; ring
  rw [hlog] at hr2
  have hla := neg_abs_le (Real.log a₀)
  have hla' := le_abs_self (Real.log a₀)
  rw [abs_le] at hr1 hr2 ⊢
  have hb2 : 0 ≤ β₀ ^ 2 := by positivity
  have hb3 : 0 ≤ β₀ ^ 2 * π ^ 2 := by positivity
  have k1 := mul_le_mul_of_nonneg_left hr2.1 hb2
  have k2 := mul_le_mul_of_nonneg_left hr2.2 hb2
  have k3 := mul_le_mul_of_nonneg_left hla hb3
  have k4 := mul_le_mul_of_nonneg_left hla' hb3
  constructor
  · nlinarith
  · nlinarith

/-- **The `ex:matern` asymptotic, `d = 4`** (`a₀ > 0`): `∫_{C_h}s_a² / (2π²β₀²log(1/h)) → 1` as `hₙ → 0⁺`. -/
theorem tendsto_integral_sSymb_one_sq_div_log {a₀ β₀ : ℝ} (hβ : (4 : ℝ) < 2 * β₀) (ha : 0 < a₀)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hh : Tendsto hs atTop (𝓝[>] 0)) :
    Tendsto (fun n => (∫ ω in cellH 4 (hs n), sSymb a₀ β₀ (hs n) ω 1 ^ 2) /
      (2 * π ^ 2 * β₀ ^ 2 * Real.log (1 / hs n))) atTop (𝓝 1) := by
  have hp := pi_pos
  have hβ0 : 0 < β₀ := by linarith
  obtain ⟨K, hK⟩ := abs_integral_gSymb_one_sq_sub_log_le hβ ha
  have hL : Tendsto (fun n => Real.log (1 / hs n)) atTop atTop := by
    simp_rw [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh)
  set κ := 2 * π ^ 2 * β₀ ^ 2
  have hκ : 0 < κ := by positivity
  have hD : Tendsto (fun n => κ * Real.log (1 / hs n)) atTop atTop := hL.const_mul_atTop hκ
  have h0 : Tendsto hs atTop (𝓝 0) := tendsto_nhdsWithin_iff.1 hh |>.1
  have hsq : Tendsto (fun n => a₀ * hs n ^ 2) atTop (𝓝 (a₀ * 0 ^ 2)) := (h0.pow 2).const_mul a₀
  rw [show a₀ * (0 : ℝ) ^ 2 = 0 by ring] at hsq
  have hsmall : Tendsto (fun n => K / (κ * Real.log (1 / hs n))) atTop (𝓝 0) := hD.const_div_atTop K
  have hdiff : Tendsto (fun n => (∫ ω in cellH 4 (hs n), sSymb a₀ β₀ (hs n) ω 1 ^ 2) /
      (κ * Real.log (1 / hs n)) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [hD.eventually_gt_atTop 0, (tendsto_order.1 h0).2 1 one_pos,
      (tendsto_order.1 hsq).2 1 one_pos] with n hn h1 h2
    rw [integral_sSymb_one_sq hβ ha.le (hpos n), Real.norm_eq_abs,
      show (∫ w, gSymb a₀ β₀ (hs n) w 1 ^ 2 ∂μc 4) / (κ * Real.log (1 / hs n)) - 1 =
        ((∫ w, gSymb a₀ β₀ (hs n) w 1 ^ 2 ∂μc 4) - κ * Real.log (1 / hs n)) / (κ * Real.log (1 / hs n)) by
        rw [sub_div, div_self hn.ne'], abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right (by simpa only [κ, mul_assoc] using hK (hs n) (hpos n) h1.le h2.le) hn.le
  simpa using hdiff.add_const 1

/-- **`thm:gammaS`(b), `d = 4`, concrete Whittle information, no named input** (Matérn, `a₀ > 0`, `β₀ > 2`):
`Δ_hJ_hΔ_h → gamma4 ρ₀` (positive definite, `|ρ₀| < 1`) and `J_{h,aa} ∼ |D|β₀²log(1/h)/(16π²)`. -/
theorem gammaS_b_d4_final {Dv a₀ β₀ : ℝ} (hDv : 0 < Dv) (hβ : (4 : ℝ) < 2 * β₀) (ha : 0 < a₀)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (hh : Tendsto hs atTop (𝓝[>] 0)) :
    (∀ a b, Tendsto (fun n => normd (Jh 4 Dv a₀ β₀ (hs n)) a b) atTop (𝓝 (gamma4 (rho0 4 β₀) a b))) ∧
    (gamma4 (rho0 4 β₀)).PosDef ∧ |rho0 4 β₀| < 1 ∧
    Tendsto (fun n => Jh 4 Dv a₀ β₀ (hs n) 1 1 / (Dv * β₀ ^ 2 * Real.log (1 / hs n) / (16 * π ^ 2))) atTop
      (𝓝 1) :=
  gammaS_b_d4_concrete' hDv hβ ha.le hpos hh (tendsto_integral_sSymb_one_sq_div_log hβ ha hpos hh)

end MLEJets.Partials19b
