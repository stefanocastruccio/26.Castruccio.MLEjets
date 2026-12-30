import MLEJets.Bridge.GridMaternBoxPaper
/-!
# `ass:K`(ii) for the Matérn `(τ, β)` jet, uniform in the range (towards `thm:globalmle` with a nuisance)

Paper: `source/part3.tex` `thm:globalmle` (l. 707–709, nuisance held at `η* ∈ H`), `thm:jointbeta` and
`cor:far`(a) (the far region is bounded over all of `Θ × H`), `ex:globalmatern` (ii): the log spectral ratio on the
band is `(τ-τ₀) - 2(β-β₀)log(1/h) + φ_β(w) + O(h²)`, the range entering only through the `O(h²)` remainder.

* **`ncentBandK_box_nuis`**: the band separation of `ass:K`(ii) for `f_{ϑ,a}` against the truth `f_{ϑ₀,a₀}`, with one
  constant `c` for all model ranges `0 < a ≤ Amax` and all `ϑ` in `Θ ⊆ nBox τl τu βl βu` (`d < 2βl`).
  (The `band_of` field of a far link `P3GridFarLinkN ... H` with the range in `H` is of this form.)
* **`nL_ellip_unif`**: the ellipticity of `ass:K`(i), `c(1+|ω|)^{-2β} ≤ f_{ϑ,a} ≤ C(1+|ω|)^{-2β}`, with one pair
  `c, C` for all ranges `a ∈ [am, aM]` and all `ϑ ∈ nBox` (the `InFarClass` bounds of a far link over `Θ × H`).

No `sorry`, no `axiom`.
-/

noncomputable section

open Real MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton
open MLEJets.Partials19b

namespace MLEJets.Bridge.MaternNuisD3

open MLEJets.Bridge

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- **The band separation of `ass:K`(ii), uniform in the range** (`ex:globalmatern` (ii) with a nuisance): the
log spectral ratio of `f_{ϑ,a}` against the truth `f_{ϑ₀,a₀}` on the band, for every model range
`0 < a ≤ Amax` (the range enters only through the `O(h²)` remainder, `|.| ≤ 2β₊·16Amax h²/π²`). -/
theorem ncentBandK_box_nuis (hd : 1 ≤ d) {e₀ : P3Vec 1} (ha₀ : 0 < e₀.ofLp 0) {Amax : ℝ} (hA₀ : e₀.ofLp 0 ≤ Amax)
    {τ₀ β₀ τl τu βl βu : ℝ}
    (hβl : (d : ℝ) < 2 * βl) (hlo : βl < β₀) (hhi : β₀ < βu) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0))
    {Θ : Set (Jet 0)} (hΘU : Θ ⊆ nBox τl τu βl βu) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Θ, ∀ e : P3Vec 1, 0 < e.ofLp 0 → e.ofLp 0 ≤ Amax →
      1 / Real.log (1 / h n) ≤ |x.2.2 - β₀| →
      c * min ((x.2.2 - β₀) ^ 2) 1 ≤ ⨅ a : ℝ, h n ^ d * ∫ ω in (GaussianLean.closedAnnulus (π / (4 * h n))
        (π / (2 * h n)) : Set (EuclideanSpace ℝ (Fin d))), min ((GaussianLean.TaperGrid.logRatioFold (h n)
          (fun ξ => Real.exp (nL (d := d) e x ξ)) (fun ξ => Real.exp (nL (d := d) e₀ (nX0 τ₀ β₀) ξ)) ω - a) ^ 2) 1 := by
  classical
  have hAm0 : 0 < Amax := lt_of_lt_of_le ha₀ hA₀
  set βm := βl
  set βp := βu
  have hβm : (d : ℝ) / 2 < βm := by linarith
  obtain ⟨c, hc, hband⟩ := lem_bandmatern hd hβm (⟨by linarith, by linarith⟩ : β₀ ∈ Icc βm βp)
  set A := bandAnnulus d
  have hAm : MeasurableSet A := isClosed_bandAnnulus.measurableSet
  set V := volume.real A
  have hV : 0 ≤ V := measureReal_nonneg
  -- the error constant: `|x - y| ≤ K h²`
  have hβp0 : 0 ≤ βp := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  set K := 2 * βp * (16 * Amax / π ^ 2)
  have hK : 0 ≤ K := by positivity
  set M := 2 * K * V + 1
  have hM : 0 < M := by positivity
  refine ⟨c / 2, by positivity, ?_⟩
  -- smallness: `M h² ≤ c/2` and `M h² log²(1/h) ≤ c/2`, and `h < 1`
  have hpos : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall fun n => hh n⟩
  have t1 : Tendsto (fun n => h n ^ (2 : ℝ) * Real.log (h n) ^ 2) atTop (𝓝 0) :=
    (GaussianLean.tendsto_rpow_mul_log_sq (by norm_num : (0 : ℝ) < 2)).comp hpos
  have t2 : Tendsto (fun n => h n ^ 2) atTop (𝓝 0) := by simpa using htend.pow 2
  have e1 := t1.eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 / M by positivity))
  have e2 := t2.eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 / M by positivity))
  have e3 := htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [e1, e2, e3] with n hn1 hn2 hn3 x hx e ha haA hsep
  set a := e.ofLp 0 with hadef
  set a₀ := e₀.ofLp 0 with ha₀def
  set hn := h n
  have hh0 : 0 < hn := hh n
  have hL : 0 < Real.log (1 / hn) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hh0, hn3⟩)
  obtain ⟨-, -, hb1, hb2⟩ := hΘU hx
  set β := x.2.2
  have hβ : (d : ℝ) < 2 * β := by linarith
  have hβ0 : (d : ℝ) < 2 * β₀ := by linarith
  have hβI : β ∈ Icc βm βp := ⟨hb1.le, hb2.le⟩
  set s := min ((β - β₀) ^ 2) 1
  -- the scaled band integral
  have hscale : (⨅ a' : ℝ, hn ^ d * ∫ ω in (closedAnnulus (π / (4 * hn)) (π / (2 * hn)) : Set (Freq d)),
      min ((TaperGrid.logRatioFold hn (fun ξ => Real.exp (nL (d := d) e x ξ))
        (fun ξ => Real.exp (nL (d := d) e₀ (nX0 τ₀ β₀) ξ)) ω - a') ^ 2) 1) =
      ⨅ a' : ℝ, ∫ w in A, min ((TaperGrid.logRatioFold hn (fun ξ => Real.exp (nL (d := d) e x ξ))
        (fun ξ => Real.exp (nL (d := d) e₀ (nX0 τ₀ β₀) ξ)) (hn⁻¹ • w) - a') ^ 2) 1 :=
    iInf_congr fun a' => setIntegral_closedAnnulus_scale hh0 _
  rw [hscale]
  -- `x` (the true log ratio) and `y` (the lattice power-sum version), cut off outside `A`
  set κ := (x.1 - τ₀) + (2 * β - 2 * β₀) * Real.log hn
  set X : Freq d → ℝ := A.piecewise (fun w => TaperGrid.logRatioFold hn (fun ξ => Real.exp (nL (d := d) e x ξ))
      (fun ξ => Real.exp (nL (d := d) e₀ (nX0 τ₀ β₀) ξ)) (hn⁻¹ • w)) (fun _ => 0)
  set Y : Freq d → ℝ := A.piecewise (fun w => κ + Real.log (latPowSum β w / latPowSum β₀ w)) (fun _ => 0)
  have hXm : Measurable X := by
    refine Measurable.piecewise hAm ?_ measurable_const
    unfold TaperGrid.logRatioFold
    refine Measurable.log (Measurable.div ?_ ?_) <;>
      exact ((measurable_foldSum (Real.measurable_exp.comp (by unfold nL nsq; fun_prop)) hn).comp (PiLp.continuous_ofLp 2 _).measurable).comp (measurable_const_smul _)
  have hYm : Measurable Y :=
    Measurable.piecewise hAm (measurable_const.add ((measurable_latPowSum β).div (measurable_latPowSum β₀)).log)
      measurable_const
  have hε0 : 0 ≤ a * hn ^ 2 := by positivity
  have hε0' : 0 ≤ a₀ * hn ^ 2 := by positivity
  have hXY : ∀ w, |X w - Y w| ≤ K * hn ^ 2 := by
    intro w
    by_cases hw : w ∈ A
    · simp only [X, Y, Set.piecewise_eq_of_mem _ _ _ hw]
      obtain ⟨hR1, hl1⟩ := abs_log_rPS_sub hε0 hβ hw
      obtain ⟨hR0, hl0⟩ := abs_log_rPS_sub hε0' hβ0 hw
      have hP1 := latPowSum_pos hβ (bandAnnulus_norm hw).1 (bandAnnulus_norm hw).2
      have hP0 := latPowSum_pos hβ0 (bandAnnulus_norm hw).1 (bandAnnulus_norm hw).2
      unfold TaperGrid.logRatioFold
      rw [foldE_nL ha hh0, foldE_nL ha₀ hh0]
      simp only [nX0]
      have hp1 : 0 < hn ^ (2 * β) := Real.rpow_pos_of_pos hh0 _
      have hp0 : 0 < hn ^ (2 * β₀) := Real.rpow_pos_of_pos hh0 _
      rw [Real.log_div (by positivity) (by positivity), Real.log_div hP1.ne' hP0.ne',
        Real.log_mul (by positivity) hR1.ne', Real.log_mul (by positivity) hR0.ne',
        Real.log_mul (Real.exp_pos _).ne' hp1.ne', Real.log_mul (Real.exp_pos _).ne' hp0.ne',
        Real.log_exp, Real.log_exp, Real.log_rpow hh0, Real.log_rpow hh0]
      have e : x.1 + 2 * β * Real.log hn + Real.log (rPS (a * hn ^ 2) β w) -
          (τ₀ + 2 * β₀ * Real.log hn + Real.log (rPS (a₀ * hn ^ 2) β₀ w)) -
          (κ + (Real.log (latPowSum β w) - Real.log (latPowSum β₀ w))) =
          (Real.log (rPS (a * hn ^ 2) β w) - Real.log (latPowSum β w)) -
          (Real.log (rPS (a₀ * hn ^ 2) β₀ w) - Real.log (latPowSum β₀ w)) := by simp only [κ]; ring
      rw [e]
      have hb1' : β ≤ βp := hb2.le
      have hb0' : β₀ ≤ βp := by linarith
      have hβ0' : 0 ≤ β := by linarith
      have hβ00 : 0 ≤ β₀ := by linarith
      have hq1 : 16 * (a * hn ^ 2) / π ^ 2 ≤ 16 * Amax / π ^ 2 * hn ^ 2 := by
        rw [show 16 * Amax / π ^ 2 * hn ^ 2 = 16 * (Amax * hn ^ 2) / π ^ 2 by ring]
        gcongr
      have hq0 : 16 * (a₀ * hn ^ 2) / π ^ 2 ≤ 16 * Amax / π ^ 2 * hn ^ 2 := by
        rw [show 16 * Amax / π ^ 2 * hn ^ 2 = 16 * (Amax * hn ^ 2) / π ^ 2 by ring]
        gcongr
      have hq : 0 ≤ 16 * Amax / π ^ 2 * hn ^ 2 := by positivity
      calc _ ≤ |Real.log (rPS (a * hn ^ 2) β w) - Real.log (latPowSum β w)| +
            |Real.log (rPS (a₀ * hn ^ 2) β₀ w) - Real.log (latPowSum β₀ w)| := abs_sub _ _
        _ ≤ β * (16 * (a * hn ^ 2) / π ^ 2) + β₀ * (16 * (a₀ * hn ^ 2) / π ^ 2) := add_le_add hl1 hl0
        _ ≤ βp * (16 * Amax / π ^ 2 * hn ^ 2) + βp * (16 * Amax / π ^ 2 * hn ^ 2) :=
            add_le_add (mul_le_mul hb1' hq1 (by positivity) (by linarith))
              (mul_le_mul hb0' hq0 (by positivity) (by linarith))
        _ = K * hn ^ 2 := by simp only [K]; ring
    · simp only [X, Y, Set.piecewise_eq_of_notMem _ _ _ hw, sub_zero, abs_zero]; positivity
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.2 isCompact_bandAnnulus.measure_lt_top.ne
  have hbY : c * s ≤ ⨅ a' : ℝ, ∫ w, min ((Y w - a') ^ 2) 1 ∂(volume.restrict A) := by
    have hbdd : BddBelow (Set.range fun a' : ℝ => ∫ w in A,
        min ((Real.log (latPowSum β w / latPowSum β₀ w) - a') ^ 2) 1) :=
      ⟨0, by rintro _ ⟨a', rfl⟩; exact integral_nonneg fun w => le_min (sq_nonneg _) zero_le_one⟩
    refine le_ciInf fun a' => ?_
    have h1 := (hband β hβI).trans (ciInf_le hbdd (a' - κ))
    refine h1.trans (le_of_eq ?_)
    refine setIntegral_congr_fun hAm fun w hw => ?_
    simp only [Y, Set.piecewise_eq_of_mem _ _ _ hw]; ring_nf
  -- smallness
  have hsL : 1 / Real.log (1 / hn) ^ 2 ≤ (β - β₀) ^ 2 := by
    have h0 : 0 ≤ 1 / Real.log (1 / hn) := by positivity
    have := pow_le_pow_left₀ h0 hsep 2
    rw [sq_abs] at this; simpa [div_pow] using this
  have hlog : Real.log hn ^ 2 = Real.log (1 / hn) ^ 2 := by rw [one_div, Real.log_inv, neg_sq]
  have hrp : hn ^ (2 : ℝ) = hn ^ 2 := by norm_cast
  rw [hrp, hlog] at hn1
  have hsmall : 2 * (K * hn ^ 2) * (volume.restrict A).real Set.univ ≤ c / 2 * s := by
    rw [measureReal_restrict_apply_univ]
    have hA1 : M * hn ^ 2 ≤ c / 2 := by rw [lt_div_iff₀ hM] at hn2; linarith
    have hA2 : M * (hn ^ 2 * Real.log (1 / hn) ^ 2) ≤ c / 2 := by rw [lt_div_iff₀ hM] at hn1; linarith
    have hmain : 2 * (K * hn ^ 2) * V ≤ M * hn ^ 2 := by
      have : 0 ≤ hn ^ 2 := by positivity
      simp only [M]; nlinarith
    have hs : M * hn ^ 2 ≤ c / 2 * s := by
      simp only [s]
      rcases le_total ((β - β₀) ^ 2) 1 with h' | h'
      · rw [min_eq_left h']
        have hL2 : 0 < Real.log (1 / hn) ^ 2 := by positivity
        have : M * hn ^ 2 ≤ c / 2 * (1 / Real.log (1 / hn) ^ 2) := by
          rw [mul_one_div, le_div_iff₀ hL2]; linarith
        exact this.trans (mul_le_mul_of_nonneg_left hsL (by positivity))
      · rw [min_eq_right h', mul_one]; exact hA1
    linarith
  have hres := band_transfer hXm hYm hXY hbY hsmall
  refine hres.trans (le_of_eq (iInf_congr fun a' => setIntegral_congr_fun hAm fun w hw => ?_))
  simp only [X, Set.piecewise_eq_of_mem _ _ _ hw]


/-- **`ass:K`(i) ellipticity, uniform in the range** (`thm:jointbeta` proof, l. 787–789: "each `f_{ϑ,η}` satisfies
Assumption K(i)", the far-region class over `Θ × H`): for `a ∈ [am, aM]`, `am > 0`, and `ϑ ∈ nBox τl τu βl βu`
(`βl > 0`), `c(1+|ω|)^{-2β} ≤ e^τ(a+|ω|²)^{-β} ≤ C(1+|ω|)^{-2β}` with `c, C` independent of `a` and `ϑ`. -/
theorem nL_ellip_unif {τl τu βl βu am aM : ℝ} (ham : 0 < am) (hamM : am ≤ aM) (hβl : 0 < βl) :
    ∃ c C : ℝ, 0 < c ∧ ∀ e : P3Vec 1, am ≤ e.ofLp 0 → e.ofLp 0 ≤ aM → ∀ x ∈ nBox τl τu βl βu, ∀ ω,
      c * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2) ≤ Real.exp (nL (d := d) e x ω) ∧
      Real.exp (nL (d := d) e x ω) ≤ C * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2) := by
  set K₀ := 2 * (1 + 1 / am) with hK₀def
  have hK₀ : 1 ≤ K₀ := by have : 0 < 1 / am := by positivity
                          simp only [K₀]; linarith
  have haM : 0 < aM + 1 := by linarith
  refine ⟨Real.exp τl * (aM + 1) ^ (-βu), Real.exp τu * K₀ ^ βu, by positivity, fun e ham' haM' x hx ω => ?_⟩
  set a := e.ofLp 0 with hadef
  have ha : 0 < a := lt_of_lt_of_le ham ham'
  obtain ⟨⟨hτ1, hτ2⟩, -, hβ1, hβ2⟩ := hx
  set β := x.2.2
  have hβ0 : 0 < β := by linarith
  have hs := eNorm_nonneg ω
  have hr : nsq ω = Partials19b.eNorm ω ^ 2 := (eNorm_sq ω).symm
  have hv : 0 < a + nsq ω := by linarith [nsq_nonneg ω]
  have hp : 0 < (1 + Partials19b.eNorm ω) ^ 2 := by positivity
  have hexp : Real.exp (nL (d := d) e x ω) = Real.exp x.1 * (a + nsq ω) ^ (-β) := by
    rw [Real.rpow_def_of_pos hv, ← Real.exp_add]; congr 1; simp only [nL, β, hadef]; ring
  have hpow : (1 + Partials19b.eNorm ω) ^ (-2 * β) = ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
  rw [hexp, hpow]
  have up : a + nsq ω ≤ (a + 1) * (1 + Partials19b.eNorm ω) ^ 2 := by rw [hr]; nlinarith
  have lo : (1 + Partials19b.eNorm ω) ^ 2 ≤ K₀ * (a + nsq ω) := by
    rw [hr]
    refine (one_add_sq_le ha hs).trans (mul_le_mul_of_nonneg_right ?_ (by nlinarith))
    simp only [K₀]; gcongr
  have he1 : Real.exp τl ≤ Real.exp x.1 := Real.exp_le_exp.2 hτ1.le
  have he2 : Real.exp x.1 ≤ Real.exp τu := Real.exp_le_exp.2 hτ2.le
  constructor
  · have h1 : (aM + 1) ^ (-βu) ≤ (a + 1) ^ (-β) :=
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have h2 : (a + 1) ^ (-β) * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) ≤ (a + nsq ω) ^ (-β) := by
      rw [← Real.mul_rpow (by linarith) hp.le]
      exact Real.rpow_le_rpow_of_nonpos hv up (by linarith)
    have hq : 0 ≤ ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by positivity
    calc Real.exp τl * (aM + 1) ^ (-βu) * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β)
        ≤ Real.exp x.1 * ((a + 1) ^ (-β) * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β)) := by
          rw [mul_assoc]
          exact mul_le_mul he1 (mul_le_mul_of_nonneg_right h1 hq) (by positivity) (by positivity)
      _ ≤ Real.exp x.1 * (a + nsq ω) ^ (-β) := mul_le_mul_of_nonneg_left h2 (by positivity)
  · have h1 : K₀ ^ β ≤ K₀ ^ βu := Real.rpow_le_rpow_of_exponent_le hK₀ (by linarith)
    have h2 : (a + nsq ω) ^ (-β) ≤ K₀ ^ β * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by
      have hK0 : 0 < K₀ := by linarith
      have : (a + nsq ω) ^ (-β) ≤ ((1 + Partials19b.eNorm ω) ^ 2 / K₀) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_le_iff₀ hK0]; linarith) (by linarith)
      refine this.trans (le_of_eq ?_)
      rw [Real.div_rpow hp.le hK0.le, Real.rpow_neg hK0.le, div_eq_mul_inv, inv_inv, mul_comm]
    have hq : 0 ≤ ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by positivity
    calc Real.exp x.1 * (a + nsq ω) ^ (-β) ≤ Real.exp x.1 * (K₀ ^ β * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ Real.exp τu * K₀ ^ βu * ((1 + Partials19b.eNorm ω) ^ 2) ^ (-β) := by
          rw [mul_assoc]
          exact mul_le_mul he2 (mul_le_mul_of_nonneg_right h1 hq) (by positivity) (by positivity)

end MLEJets.Bridge.MaternNuisD3
