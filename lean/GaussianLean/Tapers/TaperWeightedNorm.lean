import GaussianLean.Tapers.WeightedL2
import GaussianLean.Tapers.Spectral

/-!
# `gd-lem:taperc`(4) in `L²(f)` norm form

For a density `f` with the ratio bound (`DensityRatio`), integrable, and a real taper `χ ≢ 0`, the tapered
exponential `q_k = 𝓕χ(· - k)` in `L²(f) = Lp ℂ 2 (wμ volume f)` satisfies

* `taper_qnorm_eq`: `‖q_k‖²_{L²(f)} = qnorm f (𝓕χ) k = ∫ f |𝓕χ(·-k)|²`;
* `taper_qnorm_pos`: `‖q_k‖_{L²(f)} > 0`;
* `taper_weighted_power_le` (**`gd-lem:taperc`(4)**, `∫ W f|ũ_k|² ≤ C W(k)` for `W = w_γ²`): there is `C₂ ≥ 0` with
  `∫⁻ w_γ² f |q_k|² ≤ (C₂ ‖q_k‖ w_γ(k))²` for all `k`, `w_γ = (1+|·|)^{-γ}`, `γ ≥ 0`;
* `taper_weighted_lintegral_le` (general weight `W(ω) ≤ (1+|ω-k|)^A W(k)`), `taper_weighted_log_le` (the
  logarithmic weight `W_k = (1+|log((1+|ω|)/(1+|k|))|)²`, `W_k(k) = 1`);
* `memLp_taper_weighted`: `w q_k ∈ L²(f)` for bounded measurable `w`; `memLp_wμ_of_lintegral_lt_top`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

open MeasureTheory GaussianLean.WeightedL2
open scoped ENNReal

namespace GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `ψ ∈ L²(f)` when `∫⁻ f |ψ|² < ∞` (for `f ≥ 0` measurable). -/
theorem memLp_wμ_of_lintegral_lt_top {f : E → ℝ} (hf : Measurable f) {ψ : E → ℂ}
    (hψ : AEStronglyMeasurable ψ (wμ volume f))
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) * ‖ψ ω‖ₑ ^ 2 < ∞) : MemLp ψ 2 (wμ volume f) := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hψ]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  refine lt_of_le_of_lt ((lintegral_withDensity_le_lintegral_mul volume hf.ennreal_ofReal _)) ?_
  simpa only [Pi.mul_apply] using h

lemma lintegral_ofReal_mul_enorm_sq {f : E → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (φ : E → ℂ)
    (hint : Integrable (fun ω => f ω * ‖φ ω‖ ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (f ω) * ‖φ ω‖ₑ ^ 2 = ENNReal.ofReal (∫ ω, f ω * ‖φ ω‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω => by
    have := hf0 ω; positivity)]
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_mul (hf0 ω), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `‖q_k‖²_{L²(f)} = ∫ f |𝓕χ(·-k)|²`. -/
theorem taper_qnorm_eq {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (k : E) :
    (eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal ^ 2 = qnorm f (angFT (cplx χ)) k := by
  have hq := memLp_q hfi hχ k
  have h1 := ofReal_norm_sq hf.meas (hq.toLp _) hq.coeFn_toLp
  rw [Lp.norm_toLp, lintegral_ofReal_mul_enorm_sq (fun ω => (hf.pos ω).le) _
    (hf.integrable_qnorm hχ.cplx.rapidDecay hχ.cplx.continuous_angFT k)] at h1
  have h0 : 0 ≤ qnorm f (angFT (cplx χ)) k :=
    integral_nonneg fun ω => by have := hf.pos ω; positivity
  exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) h0).1 h1

lemma cplx_ne {χ : E → ℝ} (hne : ∃ x, χ x ≠ 0) : ∃ x, cplx χ x ≠ 0 := by
  obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩

/-- `‖q_k‖_{L²(f)} > 0` (from `‖q_k‖² ≥ c f(k)`, `qnorm_ge`). -/
theorem taper_qnorm_pos {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (k : E) :
    0 < (eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal := by
  obtain ⟨c, hc, hlow⟩ := qnorm_ge hf hχ.cplx (cplx_ne hne)
  have h := taper_qnorm_eq hf hfi hχ k
  have hpos : 0 < qnorm f (angFT (cplx χ)) k := lt_of_lt_of_le (mul_pos hc (hf.pos k)) (hlow k)
  rw [← h] at hpos
  rcases (ENNReal.toReal_nonneg (a := eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f))).lt_or_eq
    with h' | h'
  · exact h'
  · rw [← h'] at hpos; simp at hpos

/-- `w q_k ∈ L²(f)` for a bounded measurable weight `w`. -/
theorem memLp_taper_weighted {f : E → ℝ} (hfi : Integrable f) {χ : E → ℝ} (hχ : IsTaper χ) (k : E)
    {w : E → ℝ} (hw : Measurable w) {Bw : ℝ} (hBw : ∀ ω, |w ω| ≤ Bw) :
    MemLp (fun ω => w ω • angFT (cplx χ) (ω - k)) 2 (wμ volume f) := by
  obtain ⟨C, -, hC⟩ := hχ.cplx.decay 0
  refine memLp_of_bound hfi (hw.aestronglyMeasurable.smul
    (hχ.cplx.continuous_angFT.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (C := Bw * C) fun ω => ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h2 : ‖angFT (cplx χ) (ω - k)‖ ≤ C := by simpa using hC (ω - k)
  exact mul_le_mul (hBw ω) h2 (norm_nonneg _) ((abs_nonneg _).trans (hBw ω))

/-- **`gd-lem:taperc`(4) in `L²(f)`, general weight**: there is `C ≥ 0` such that for every `k` and every
measurable `W ≥ 0` with `W(ω) ≤ (1+|ω-k|)^A W(k)`: `∫⁻ W f |q_k|² ≤ C ‖q_k‖²_{L²(f)} W(k)`, i.e. `∫ W f|ũ_k|² ≤ C W(k)`
(from `weighted_qnorm_le`). -/
theorem taper_weighted_lintegral_le {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (A : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (k : E) (W : E → ℝ), Measurable W → (∀ ω, 0 ≤ W ω) →
      (∀ ω, W ω ≤ (1 + ‖ω - k‖) ^ A * W k) →
      ∫⁻ ω, ENNReal.ofReal (W ω * f ω) * ‖angFT (cplx χ) (ω - k)‖ₑ ^ 2 ≤
        ENNReal.ofReal (C * (eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal ^ 2 * W k) := by
  obtain ⟨C, hC0, hC⟩ := weighted_qnorm_le hf hχ.cplx (cplx_ne hne) A
  refine ⟨C, hC0, fun k W hWm hW0 hW => ?_⟩
  set F := angFT (cplx χ)
  have hWf0 : ∀ ω : E, 0 ≤ W ω * f ω := fun ω => by have := hf.pos ω; have := hW0 ω; positivity
  have hdom := ((hχ.cplx.rapidDecay.integrable_weight_sq hχ.cplx.continuous_angFT (A + Mf)).comp_sub_right k).const_mul
    (W k * Cf * f k)
  have hCf : 0 ≤ Cf := by linarith [hf.one_le_Cf]
  have hint : Integrable (fun ω => W ω * f ω * ‖F (ω - k)‖ ^ 2) := by
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (hWm.mul hf.meas).aestronglyMeasurable.mul
        ((hχ.cplx.continuous_angFT.comp (continuous_id.sub continuous_const)).norm.pow 2).aestronglyMeasurable
    · have hp := one_add_norm_pos (ω - k)
      have h1 := hW ω
      have h2 := hf.ratio ω k
      have := hf.pos ω; have := hW0 k; have := hf.pos k
      rw [Real.norm_of_nonneg (by have := hWf0 ω; positivity)]
      calc W ω * f ω * ‖F (ω - k)‖ ^ 2
          ≤ ((1 + ‖ω - k‖) ^ A * W k) * (Cf * (1 + ‖ω - k‖) ^ Mf * f k) * ‖F (ω - k)‖ ^ 2 := by
            gcongr
        _ = W k * Cf * f k * (((1 + ‖ω - k‖) ^ A * (1 + ‖ω - k‖) ^ Mf) * ‖F (ω - k)‖ ^ 2) := by ring
        _ = _ := by rw [← Real.rpow_add hp]
  rw [lintegral_ofReal_mul_enorm_sq hWf0 _ hint]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [taper_qnorm_eq hf hfi hχ k]
  calc ∫ ω, W ω * f ω * ‖F (ω - k)‖ ^ 2 = ∫ ω, W ω * (f ω * ‖F (ω - k)‖ ^ 2) := by
        congr 1; ext ω; ring
    _ ≤ C * W k * qnorm f F k := hC k W hW0 hW
    _ = _ := by ring

/-- **`gd-lem:taperc`(4) in `L²(f)`, power weight**: `∫ w_γ² f |q_k|² ≤ (C₂ ‖q_k‖_{L²(f)} w_γ(k))²` for all `k`,
i.e. `‖w_γ ũ_k‖ ≤ C₂ w_γ(k)`. -/
theorem taper_weighted_power_le {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C2, 0 ≤ C2 ∧ ∀ k : E,
      ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) * ‖angFT (cplx χ) (ω - k)‖ₑ ^ 2 ≤
        ENNReal.ofReal ((C2 * (eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal *
          (1 + ‖k‖) ^ (-γ)) ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := taper_weighted_lintegral_le hf hfi hχ hne (2 * γ)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun k => ?_⟩
  have hW2 : ((1 + ‖k‖) ^ (-γ)) ^ 2 = (1 + ‖k‖) ^ (-(2 * γ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  refine (hC k (fun ω => (1 + ‖ω‖) ^ (-(2 * γ))) ((measurable_const.add measurable_norm).pow_const _)
    (fun ω => by positivity) (fun ω => wgamma_sq_le γ hγ ω k)).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hC0, hW2]

lemma abs_log_div_le_norm_sub (ω k : E) :
    |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤ ‖ω - k‖ := by
  have ha := one_add_norm_pos ω
  have hb := one_add_norm_pos k
  have hd : |‖ω‖ - ‖k‖| ≤ ‖ω - k‖ := abs_norm_sub_norm_le ω k
  rw [abs_le] at hd ⊢
  constructor
  · rw [Real.log_div ha.ne' hb.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    have : (1 + ‖k‖) / (1 + ‖ω‖) - 1 ≤ ‖ω - k‖ := by
      rw [div_sub_one ha.ne', div_le_iff₀ ha]; nlinarith [norm_nonneg ω, norm_nonneg (ω - k)]
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have : (1 + ‖ω‖) / (1 + ‖k‖) - 1 ≤ ‖ω - k‖ := by
      rw [div_sub_one hb.ne', div_le_iff₀ hb]; nlinarith [norm_nonneg k, norm_nonneg (ω - k)]
    linarith

/-- **`gd-lem:taperc`(4) in `L²(f)`, logarithmic weight** `W_k = (1+|log((1+|ω|)/(1+|k|))|)²` (`W_k(k) = 1`):
`∫ W_k f |q_k|² ≤ (C₂ ‖q_k‖_{L²(f)})²`, i.e. `∫ W_k f|ũ_k|² ≤ C` (the bound used in `lem:quclose`(c)). -/
theorem taper_weighted_log_le {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) :
    ∃ C2, 0 ≤ C2 ∧ ∀ k : E,
      ∫⁻ ω, ENNReal.ofReal ((1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) ^ 2 * f ω) *
          ‖angFT (cplx χ) (ω - k)‖ₑ ^ 2 ≤
        ENNReal.ofReal ((C2 * (eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal) ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := taper_weighted_lintegral_le hf hfi hχ hne 2
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun k => ?_⟩
  have hWm : Measurable fun ω : E => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) ^ 2 := by fun_prop
  refine (hC k _ hWm (fun ω => by positivity) (fun ω => ?_)).trans_eq ?_
  · have hk : (1 + |Real.log ((1 + ‖k‖) / (1 + ‖k‖))|) ^ 2 = 1 := by
      rw [div_self (one_add_norm_pos k).ne']; simp
    rw [hk, mul_one, Real.rpow_two]
    have := abs_log_div_le_norm_sub ω k
    gcongr
  · simp only [div_self (one_add_norm_pos k).ne', Real.log_one, abs_zero, add_zero, one_pow, mul_one]
    rw [mul_pow, Real.sq_sqrt hC0]

end GaussianLean.Taper
