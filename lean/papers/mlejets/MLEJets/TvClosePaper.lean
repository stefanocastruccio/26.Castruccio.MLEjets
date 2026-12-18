import MLEJets.Partials
import GaussianLean.Traces.ModelClosenessFk

/-!
# `lem:tv-close` (a), (b) with the paper's hypotheses in the `f(k)` form

In `L²(f) = L²(wμ volume f)`, `q_k = 𝓕χ(· - k)`, `p_k ∈ L²(f)`, `u_k = p_k/‖p_k‖`, `ũ_k = q_k/‖q_k‖`, `δ_k = u_k - ũ_k`,
`d_k(g) = ‖(g-g(k))δ_k‖ + ‖(g-g(k))ũ_k‖‖δ_k‖`, `w_γ(ω) = (1+|ω|)^{-γ}`. The closeness hypotheses are the paper's:
`‖p_k - q_k‖ ≤ ε‖q_k‖` and the integrals `∫W f|p_k-q_k|²` bounded by multiples of `f(k)` (`gd-lem:close`(a)); the
constant `c` of `‖q_k‖² ≥ cf(k)` (`gd-lem:taperc`) is absorbed into `C`.

* `tv_close_weighted_paper`: the weighted claim, `∫Wf|δ_k|² ≤ C(ε'² + ε²)W_*(k)` (any weight `W = W_t²`);
* `tv_close_a_paper`: **(a)**: `|g| ≤ Bw_γ` gives `d_k(g) ≤ CBεw_γ(k)`;
* `tv_close_a_power_paper`: **(a), power envelope**: `|g'| ≤ ∑_a B_a w_{γ_a}` gives `d_k(g') ≤ Cε∑_aB_aw_{γ_a}(k)`
  (`= Cεm(k)` for the power envelope `m = C'∑_aB_aw_{γ_a}`);
* `tv_close_b_paper`: **(b)**: `|g(ω)-g(k)| ≤ B(1+|log((1+|ω|)/(1+|k|))|)`, `|k| ≤ Ω` and
  `∫log²(2+|ω|)f|p_k-q_k|² ≤ C₃log²(2+Ω)ε²f(k)` give `d_k(g) ≤ CBε log(2+Ω)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.TvClose

open MeasureTheory GaussianLean.WeightedL2 GaussianLean.Taper GaussianLean.ModelClose MLEJets.QuClose

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `‖q_k‖²_{L²(f)} ≥ c f(k)` with `c > 0` independent of `k`. -/
lemma qnorm_sq_ge {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) :
    ∃ c > 0, ∀ k : E, c * f k ≤ (eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := qnorm_ge hf hχ.cplx (cplx_ne hne)
  exact ⟨c, hc, fun k => by rw [taper_qnorm_eq hf hfi hχ k]; exact hlow k⟩

/-- `‖p - q‖ ≤ εQ` from the integral form. -/
lemma close_norm_of_lintegral {f : E → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) {p q : E → ℂ}
    (hp : MemLp p 2 (wμ volume f)) (hq : MemLp q 2 (wμ volume f)) {A : ℝ} (hA : 0 ≤ A)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal (A ^ 2)) :
    (eLpNorm (p - q) 2 (wμ volume f)).toReal ≤ A := by
  have := eLpNorm_withDensity_weighted_le (μ := volume) hf hf0 (fun _ => (1 : ℝ)) (fun ω => p ω - q ω) hA
    (((hp.sub hq).const_smul (1 : ℝ)).aestronglyMeasurable) (by simpa only [one_pow, one_mul] using h)
  simp only [one_smul] at this
  exact this

/-- **`lem:tv-close`, weighted claim** (`f(k)` form): for `W = W_t²`, if `‖p_k-q_k‖ ≤ ε‖q_k‖` (`ε ≤ 1/4`),
`∫W f|p_k-q_k|² ≤ ε'²W_*f(k)` and `∫W f|ũ_k|² ≤ C_W W_*`, then `∫W f|δ_k|² ≤ C(ε'² + ε²)W_*`, `C` depending only on
`f`, `χ` (through `‖q_k‖² ≥ cf(k)`) and `C_W`. -/
theorem tv_close_weighted_paper {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) :
    ∃ c > 0, ∀ (CW : ℝ), 0 ≤ CW → ∀ (k : E) (Wt : E → ℝ) {ε ε' Ws : ℝ}, 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ ε' → 0 ≤ Ws →
      ∀ p : E → ℂ, MemLp p 2 (wμ volume f) → MemLp (fun ω => Wt ω • p ω) 2 (wμ volume f) →
      MemLp (fun ω => Wt ω • angFT (cplx χ) (ω - k)) 2 (wμ volume f) →
      let q : E → ℂ := fun ω => angFT (cplx χ) (ω - k)
      let ν := wμ volume f
      let P := (eLpNorm p 2 ν).toReal
      let Q := (eLpNorm q 2 ν).toReal
      ∫⁻ ω, ENNReal.ofReal (f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((ε * Q) ^ 2) →
      ∫⁻ ω, ENNReal.ofReal (Wt ω ^ 2 * f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal (ε' ^ 2 * Ws * f k) →
      ∫⁻ ω, ENNReal.ofReal (Wt ω ^ 2 * f ω) * ‖Q⁻¹ • q ω‖ₑ ^ 2 ≤ ENNReal.ofReal (CW * Ws) →
      (eLpNorm (fun ω => Wt ω • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal ^ 2 ≤
        32 / 9 * (1 / c + CW) * (ε' ^ 2 + ε ^ 2) * Ws := by
  obtain ⟨c, hc, hlow⟩ := qnorm_sq_ge hf hfi hχ hne
  refine ⟨c, hc, fun CW hCW k Wt ε ε' Ws hε0 hε hε' hWs p hp hWp hWq => ?_⟩
  intro q ν P Q ha1 haW h4
  have hq := memLp_q hfi hχ k
  have hQ := taper_qnorm_pos hf hfi hχ hne k
  have ha1' := close_norm_of_lintegral hf.meas (fun ω => (hf.pos ω).le) hp hq (by positivity) ha1
  have h := weighted_delta_le_fk (μ := volume) hf.meas (fun ω => (hf.pos ω).le) Wt p q hε0 hε hε' hc hCW hWs
    (hf.pos k).le hp hq hWp hWq hQ (hlow k) ha1' haW h4
  exact weighted_delta_sq_le_fk ENNReal.toReal_nonneg hε0 hε' hc hCW hWs h

/-- **`lem:tv-close`(a)** (paper form): if `|g| ≤ Bw_γ`, `‖p_k - q_k‖ ≤ ε‖q_k‖` (`ε ≤ 1/4`) and `gd-lem:close`(a)
holds for `W = w_γ²` (`∫w_γ²f|p_k-q_k|² ≤ ε²w_γ(k)²f(k)`), then `d_k(g) ≤ CBεw_γ(k)`, `C` depending only on
`f`, `χ`, `γ`. -/
theorem tv_close_a_paper {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C, 0 ≤ C ∧ ∀ (k : E) {B ε : ℝ}, 0 ≤ B → 0 ≤ ε → ε ≤ 1 / 4 →
      ∀ {g : E → ℝ}, Measurable g → (∀ ω, |g ω| ≤ B * (1 + ‖ω‖) ^ (-γ)) →
      ∀ p : E → ℂ, MemLp p 2 (wμ volume f) →
      let q : E → ℂ := fun ω => angFT (cplx χ) (ω - k)
      let ν := wμ volume f
      let P := (eLpNorm p 2 ν).toReal
      let Q := (eLpNorm q 2 ν).toReal
      ∫⁻ ω, ENNReal.ofReal (f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((ε * Q) ^ 2) →
      ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤
        ENNReal.ofReal (ε ^ 2 * (1 + ‖k‖) ^ (-(2 * γ)) * f k) →
      (eLpNorm (fun ω => (g ω - g k) • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal +
          (eLpNorm (fun ω => (g ω - g k) • (Q⁻¹ • q ω)) 2 ν).toReal *
            (eLpNorm (fun ω => P⁻¹ • p ω - Q⁻¹ • q ω) 2 ν).toReal ≤
        C * B * ε * (1 + ‖k‖) ^ (-γ) := by
  obtain ⟨c, hc, hlow⟩ := qnorm_sq_ge hf hfi hχ hne
  obtain ⟨C2, hC2, h4⟩ := taper_weighted_power_le hf hfi hχ hne hγ
  set κ := 1 / Real.sqrt c
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  refine ⟨4 / 3 * (κ + C2) + 6 + 3 * C2, by positivity, fun k B ε hB hε0 hε g hg hgB p hp => ?_⟩
  intro q ν P Q ha1 haW
  have hq := memLp_q hfi hχ k
  have hQ : 0 < Q := taper_qnorm_pos hf hfi hχ hne k
  set w : E → ℝ := fun ω => (1 + ‖ω‖) ^ (-γ)
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω => by positivity
  have hw1 : ∀ ω, w ω ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hW2 : ∀ ω : E, w ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ)) := fun ω => by
    simp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have hwm : Measurable w := by fun_prop
  have hWp : MemLp (fun ω => w ω • p ω) 2 ν :=
    hp.of_le ((hwm.aestronglyMeasurable).smul hp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        rw [norm_smul, Real.norm_of_nonneg (hw0 ω)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw1 ω))
  have hWq : MemLp (fun ω => w ω • q ω) 2 ν :=
    memLp_taper_weighted hfi hχ k hwm (Bw := 1) fun ω => by rw [abs_of_nonneg (hw0 ω)]; exact hw1 ω
  have ha1' := close_norm_of_lintegral hf.meas (fun ω => (hf.pos ω).le) hp hq (by positivity) ha1
  have hpq : MemLp (fun ω => w ω • (p ω - q ω)) 2 ν := by
    have e : (fun ω => w ω • (p ω - q ω)) = (fun ω => w ω • p ω) - (fun ω => w ω • q ω) := by
      ext ω; simp [smul_sub]
    rw [e]; exact hWp.sub hWq
  have hfk := (hf.pos k).le
  -- `‖w(p-q)‖ ≤ εw(k)√f(k) ≤ κεQw(k)`
  have haW' : (eLpNorm (fun ω => w ω • (p ω - q ω)) 2 ν).toReal ≤ κ * ε * Q * w k := by
    have h1 := eLpNorm_withDensity_weighted_le (μ := volume) hf.meas (fun ω => (hf.pos ω).le) w
      (fun ω => p ω - q ω) (A := ε * w k * Real.sqrt (f k)) (by have := hw0 k; positivity)
      hpq.aestronglyMeasurable (by
        refine le_trans (le_of_eq (lintegral_congr fun ω => by rw [hW2])) (haW.trans (le_of_eq ?_))
        rw [mul_pow, mul_pow, Real.sq_sqrt hfk, hW2])
    refine h1.trans ?_
    have hfkQ : Real.sqrt (f k) ≤ Q / Real.sqrt c := by
      have hlowk : c * f k ≤ Q ^ 2 := hlow k
      rw [le_div_iff₀ hsc, ← Real.sqrt_mul hfk]
      calc Real.sqrt (f k * c) ≤ Real.sqrt (Q ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = Q := Real.sqrt_sq hQ.le
    have : ε * w k * Real.sqrt (f k) ≤ ε * w k * (Q / Real.sqrt c) :=
      mul_le_mul_of_nonneg_left hfkQ (by have := hw0 k; positivity)
    refine this.trans (le_of_eq ?_)
    simp only [κ]; ring
  have h4' : (eLpNorm (fun ω => w ω • q ω) 2 ν).toReal ≤ C2 * Q * w k := by
    refine eLpNorm_withDensity_weighted_le (μ := volume) hf.meas (fun ω => (hf.pos ω).le) w q
      (by have := hw0 k; positivity) hWq.aestronglyMeasurable ?_
    refine le_trans (le_of_eq (lintegral_congr fun ω => by rw [hW2])) ((h4 k).trans (le_of_eq ?_))
    rfl
  have := dk_le_of_close_kappa (ν := ν) (fun ω => g ω - g k) w p q hB (hw0 k) hε0 hε (by positivity) hC2
    (hg.sub measurable_const).aestronglyMeasurable hp hq hQ hWp hWq
    (Filter.Eventually.of_forall fun ω => by
      rw [abs_of_nonneg (hw0 ω)]
      have h1 := hgB ω; have h2 := hgB k
      calc |g ω - g k| ≤ |g ω| + |g k| := abs_sub _ _
        _ ≤ B * (w ω + w k) := by simp only [w]; linarith)
    ha1' haW' h4'
  refine this.trans (le_of_eq ?_)
  ring

/-- **`lem:tv-close`(a) for a power envelope system**: if `|g'| ≤ ∑_a B_a w_{γ_a}` (`γ_a ≥ 0`),
`‖p_k - q_k‖ ≤ ε‖q_k‖` and `gd-lem:close`(a) holds for each `W = w_{γ_a}²`, then
`d_k(g') ≤ Cε∑_aB_aw_{γ_a}(k)` (`= Cεm(k)` up to the constant of the envelope). -/
theorem tv_close_a_power_paper {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {ι : Type*} (s : Finset ι) (γ : ι → ℝ)
    (hγ : ∀ a ∈ s, 0 ≤ γ a) :
    ∃ C, 0 ≤ C ∧ ∀ (k : E) (Bw : ι → ℝ) {ε : ℝ}, (∀ a ∈ s, 0 ≤ Bw a) → 0 ≤ ε → ε ≤ 1 / 4 →
      ∀ {g : E → ℝ}, Measurable g → (∀ ω, |g ω| ≤ ∑ a ∈ s, Bw a * (1 + ‖ω‖) ^ (-γ a)) →
      ∀ p : E → ℂ, MemLp p 2 (wμ volume f) →
      let q : E → ℂ := fun ω => angFT (cplx χ) (ω - k)
      let ν := wμ volume f
      let P := (eLpNorm p 2 ν).toReal
      let Q := (eLpNorm q 2 ν).toReal
      ∫⁻ ω, ENNReal.ofReal (f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((ε * Q) ^ 2) →
      (∀ a ∈ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ a)) * f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤
        ENNReal.ofReal (ε ^ 2 * (1 + ‖k‖) ^ (-(2 * γ a)) * f k)) →
      (eLpNorm (fun ω => (g ω - g k) • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal +
          (eLpNorm (fun ω => (g ω - g k) • (Q⁻¹ • q ω)) 2 ν).toReal *
            (eLpNorm (fun ω => P⁻¹ • p ω - Q⁻¹ • q ω) 2 ν).toReal ≤
        C * ε * ∑ a ∈ s, Bw a * (1 + ‖k‖) ^ (-γ a) := by
  obtain ⟨c, hc, hlow⟩ := qnorm_sq_ge hf hfi hχ hne
  have hex : ∀ a, ∃ C2 : ℝ, 0 ≤ C2 ∧ (0 ≤ γ a → ∀ k : E,
      ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ a)) * f ω) * ‖angFT (cplx χ) (ω - k)‖ₑ ^ 2 ≤
        ENNReal.ofReal ((C2 * (eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal *
          (1 + ‖k‖) ^ (-γ a)) ^ 2)) := by
    intro a
    by_cases h : 0 ≤ γ a
    · obtain ⟨C2, hC2, h4⟩ := taper_weighted_power_le hf hfi hχ hne h
      exact ⟨C2, hC2, fun _ => h4⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose C2f hC2f h4f using hex
  set C2 := ∑ a ∈ s, C2f a
  have hC2 : 0 ≤ C2 := Finset.sum_nonneg fun a _ => hC2f a
  have hC2a : ∀ a ∈ s, C2f a ≤ C2 := fun a ha =>
    Finset.single_le_sum (f := C2f) (fun a _ => hC2f a) ha
  set κ := 1 / Real.sqrt c
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  refine ⟨4 / 3 * (κ + C2) + 6 + 3 * C2, by positivity, fun k Bw ε hB hε0 hε g hg hgB p hp => ?_⟩
  intro q ν P Q ha1 haW
  have hq := memLp_q hfi hχ k
  have hQ : 0 < Q := taper_qnorm_pos hf hfi hχ hne k
  have hfk := (hf.pos k).le
  set w : ι → E → ℝ := fun a ω => (1 + ‖ω‖) ^ (-γ a)
  have hw0 : ∀ a ω, 0 ≤ w a ω := fun a ω => by positivity
  have hw1 : ∀ a ∈ s, ∀ ω, w a ω ≤ 1 := fun a ha ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [hγ a ha])
  have hW2 : ∀ a (ω : E), w a ω ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ a)) := fun a ω => by
    simp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have hwm : ∀ a, Measurable (w a) := fun a => by fun_prop
  have hWp : ∀ a ∈ s, MemLp (fun ω => w a ω • p ω) 2 ν := fun a ha =>
    hp.of_le (((hwm a).aestronglyMeasurable).smul hp.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        rw [norm_smul, Real.norm_of_nonneg (hw0 a ω)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw1 a ha ω))
  have hWq : ∀ a ∈ s, MemLp (fun ω => w a ω • q ω) 2 ν := fun a ha =>
    memLp_taper_weighted hfi hχ k (hwm a) (Bw := 1) fun ω => by rw [abs_of_nonneg (hw0 a ω)]; exact hw1 a ha ω
  have ha1' := close_norm_of_lintegral hf.meas (fun ω => (hf.pos ω).le) hp hq (by positivity) ha1
  have hPQ : |P - Q| ≤ ε * Q := (abs_eLpNorm_sub_le hp hq).trans ha1'
  set δ : E → ℂ := fun ω => P⁻¹ • p ω - Q⁻¹ • q ω with hδdef
  set ut : E → ℂ := fun ω => Q⁻¹ • q ω with hutdef
  have hδm : MemLp δ 2 ν := (hp.const_smul P⁻¹).sub (hq.const_smul Q⁻¹)
  have hum : MemLp ut 2 ν := hq.const_smul Q⁻¹
  have hut : (eLpNorm ut 2 ν).toReal = 1 := by
    rw [show ut = Q⁻¹ • q from rfl, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
      Real.norm_of_nonneg hQ.le, inv_mul_cancel₀ hQ.ne']
  have hδ : (eLpNorm δ 2 ν).toReal ≤ 3 * ε := by
    have h1 := weighted_delta_fun_le (ν := ν) (fun _ => (1 : ℝ)) p q hQ hε0 hε hPQ
      ((hp.sub hq).const_smul (1 : ℝ)) (hq.const_smul (1 : ℝ))
    simp only [one_smul] at h1
    have e : (fun x => p x - q x) = p - q := rfl
    rw [e] at h1
    have hq1 : (eLpNorm (fun x => q x) 2 ν).toReal / Q = 1 := div_self hQ.ne'
    rw [hq1] at h1
    have h3 : (eLpNorm (p - q) 2 ν).toReal / Q ≤ ε := by rw [div_le_iff₀ hQ]; exact ha1'
    calc (eLpNorm δ 2 ν).toReal ≤ 4 / 3 * ((eLpNorm (p - q) 2 ν).toReal / Q) + 4 / 3 * ε * 1 := h1
      _ ≤ 4 / 3 * ε + 4 / 3 * ε * 1 := by gcongr
      _ ≤ 3 * ε := by linarith
  -- per weight
  have hfkQ : Real.sqrt (f k) ≤ Q / Real.sqrt c := by
    have hlowk : c * f k ≤ Q ^ 2 := hlow k
    rw [le_div_iff₀ hsc, ← Real.sqrt_mul hfk]
    calc Real.sqrt (f k * c) ≤ Real.sqrt (Q ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = Q := Real.sqrt_sq hQ.le
  have hWq' : ∀ a ∈ s, (eLpNorm (fun ω => w a ω • q ω) 2 ν).toReal ≤ C2 * Q * w a k := by
    intro a ha
    refine (eLpNorm_withDensity_weighted_le (μ := volume) hf.meas (fun ω => (hf.pos ω).le) (w a) q
      (A := C2f a * Q * w a k) (by have := hw0 a k; have := hC2f a; positivity) (hWq a ha).aestronglyMeasurable
      (le_trans (le_of_eq (lintegral_congr fun ω => by rw [hW2])) (h4f a (hγ a ha) k))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC2a a ha) hQ.le) (hw0 a k)
  have hWδ : ∀ a ∈ s, (eLpNorm (fun ω => w a ω • δ ω) 2 ν).toReal ≤ 4 / 3 * (κ + C2) * ε * w a k := by
    intro a has
    have hpq : MemLp (fun ω => w a ω • (p ω - q ω)) 2 ν := by
      have e : (fun ω => w a ω • (p ω - q ω)) = (fun ω => w a ω • p ω) - (fun ω => w a ω • q ω) := by
        ext ω; simp [smul_sub]
      rw [e]; exact (hWp a has).sub (hWq a has)
    have h1 := weighted_delta_fun_le (ν := ν) (w a) p q hQ hε0 hε hPQ hpq (hWq a has)
    have hA := eLpNorm_withDensity_weighted_le (μ := volume) hf.meas (fun ω => (hf.pos ω).le) (w a)
      (fun ω => p ω - q ω) (A := ε * w a k * Real.sqrt (f k)) (by have := hw0 a k; positivity)
      hpq.aestronglyMeasurable (by
        refine le_trans (le_of_eq (lintegral_congr fun ω => by rw [hW2])) ((haW a has).trans (le_of_eq ?_))
        rw [mul_pow, mul_pow, Real.sq_sqrt hfk, hW2])
    have ha : (eLpNorm (fun ω => w a ω • (p ω - q ω)) 2 ν).toReal / Q ≤ κ * ε * w a k := by
      rw [div_le_iff₀ hQ]
      refine hA.trans ?_
      have : ε * w a k * Real.sqrt (f k) ≤ ε * w a k * (Q / Real.sqrt c) :=
        mul_le_mul_of_nonneg_left hfkQ (by have := hw0 a k; positivity)
      refine this.trans (le_of_eq ?_)
      simp only [κ]; field_simp
    have hb : (eLpNorm (fun ω => w a ω • q ω) 2 ν).toReal / Q ≤ C2 * w a k := by
      rw [div_le_iff₀ hQ]; linarith [hWq' a has]
    calc (eLpNorm (fun ω => w a ω • δ ω) 2 ν).toReal ≤ 4 / 3 * (κ * ε * w a k) + 4 / 3 * ε * (C2 * w a k) :=
          h1.trans (by gcongr)
      _ = _ := by ring
  have hWu : ∀ a ∈ s, (eLpNorm (fun ω => w a ω • ut ω) 2 ν).toReal ≤ C2 * w a k := by
    intro a ha
    have eWu : (fun ω => w a ω • ut ω) = Q⁻¹ • (fun ω => w a ω • q ω) := by
      ext ω; simp only [hutdef, Pi.smul_apply, smul_comm (w a ω)]
    rw [eWu, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv, Real.norm_of_nonneg hQ.le,
      inv_mul_le_iff₀ hQ]
    linarith [hWq' a ha]
  have hWδm : ∀ a ∈ s, MemLp (fun ω => w a ω • δ ω) 2 ν := fun a ha => by
    have eWδ : (fun ω => w a ω • δ ω) = P⁻¹ • (fun ω => w a ω • p ω) - Q⁻¹ • (fun ω => w a ω • q ω) := by
      ext ω; simp only [hδdef, Pi.sub_apply, Pi.smul_apply, smul_sub, smul_comm (w a ω)]
    rw [eWδ]; exact ((hWp a ha).const_smul _).sub ((hWq a ha).const_smul _)
  have hWum : ∀ a ∈ s, MemLp (fun ω => w a ω • ut ω) 2 ν := fun a ha => by
    have eWu : (fun ω => w a ω • ut ω) = Q⁻¹ • (fun ω => w a ω • q ω) := by
      ext ω; simp only [hutdef, Pi.smul_apply, smul_comm (w a ω)]
    rw [eWu]; exact (hWq a ha).const_smul _
  have hhm := (hg.sub (measurable_const (a := g k))).aestronglyMeasurable (μ := ν)
  exact dk_le_sum (ν := ν) s (fun ω => g ω - g k) w Bw (fun a => w a k) δ ut hε0 hB (fun a _ => hw0 a k)
    (Filter.Eventually.of_forall fun ω => by
      have h1 := hgB ω; have h2 := hgB k
      calc |g ω - g k| ≤ |g ω| + |g k| := abs_sub _ _
        _ ≤ ∑ a ∈ s, Bw a * w a ω + ∑ a ∈ s, Bw a * w a k := by simp only [w]; linarith
        _ = ∑ a ∈ s, Bw a * (|w a ω| + w a k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [abs_of_nonneg (hw0 a ω)]; ring)
    (hhm.smul hδm.aestronglyMeasurable) (hhm.smul hum.aestronglyMeasurable) hWδm hWum hδm hum hδ hut hWδ hWu

/-- **`lem:tv-close`(b)** (paper form, weight `log²(2+|ω|)`): for every `C₃ ≥ 0` there is `C` such that, if
`|g(ω) - g(k)| ≤ B(1 + |log((1+|ω|)/(1+|k|))|)`, `|k| ≤ Ω`, `‖p_k - q_k‖ ≤ ε‖q_k‖` (`ε ≤ 1/4`) and
`∫log²(2+|ω|)f|p_k-q_k|² ≤ C₃log²(2+Ω)ε²f(k)`, then `d_k(g) ≤ CBε log(2+Ω)`. -/
theorem tv_close_b_paper {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) :
    ∀ C3 : ℝ, 0 ≤ C3 → ∃ C, 0 ≤ C ∧ ∀ (k : E) {B ε Ω : ℝ}, 0 ≤ B → 0 ≤ ε → ε ≤ 1 / 4 → ‖k‖ ≤ Ω →
      ∀ {g : E → ℝ}, Measurable g →
      (∀ ω, |g ω - g k| ≤ B * (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|)) →
      ∀ p : E → ℂ, MemLp p 2 (wμ volume f) →
      let q : E → ℂ := fun ω => angFT (cplx χ) (ω - k)
      let ν := wμ volume f
      let P := (eLpNorm p 2 ν).toReal
      let Q := (eLpNorm q 2 ν).toReal
      ∫⁻ ω, ENNReal.ofReal (f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((ε * Q) ^ 2) →
      ∫⁻ ω, ENNReal.ofReal (Real.log (2 + ‖ω‖) ^ 2 * f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤
        ENNReal.ofReal (C3 * Real.log (2 + Ω) ^ 2 * ε ^ 2 * f k) →
      (eLpNorm (fun ω => (g ω - g k) • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal +
          (eLpNorm (fun ω => (g ω - g k) • (Q⁻¹ • q ω)) 2 ν).toReal *
            (eLpNorm (fun ω => P⁻¹ • p ω - Q⁻¹ • q ω) 2 ν).toReal ≤
        C * B * ε * Real.log (2 + Ω) := by
  intro C3 hC3
  obtain ⟨c, hc, hlow⟩ := qnorm_sq_ge hf hfi hχ hne
  obtain ⟨CL, hCL, hL⟩ := taper_weighted_lintegral_le hf hfi hχ hne 2
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  set C1 := 4 / 3 * (Real.sqrt C3 / Real.sqrt c + Real.sqrt CL)
  set C2 := Real.sqrt CL
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 + 1 / Real.log 2) * (C1 + 6 + 3 * C2), by positivity,
    fun k B ε Ω hB hε0 hε hkΩ g hg hgB p hp => ?_⟩
  intro q ν P Q ha1 haW
  have hq := memLp_q hfi hχ k
  have hQ : 0 < Q := taper_qnorm_pos hf hfi hχ hne k
  have hfk := (hf.pos k).le
  have hΩ0 : 0 ≤ Ω := (norm_nonneg k).trans hkΩ
  set W : E → ℝ := fun ω => Real.log (2 + ‖ω‖)
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => Real.log_nonneg (by linarith [norm_nonneg ω])
  have hWm : Measurable W := by fun_prop
  have hLΩ : 0 ≤ Real.log (2 + Ω) := Real.log_nonneg (by linarith)
  have hWk : W k ≤ Real.log (2 + Ω) := Real.log_le_log (by positivity) (by linarith)
  -- `∫ W² f |q|² ≤ C_L Q² W(k)²`
  have hLk := hL k (fun ω => W ω ^ 2) (hWm.pow_const 2) (fun ω => sq_nonneg _) (fun ω => by
    have h1 := log_two_add_le ω k
    have h2 : (W ω) ^ 2 ≤ ((1 + ‖ω - k‖) * W k) ^ 2 := pow_le_pow_left₀ (hW0 ω) h1 2
    rw [mul_pow] at h2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h2)
  have hWqm : MemLp (fun ω => W ω • q ω) 2 ν := by
    refine memLp_wμ_of_lintegral_lt_top hf.meas (hWm.aestronglyMeasurable.smul hq.aestronglyMeasurable) ?_
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) (lt_of_le_of_lt hLk ENNReal.ofReal_lt_top)
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (hW0 ω), ← ENNReal.ofReal_pow (hW0 ω), ← mul_assoc,
      ← ENNReal.ofReal_mul (hf.pos ω).le, mul_comm (f ω)]
  have hWpqm : MemLp (fun ω => W ω • (p ω - q ω)) 2 ν := by
    refine memLp_wμ_of_lintegral_lt_top hf.meas (hWm.aestronglyMeasurable.smul (hp.sub hq).aestronglyMeasurable) ?_
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) (lt_of_le_of_lt haW ENNReal.ofReal_lt_top)
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (hW0 ω), ← ENNReal.ofReal_pow (hW0 ω), ← mul_assoc,
      ← ENNReal.ofReal_mul (hf.pos ω).le, mul_comm (f ω)]
  have hWpm : MemLp (fun ω => W ω • p ω) 2 ν := by
    have e : (fun ω => W ω • p ω) = (fun ω => W ω • (p ω - q ω)) + (fun ω => W ω • q ω) := by
      ext ω; simp [smul_sub]
    rw [e]; exact hWpqm.add hWqm
  have ha1' := close_norm_of_lintegral hf.meas (fun ω => (hf.pos ω).le) hp hq (by positivity) ha1
  have hPQ : |P - Q| ≤ ε * Q := (abs_eLpNorm_sub_le hp hq).trans ha1'
  set δ : E → ℂ := fun ω => P⁻¹ • p ω - Q⁻¹ • q ω with hδdef
  set ut : E → ℂ := fun ω => Q⁻¹ • q ω with hutdef
  have hδm : MemLp δ 2 ν := (hp.const_smul P⁻¹).sub (hq.const_smul Q⁻¹)
  have hum : MemLp ut 2 ν := hq.const_smul Q⁻¹
  have hut : (eLpNorm ut 2 ν).toReal = 1 := by
    rw [show ut = Q⁻¹ • q from rfl, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
      Real.norm_of_nonneg hQ.le, inv_mul_cancel₀ hQ.ne']
  have hδ : (eLpNorm δ 2 ν).toReal ≤ 3 * ε := by
    have h1 := weighted_delta_fun_le (ν := ν) (fun _ => (1 : ℝ)) p q hQ hε0 hε hPQ
      ((hp.sub hq).const_smul (1 : ℝ)) (hq.const_smul (1 : ℝ))
    simp only [one_smul] at h1
    have e : (fun x => p x - q x) = p - q := rfl
    rw [e] at h1
    have hq1 : (eLpNorm (fun x => q x) 2 ν).toReal / Q = 1 := div_self hQ.ne'
    rw [hq1] at h1
    have h3 : (eLpNorm (p - q) 2 ν).toReal / Q ≤ ε := by rw [div_le_iff₀ hQ]; exact ha1'
    calc (eLpNorm δ 2 ν).toReal ≤ 4 / 3 * ((eLpNorm (p - q) 2 ν).toReal / Q) + 4 / 3 * ε * 1 := h1
      _ ≤ 4 / 3 * ε + 4 / 3 * ε * 1 := by gcongr
      _ ≤ 3 * ε := by linarith
  -- weighted norms
  have hWq : (eLpNorm (fun ω => W ω • q ω) 2 ν).toReal ≤ C2 * Q * Real.log (2 + Ω) := by
    refine (eLpNorm_withDensity_weighted_le (μ := volume) hf.meas (fun ω => (hf.pos ω).le) W q
      (A := C2 * Q * W k) (by have := hW0 k; positivity) hWqm.aestronglyMeasurable
      ((le_of_eq (lintegral_congr fun ω => rfl)).trans (hLk.trans (le_of_eq ?_)))).trans ?_
    · congr 1; simp only [C2]; rw [mul_pow, mul_pow, Real.sq_sqrt hCL]
    · exact mul_le_mul_of_nonneg_left hWk (by positivity)
  have hfkQ : Real.sqrt (f k) ≤ Q / Real.sqrt c := by
    have hlowk : c * f k ≤ Q ^ 2 := hlow k
    rw [le_div_iff₀ hsc, ← Real.sqrt_mul hfk]
    calc Real.sqrt (f k * c) ≤ Real.sqrt (Q ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = Q := Real.sqrt_sq hQ.le
  have hWpq : (eLpNorm (fun ω => W ω • (p ω - q ω)) 2 ν).toReal ≤
      Real.sqrt C3 * Real.log (2 + Ω) * ε * Real.sqrt (f k) := by
    refine eLpNorm_withDensity_weighted_le (μ := volume) hf.meas (fun ω => (hf.pos ω).le) W (fun ω => p ω - q ω)
      (by positivity) hWpqm.aestronglyMeasurable (haW.trans (le_of_eq ?_))
    congr 1; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC3, Real.sq_sqrt hfk]
  have hWδ : (eLpNorm (fun ω => W ω • δ ω) 2 ν).toReal ≤ C1 * ε * Real.log (2 + Ω) := by
    have h1 := weighted_delta_fun_le (ν := ν) W p q hQ hε0 hε hPQ hWpqm hWqm
    have ha : (eLpNorm (fun ω => W ω • (p ω - q ω)) 2 ν).toReal / Q ≤
        Real.sqrt C3 / Real.sqrt c * ε * Real.log (2 + Ω) := by
      rw [div_le_iff₀ hQ]
      refine hWpq.trans ?_
      have := mul_le_mul_of_nonneg_left hfkQ (by positivity : (0 : ℝ) ≤ Real.sqrt C3 * Real.log (2 + Ω) * ε)
      refine this.trans (le_of_eq ?_)
      field_simp
    have hb : (eLpNorm (fun ω => W ω • q ω) 2 ν).toReal / Q ≤ C2 * Real.log (2 + Ω) := by
      rw [div_le_iff₀ hQ]; linarith
    calc (eLpNorm (fun ω => W ω • δ ω) 2 ν).toReal ≤
          4 / 3 * (Real.sqrt C3 / Real.sqrt c * ε * Real.log (2 + Ω)) + 4 / 3 * ε * (C2 * Real.log (2 + Ω)) :=
          h1.trans (by gcongr)
      _ = _ := by simp only [C1, C2]; ring
  have hWu : (eLpNorm (fun ω => W ω • ut ω) 2 ν).toReal ≤ C2 * Real.log (2 + Ω) := by
    have eWu : (fun ω => W ω • ut ω) = Q⁻¹ • (fun ω => W ω • q ω) := by
      ext ω; simp only [hutdef, Pi.smul_apply, smul_comm (W ω)]
    rw [eWu, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv, Real.norm_of_nonneg hQ.le,
      inv_mul_le_iff₀ hQ]
    linarith
  have hWδm : MemLp (fun ω => W ω • δ ω) 2 ν := by
    have eWδ : (fun ω => W ω • δ ω) = P⁻¹ • (fun ω => W ω • p ω) - Q⁻¹ • (fun ω => W ω • q ω) := by
      ext ω; simp only [hδdef, Pi.sub_apply, Pi.smul_apply, smul_sub, smul_comm (W ω)]
    rw [eWδ]; exact (hWpm.const_smul _).sub (hWqm.const_smul _)
  have hWum : MemLp (fun ω => W ω • ut ω) 2 ν := by
    have eWu : (fun ω => W ω • ut ω) = Q⁻¹ • (fun ω => W ω • q ω) := by
      ext ω; simp only [hutdef, Pi.smul_apply, smul_comm (W ω)]
    rw [eWu]; exact hWqm.const_smul _
  have hhm := (hg.sub (measurable_const (a := g k))).aestronglyMeasurable (μ := ν)
  have := dk_le_log (ν := ν) (fun ω => g ω - g k) (fun ω => ‖ω‖) (fun ω => norm_nonneg ω) δ ut hB (norm_nonneg k)
    hkΩ (Filter.Eventually.of_forall hgB) (hhm.smul hδm.aestronglyMeasurable) (hhm.smul hum.aestronglyMeasurable)
    hWδm hWum hδm hum hδ hut hWδ hWu
  refine this.trans (le_of_eq ?_)
  ring

end MLEJets.TvClose
