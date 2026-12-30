import MLEJets.Constr2Diag
import MLEJets.QuCloseCPaper

/-!
# The diagonal term of `lem:tv-generic` with a logarithmic envelope (`prop:nlbeta`(a), `d_k(s_β^{(K')})`)

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), *Lower bound*:

> "`d_k(s_β^{(K')}) ≤ Cϵ log(2+Ω)` by Lemma `lem:tv-close`(b) with the logarithmic weight of Lemma `gd-lem:close`(a),
> since `|s_β^{(K')}(ω) − s_β^{(K')}(k)| ≤ C(1+|log{(1+|ω|)/(1+|k|)}|)`."

`quad_close_power_paper` and `quad_pCoef_paper` (Constr2Quad, Constr2Diag) turn `d_k ≤ …` into the Rayleigh clause
of Construction 2 for a *bounded* symbol `g`. Here `g` is only controlled by the logarithmic oscillation
`|g(ω) − g(k)| ≤ 2B W_k(ω)^{1/2}` (`W_k = logW k`), so `g` is unbounded; the integrability comes from
`∫ W_k f < ∞` instead.

* `memLp_logEnv_mul`: `G F ∈ L²(f)` for `|G| ≤ 2BW_k^{1/2}`, `F` bounded, `W_k f ∈ L¹`.
* **`quad_close_log`**: `|∫ f(g − g(k))|p/‖p‖|²| ≤ e_k(g) + D` whenever `D` bounds the `lem:tv-close`(b) quantity.
* **`quad_pCoef_log`**: the same for the normalised LPR coefficients, in the Rayleigh form
  `|∫ g f |∑_j pCoef_j e^{i⟨t_j,·⟩}|² − g(k)| ≤ e_k(g) + D`.
* **`quad_pCoef_log_paper`**: with `D = C₂Bϵ` from `lem_quclose_c_log_paper`, `ϵ = C₁ε^{β₀}(1 + log(1/ε))`.
* `integrable_logW_mul`: `W_k f ∈ L¹` for `f ≤ C(1+|ω|)^{-s}`, `s > d`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.TvClose

open MeasureTheory GaussianLean.WeightedL2 GaussianLean.Taper GaussianLean.ModelClose MLEJets.QuClose GaussianLean.R1
  MLEJets.QuCloseC

universe u

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma one_le_logW (k ω : E) : 1 ≤ logW k ω := by
  unfold logW
  have : (1 : ℝ) ≤ 1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by linarith [abs_nonneg (Real.log ((1 + ‖ω‖) / (1 + ‖k‖)))]
  nlinarith

lemma measurable_logW (k : E) : Measurable (logW k) := by unfold logW; fun_prop

/-- `|g(ω)| ≤ |g(k)| + 2B W_k(ω)` from the logarithmic oscillation bound. -/
lemma abs_le_of_logEnv {g : E → ℝ} {B : ℝ} (hB : 0 ≤ B) (k : E)
    (hgB : ∀ ω, |g ω - g k| ≤ 2 * B * Real.sqrt (logW k ω)) (ω : E) :
    |g ω| ≤ |g k| + 2 * B * logW k ω := by
  have h1 := one_le_logW k ω
  have hs : Real.sqrt (logW k ω) ≤ logW k ω := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have := hgB ω
  have h2 : |g ω| ≤ |g ω - g k| + |g k| := by
    have := abs_add_le (g ω - g k) (g k); simpa using this
  nlinarith

/-- **`G F ∈ L²(f)`** for `|G| ≤ 2BW_k^{1/2}`, `F` bounded and `W_k f ∈ L¹`. -/
lemma memLp_logEnv_mul {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (k : E)
    (hWi : Integrable fun ω => logW k ω * f ω) {G : E → ℝ} (hGm : Measurable G) {B : ℝ}
    (hG : ∀ ω, |G ω| ≤ 2 * B * Real.sqrt (logW k ω)) {F : E → ℂ} (hFm : AEStronglyMeasurable F volume) {c : ℝ}
    (hF : ∀ ω, ‖F ω‖ ≤ c) : MemLp (fun ω => ((G ω : ℝ) : ℂ) * F ω) 2 (wμ volume f) := by
  have hm : AEStronglyMeasurable (fun ω => ((G ω : ℝ) : ℂ) * F ω) volume :=
    (Complex.measurable_ofReal.comp hGm).aestronglyMeasurable.mul hFm
  refine memLp_wμ_of_lintegral_lt_top hfm (hm.mono_ac (wμ_ac f)) ?_
  have hint : Integrable fun ω => (2 * B * c) ^ 2 * (logW k ω * f ω) := hWi.const_mul _
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hint.lintegral_lt_top
  have hW0 : 0 ≤ logW k ω := (zero_le_one.trans (one_le_logW k ω))
  have hc : 0 ≤ c := (norm_nonneg _).trans (hF ω)
  have hn : ‖((G ω : ℝ) : ℂ) * F ω‖ ≤ 2 * B * c * Real.sqrt (logW k ω) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |G ω| * ‖F ω‖ ≤ 2 * B * Real.sqrt (logW k ω) * c :=
          mul_le_mul (hG ω) (hF ω) (norm_nonneg _) ((abs_nonneg _).trans (hG ω))
      _ = _ := by ring
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hf0 ω)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ‖((G ω : ℝ) : ℂ) * F ω‖ ^ 2 ≤ (2 * B * c) ^ 2 * logW k ω := by
    have h0 := norm_nonneg (((G ω : ℝ) : ℂ) * F ω)
    calc ‖((G ω : ℝ) : ℂ) * F ω‖ ^ 2 ≤ (2 * B * c * Real.sqrt (logW k ω)) ^ 2 := pow_le_pow_left₀ h0 hn 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hW0]
  calc f ω * ‖((G ω : ℝ) : ℂ) * F ω‖ ^ 2 ≤ f ω * ((2 * B * c) ^ 2 * logW k ω) :=
        mul_le_mul_of_nonneg_left h2 (hf0 ω)
    _ = _ := by ring

/-- **Diagonal term of `lem:tv-generic`, logarithmic envelope**: for `p ∈ L²(f)` bounded, `|g(ω) − g(k)| ≤
2BW_k(ω)^{1/2}` and `W_k f ∈ L¹`, any bound `D` on the `lem:tv-close`(b) quantity gives
`|∫ f (g − g(k))|p/‖p‖|²| ≤ e_k(g) + D`. -/
theorem quad_close_log {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (k : E) {g : E → ℝ} (hg : Measurable g) {B : ℝ}
    (hgB : ∀ ω, |g ω - g k| ≤ 2 * B * Real.sqrt (logW k ω)) (hWi : Integrable fun ω => logW k ω * f ω)
    (p : E → ℂ) (hpm : AEStronglyMeasurable p volume) {cp : ℝ} (hpb : ∀ ω, ‖p ω‖ ≤ cp) {D : ℝ}
    (hD : (eLpNorm (fun ω => (g ω - g k) • (((eLpNorm p 2 (wμ volume f)).toReal)⁻¹ • p ω -
            ((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹ •
              angFT (cplx χ) (ω - k))) 2 (wμ volume f)).toReal +
        (eLpNorm (fun ω => (g ω - g k) • (((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹ •
              angFT (cplx χ) (ω - k))) 2 (wμ volume f)).toReal *
          (eLpNorm (fun ω => ((eLpNorm p 2 (wμ volume f)).toReal)⁻¹ • p ω -
            ((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹ •
              angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal ≤ D) :
    |∫ ω, f ω * (g ω - g k) * ‖((eLpNorm p 2 (wμ volume f)).toReal)⁻¹ • p ω‖ ^ 2| ≤ ekC f χ g k + D := by
  set ν := wμ volume f
  set q : E → ℂ := fun ω => angFT (cplx χ) (ω - k)
  set P := (eLpNorm p 2 ν).toReal
  set Q := (eLpNorm q 2 ν).toReal
  have hp : MemLp p 2 ν := memLp_of_bound hfi hpm hpb
  have hq : MemLp q 2 ν := memLp_q hfi hχ k
  obtain ⟨Cq, -, hCq⟩ := hχ.cplx.decay 0
  have hqb : ∀ ω, ‖q ω‖ ≤ Cq := fun ω => by simpa using hCq (ω - k)
  have hqm : AEStronglyMeasurable q volume :=
    (hχ.cplx.continuous_angFT.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  set u : E → ℂ := fun ω => P⁻¹ • p ω
  set ut : E → ℂ := fun ω => Q⁻¹ • q ω
  have hu : MemLp u 2 ν := hp.const_smul P⁻¹
  have hut : MemLp ut 2 ν := hq.const_smul Q⁻¹
  set G : E → ℝ := fun ω => g ω - g k
  have hGm : Measurable G := hg.sub_const _
  have hd : MemLp (fun ω => u ω - ut ω) 2 ν := hu.sub hut
  have hdb : ∀ ω, ‖u ω - ut ω‖ ≤ |P⁻¹| * cp + |Q⁻¹| * Cq := fun ω => by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · simp only [u, norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hpb ω) (abs_nonneg _)
    · simp only [ut, norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hqb ω) (abs_nonneg _)
  have hutb : ∀ ω, ‖ut ω‖ ≤ |Q⁻¹| * Cq := fun ω => by
    simp only [ut, norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hqb ω) (abs_nonneg _)
  have hGu := memLp_logEnv_mul hf.meas (fun ω => (hf.pos ω).le) k hWi hGm hgB
    (F := fun ω => u ω - ut ω) ((hpm.const_smul P⁻¹).sub (hqm.const_smul Q⁻¹)) hdb
  have hGut := memLp_logEnv_mul hf.meas (fun ω => (hf.pos ω).le) k hWi hGm hgB (F := ut) (hqm.const_smul Q⁻¹) hutb
  have hQ := abs_integral_quad_le hf.meas (fun ω => (hf.pos ω).le) G hu hut hGu hGut
  rw [norm_vec_eq hGu, norm_vec_eq hu, norm_vec_eq hGut, norm_vec_eq hd] at hQ
  have e1 : (fun ω => ((G ω : ℝ) : ℂ) * (u ω - ut ω)) =
      fun ω => (g ω - g k) • (P⁻¹ • p ω - Q⁻¹ • q ω) := by
    funext ω; simp only [G, u, ut, Complex.real_smul]
  have e2 : (fun ω => ((G ω : ℝ) : ℂ) * ut ω) = fun ω => (g ω - g k) • (Q⁻¹ • q ω) := by
    funext ω; simp only [G, ut, Complex.real_smul]
  rw [e1, e2] at hQ
  have hP1 : (eLpNorm u 2 ν).toReal ≤ 1 := by
    have : (eLpNorm u 2 ν).toReal = |P⁻¹| * P := by
      rw [show u = P⁻¹ • p from rfl, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
        Real.norm_eq_abs]
    rw [this]
    have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
    rcases hP0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne']
  have hn0 : 0 ≤ (eLpNorm (fun ω => (g ω - g k) • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal :=
    ENNReal.toReal_nonneg
  have hQpos : 0 < Q := taper_qnorm_pos hf hfi hχ hne k
  have hek : |∫ ω, f ω * G ω * ‖ut ω‖ ^ 2| = ekC f χ g k := by
    have hint : (∫ ω, f ω * G ω * ‖ut ω‖ ^ 2) =
        (Q ^ 2)⁻¹ * ∫ ω, f ω * (g ω - g k) * ‖angFT (cplx χ) (ω - k)‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [G, ut, q, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hQpos]
      ring
    rw [hint, abs_mul, abs_of_pos (by positivity), ekC, ← taper_qnorm_eq hf hfi hχ k]
    simp only [q, Q, ν]
    ring
  refine hQ.trans ?_
  rw [hek]
  have := mul_le_of_le_one_right hn0 hP1
  linarith

/-- **Rayleigh form of the logarithmic diagonal term** for the normalised LPR coefficients:
`|∫ g f |∑_j pCoef_j e^{i⟨t_j,·⟩}|² − g(k)| ≤ e_k(g) + D`. -/
theorem quad_pCoef_log {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {τ : Type*} [Fintype τ] (t : τ → E) (u : τ → E → ℝ) (k : E)
    {g : E → ℝ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hgB : ∀ ω, |g ω - g k| ≤ 2 * B * Real.sqrt (logW k ω)) (hWi : Integrable fun ω => logW k ω * f ω) {D : ℝ}
    (hD : let p : E → ℂ := lprM t u (modul k (cplx χ))
      let q : E → ℂ := fun ω => angFT (cplx χ) (ω - k)
      let ν := wμ volume f
      let P := (eLpNorm p 2 ν).toReal
      let Q := (eLpNorm q 2 ν).toReal
      (eLpNorm (fun ω => (g ω - g k) • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal +
          (eLpNorm (fun ω => (g ω - g k) • (Q⁻¹ • q ω)) 2 ν).toReal *
            (eLpNorm (fun ω => P⁻¹ • p ω - Q⁻¹ • q ω) 2 ν).toReal ≤ D)
    (hp0 : pVec f χ t u k ≠ 0) :
    |(∫ ω, g ω * f ω * ‖∑ j, pCoef f χ t u k j * GaussianLean.Christoffel.wave (t j) ω‖ ^ 2) - g k| ≤
      ekC f χ g k + D := by
  set p := lprM t u (modul k (cplx χ))
  have hp := memLp_p hfi χ t u k
  have hD' := quad_close_log hf hfi hχ hne k hg hgB hWi p (continuous_lprM t u _).aestronglyMeasurable
    (norm_lprM_le t u _) hD
  set U : E → ℝ := fun ω => ‖∑ j, pCoef f χ t u k j * GaussianLean.Christoffel.wave (t j) ω‖
  have hPn : (eLpNorm p 2 (wμ volume f)).toReal = ‖pVec f χ t u k‖ := (norm_vec_eq hp).symm
  have hU : ∀ ω, ‖((eLpNorm p 2 (wμ volume f)).toReal)⁻¹ • p ω‖ = U ω := fun ω => by
    simp only [U]; rw [sum_pCoef_wave, hPn]
  simp_rw [hU] at hD'
  have hunit : ‖∑ j, pCoef f χ t u k j • vec volume f (GaussianLean.Christoffel.wave (t j))‖ = 1 := by
    rw [sum_pCoef_vec hfi]; exact norm_nrmz hp0
  have hint1 : ∫ ω, f ω * U ω ^ 2 = 1 :=
    integral_norm_sq_wave_sum hf.meas (fun ω => (hf.pos ω).le) hfi t _ hunit
  set Bu := ∑ j, ‖pCoef f χ t u k j‖
  have hUb : ∀ ω, U ω ≤ Bu := fun ω => norm_sum_mul_wave_le _ t ω
  have hUm : AEStronglyMeasurable (fun ω => U ω ^ 2) volume := by
    have : Continuous fun ω => ∑ j, pCoef f χ t u k j * GaussianLean.Christoffel.wave (t j) ω := by
      unfold GaussianLean.Christoffel.wave; fun_prop
    exact (this.norm.pow 2).aestronglyMeasurable
  have hU2 : ∀ ω, ‖U ω ^ 2‖ ≤ Bu ^ 2 := fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hUb ω) 2
  have hfU : Integrable (fun ω => f ω * U ω ^ 2) :=
    hfi.mul_bdd hUm (Filter.Eventually.of_forall hU2)
  -- `|g| f ≤ (|g(k)| + 2BW_k) f ∈ L¹`
  have hgf : Integrable (fun ω => g ω * f ω) := by
    refine ((hfi.const_mul |g k|).add (hWi.const_mul (2 * B))).mono'
      (hg.aestronglyMeasurable.mul hf.meas.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
    have h1 := abs_le_of_logEnv hB k hgB ω
    have hf0 := (hf.pos ω).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf0]
    simp only [Pi.add_apply]
    nlinarith
  have hgfU : Integrable (fun ω => g ω * f ω * U ω ^ 2) :=
    hgf.mul_bdd hUm (Filter.Eventually.of_forall hU2)
  have heq : (∫ ω, g ω * f ω * U ω ^ 2) - g k = ∫ ω, f ω * (g ω - g k) * U ω ^ 2 := by
    have : (fun ω => f ω * (g ω - g k) * U ω ^ 2) =
        fun ω => g ω * f ω * U ω ^ 2 - g k * (f ω * U ω ^ 2) := by funext ω; ring
    rw [this, integral_sub hgfU (hfU.const_mul _), integral_const_mul, hint1, mul_one]
  rw [heq]
  exact hD'

/-- **`d_k(g) ≤ C₂Bϵ` in Rayleigh form** (`lem_quclose_c_log_paper` with `quad_pCoef_log`): for LPR weights at scale
`h ≤ ε ≤ ½`, `ϵ = C₁ε^{β₀}(1 + log(1/ε)) ≤ ¼`, `|k| ≤ ε/h`, and `|g(ω) − g(k)| ≤ 2BW_k(ω)^{1/2}`,
`|∫ g f |∑_j pCoef_j e^{i⟨t_j,·⟩}|² − g(k)| ≤ e_k(g) + C₂Bϵ`. -/
theorem quad_pCoef_log_paper (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    {f₀ : E → ℝ} {Cr Mr : ℝ} (hf : DensityRatio f₀ Cr Mr) (hfi : Integrable f₀) {β₀ cf Cf M : ℝ}
    (hb : (d : ℝ) < 2 * β₀) (hbm : 2 * β₀ < 2 * m + 2) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hMs : 2 * β₀ + 1 ≤ M) (hMd : (d : ℝ) < M) (hfl : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f₀ ω)
    (hfu : ∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h → ∀ {ε : ℝ}, h ≤ ε →
      ε ≤ 1 / 2 → C₁ * ε ^ β₀ * (1 + Real.log (1 / ε)) ≤ 1 / 4 → ∀ (k : E), ‖k‖ ≤ ε / h →
      ∀ {B : ℝ} {g : E → ℝ}, 0 ≤ B → Measurable g → (∀ ω, |g ω - g k| ≤ 2 * B * Real.sqrt (logW k ω)) →
      Integrable (fun ω => logW k ω * f₀ ω) → pVec f₀ χ t u k ≠ 0 →
      |(∫ ω, g ω * f₀ ω * ‖∑ j, pCoef f₀ χ t u k j * GaussianLean.Christoffel.wave (t j) ω‖ ^ 2) - g k| ≤
        ekC f₀ χ g k + C₂ * B * (C₁ * ε ^ β₀ * (1 + Real.log (1 / ε))) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, H⟩ := lem_quclose_c_log_paper.{u} CW m hχ hne hf hfi hb hbm hcf hCf hMs hMd hfl hfu
  refine ⟨C₁, C₂, hC₁, hC₂, fun t u K₁ h κ hW hK₁ hχK hh ε hhε hε hϵ k hk B g hB hg hgB hWi hp0 => ?_⟩
  exact quad_pCoef_log hf hfi hχ hne t u k hg hB hgB hWi
    (H t u K₁ h κ hW hK₁ hχK hh hhε hε hϵ k hk hB hg hgB) hp0

/-! ### Mixed symbols: a bounded part plus a logarithmic part -/

/-- The quantity bounded by `lem:tv-close`: `‖(g − g(k))(u − ũ)‖ + ‖(g − g(k))ũ‖‖u − ũ‖` in `L²(f)`, with
`u = p/‖p‖`, `ũ = q_k/‖q_k‖`. -/
def dqTV (f χ : E → ℝ) (p : E → ℂ) (k : E) (g : E → ℝ) : ℝ :=
  (eLpNorm (fun ω => (g ω - g k) • (((eLpNorm p 2 (wμ volume f)).toReal)⁻¹ • p ω -
      ((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹ • angFT (cplx χ) (ω - k)))
      2 (wμ volume f)).toReal +
    (eLpNorm (fun ω => (g ω - g k) • (((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹ •
        angFT (cplx χ) (ω - k))) 2 (wμ volume f)).toReal *
      (eLpNorm (fun ω => ((eLpNorm p 2 (wμ volume f)).toReal)⁻¹ • p ω -
        ((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹ • angFT (cplx χ) (ω - k))
        2 (wμ volume f)).toReal

lemma toReal_eLpNorm_add_le {ν : Measure E} {F₁ F₂ : E → ℂ} (h₁ : MemLp F₁ 2 ν) (h₂ : MemLp F₂ 2 ν) :
    (eLpNorm (fun ω => F₁ ω + F₂ ω) 2 ν).toReal ≤ (eLpNorm F₁ 2 ν).toReal + (eLpNorm F₂ 2 ν).toReal := by
  rw [← ENNReal.toReal_add h₁.eLpNorm_ne_top h₂.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₁.eLpNorm_ne_top, h₂.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (p := 2) (f := F₁) (g := F₂) (by norm_num))

lemma dq_abstract_add_le {ν : Measure E} {k : E} {g₁ g₂ : E → ℝ} {Fd Fu : E → ℂ}
    (h₁ : MemLp (fun ω => (g₁ ω - g₁ k) • Fd ω) 2 ν) (h₂ : MemLp (fun ω => (g₂ ω - g₂ k) • Fd ω) 2 ν)
    (h₃ : MemLp (fun ω => (g₁ ω - g₁ k) • Fu ω) 2 ν) (h₄ : MemLp (fun ω => (g₂ ω - g₂ k) • Fu ω) 2 ν) :
    (eLpNorm (fun ω => ((g₁ ω + g₂ ω) - (g₁ k + g₂ k)) • Fd ω) 2 ν).toReal +
        (eLpNorm (fun ω => ((g₁ ω + g₂ ω) - (g₁ k + g₂ k)) • Fu ω) 2 ν).toReal * (eLpNorm Fd 2 ν).toReal ≤
      ((eLpNorm (fun ω => (g₁ ω - g₁ k) • Fd ω) 2 ν).toReal +
        (eLpNorm (fun ω => (g₁ ω - g₁ k) • Fu ω) 2 ν).toReal * (eLpNorm Fd 2 ν).toReal) +
      ((eLpNorm (fun ω => (g₂ ω - g₂ k) • Fd ω) 2 ν).toReal +
        (eLpNorm (fun ω => (g₂ ω - g₂ k) • Fu ω) 2 ν).toReal * (eLpNorm Fd 2 ν).toReal) := by
  have e : ∀ (F : E → ℂ), (fun ω => ((g₁ ω + g₂ ω) - (g₁ k + g₂ k)) • F ω) =
      fun ω => (g₁ ω - g₁ k) • F ω + (g₂ ω - g₂ k) • F ω := fun F => by
    funext ω; rw [← add_smul]; ring_nf
  rw [e, e]
  have a1 := toReal_eLpNorm_add_le h₁ h₂
  have a2 := toReal_eLpNorm_add_le h₃ h₄
  have hn : 0 ≤ (eLpNorm Fd 2 ν).toReal := ENNReal.toReal_nonneg
  have a3 := mul_le_mul_of_nonneg_right a2 hn
  rw [add_mul] at a3
  linarith

/-- **`dqTV` is subadditive in the symbol** (when the four products are in `L²(f)`). -/
theorem dqTV_add_le {f χ : E → ℝ} {p : E → ℂ} {k : E} {g₁ g₂ : E → ℝ}
    (h₁ : MemLp (fun ω => (g₁ ω - g₁ k) • (((eLpNorm p 2 (wμ volume f)).toReal)⁻¹ • p ω -
      ((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹ • angFT (cplx χ) (ω - k)))
      2 (wμ volume f))
    (h₂ : MemLp (fun ω => (g₂ ω - g₂ k) • (((eLpNorm p 2 (wμ volume f)).toReal)⁻¹ • p ω -
      ((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹ • angFT (cplx χ) (ω - k)))
      2 (wμ volume f))
    (h₃ : MemLp (fun ω => (g₁ ω - g₁ k) • (((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹ •
        angFT (cplx χ) (ω - k))) 2 (wμ volume f))
    (h₄ : MemLp (fun ω => (g₂ ω - g₂ k) • (((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹ •
        angFT (cplx χ) (ω - k))) 2 (wμ volume f)) :
    dqTV f χ p k (fun ω => g₁ ω + g₂ ω) ≤ dqTV f χ p k g₁ + dqTV f χ p k g₂ :=
  dq_abstract_add_le (Fd := fun ω => ((eLpNorm p 2 (wμ volume f)).toReal)⁻¹ • p ω -
      ((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹ • angFT (cplx χ) (ω - k))
    (Fu := fun ω => ((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹ •
        angFT (cplx χ) (ω - k)) h₁ h₂ h₃ h₄

/-- The two products `G(a p − b q_k)` and `G b q_k` of `dqTV` are in `L²(f)` for `|G| ≤ 2BW_k^{1/2}`, `p` bounded. -/
lemma memLp_pair_logEnv {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) {χ : E → ℝ} (hχ : IsTaper χ)
    (k : E) (hWi : Integrable fun ω => logW k ω * f ω) {G : E → ℝ} (hGm : Measurable G) {B : ℝ}
    (hG : ∀ ω, |G ω| ≤ 2 * B * Real.sqrt (logW k ω)) {p : E → ℂ} (hpm : AEStronglyMeasurable p volume)
    {c : ℝ} (hpb : ∀ ω, ‖p ω‖ ≤ c) (a b : ℝ) :
    MemLp (fun ω => G ω • (a • p ω - b • angFT (cplx χ) (ω - k))) 2 (wμ volume f) ∧
      MemLp (fun ω => G ω • (b • angFT (cplx χ) (ω - k))) 2 (wμ volume f) := by
  obtain ⟨Cq, -, hCq⟩ := hχ.cplx.decay 0
  have hqb : ∀ ω, ‖angFT (cplx χ) (ω - k)‖ ≤ Cq := fun ω => by simpa using hCq (ω - k)
  have hqm : AEStronglyMeasurable (fun ω => angFT (cplx χ) (ω - k)) volume :=
    (hχ.cplx.continuous_angFT.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have conv : ∀ F : E → ℂ, (fun ω => G ω • F ω) = fun ω => ((G ω : ℝ) : ℂ) * F ω := fun F => by
    funext ω; rw [Complex.real_smul]
  rw [conv, conv]
  constructor
  · refine memLp_logEnv_mul hfm hf0 k hWi hGm hG (F := fun ω => a • p ω - b • angFT (cplx χ) (ω - k))
      ((hpm.const_smul a).sub (hqm.const_smul b)) (c := |a| * c + |b| * Cq) fun ω => ?_
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hpb ω) (abs_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hqb ω) (abs_nonneg _)
  · refine memLp_logEnv_mul hfm hf0 k hWi hGm hG (F := fun ω => b • angFT (cplx χ) (ω - k))
      (hqm.const_smul b) (c := |b| * Cq) fun ω => ?_
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hqb ω) (abs_nonneg _)

/-- **Rayleigh form for a bounded plus a logarithmic symbol**: `g = g₁ + g₂` with `|g₁| ≤ A` and
`|g₂(ω) − g₂(k)| ≤ 2BW_k(ω)^{1/2}`; then `|∫ g f |∑_j pCoef_j e^{i⟨t_j,·⟩}|² − g(k)| ≤ e_k(g) + D₁ + D₂` for any
bounds `dqTV(g₁) ≤ D₁` (e.g. `tv_close_a_power_paper`) and `dqTV(g₂) ≤ D₂` (e.g. `lem_quclose_c_log_paper`). -/
theorem quad_pCoef_mixed {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {τ : Type*} [Fintype τ] (t : τ → E) (u : τ → E → ℝ) (k : E)
    {g₁ g₂ : E → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) {A B : ℝ} (hA : ∀ ω, |g₁ ω| ≤ A) (hB : 0 ≤ B)
    (hgB : ∀ ω, |g₂ ω - g₂ k| ≤ 2 * B * Real.sqrt (logW k ω)) (hWi : Integrable fun ω => logW k ω * f ω)
    {D₁ D₂ : ℝ} (hD₁ : dqTV f χ (lprM t u (modul k (cplx χ))) k g₁ ≤ D₁)
    (hD₂ : dqTV f χ (lprM t u (modul k (cplx χ))) k g₂ ≤ D₂) (hp0 : pVec f χ t u k ≠ 0) :
    |(∫ ω, (g₁ ω + g₂ ω) * f ω * ‖∑ j, pCoef f χ t u k j * GaussianLean.Christoffel.wave (t j) ω‖ ^ 2) -
        (g₁ k + g₂ k)| ≤ ekC f χ (fun ω => g₁ ω + g₂ ω) k + (D₁ + D₂) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  -- the oscillation bounds
  have hosc₁ : ∀ ω, |g₁ ω - g₁ k| ≤ 2 * A * Real.sqrt (logW k ω) := fun ω => by
    have h1 : 1 ≤ Real.sqrt (logW k ω) := by
      rw [Real.le_sqrt zero_le_one (zero_le_one.trans (one_le_logW k ω))]; simpa using one_le_logW k ω
    have := abs_sub (g₁ ω) (g₁ k)
    nlinarith [hA ω, hA k]
  have hosc : ∀ ω, |(g₁ ω + g₂ ω) - (g₁ k + g₂ k)| ≤ 2 * (A + B) * Real.sqrt (logW k ω) := fun ω => by
    have := abs_add_le (g₁ ω - g₁ k) (g₂ ω - g₂ k)
    have e : (g₁ ω + g₂ ω) - (g₁ k + g₂ k) = (g₁ ω - g₁ k) + (g₂ ω - g₂ k) := by ring
    rw [e]; nlinarith [hosc₁ ω, hgB ω]
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (hf.pos ω).le
  obtain ⟨m1, m3⟩ := memLp_pair_logEnv hf.meas hf0 hχ k hWi (hg₁.sub_const (g₁ k)) hosc₁
    (continuous_lprM t u (modul k (cplx χ))).aestronglyMeasurable (norm_lprM_le t u _)
    ((eLpNorm (lprM t u (modul k (cplx χ))) 2 (wμ volume f)).toReal)⁻¹
    ((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹
  obtain ⟨m2, m4⟩ := memLp_pair_logEnv hf.meas hf0 hχ k hWi (hg₂.sub_const (g₂ k)) hgB
    (continuous_lprM t u (modul k (cplx χ))).aestronglyMeasurable (norm_lprM_le t u _)
    ((eLpNorm (lprM t u (modul k (cplx χ))) 2 (wμ volume f)).toReal)⁻¹
    ((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹
  have hadd := dqTV_add_le (f := f) (χ := χ) (p := lprM t u (modul k (cplx χ))) (k := k) m1 m2 m3 m4
  refine quad_pCoef_log hf hfi hχ hne t u k (hg₁.add hg₂) (by positivity) hosc hWi ?_ hp0
  exact hadd.trans (add_le_add hD₁ hD₂)

end MLEJets.TvClose
