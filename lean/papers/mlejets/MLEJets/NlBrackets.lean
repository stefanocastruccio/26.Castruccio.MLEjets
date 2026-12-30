import Mathlib
import MLEJets.FarBrackets

/-!
# `lem:nlbrackets`: brackets with noise

(MLE-jets paper, `supp/tool_far.tex`, Lemma "Brackets with noise": `lem:far-brackets`(i), (iii) with noise.)

With noise `σ²_ε` in a compact subset `[σ_lo, σ_hi] ⊂ (0, ∞)`, the brackets are `Σ^±_Q = Σ[f^±_Q] + s²_± I`,
`s²_± = σ²_Q ± ρ`. Unlike the noiseless case, no eigenvalue bound for `Σ[f⁻_Q]` is needed: `Σ⁻_Q ≥ s²_- I ≥ (σ_lo/2) I`.

* `noise_bracket_form`: in quadratic forms, from `f⁺ ≤ e^{δ/2}f⁻` on `|ω| ≤ A`, `n∫_{|ω|>A}f⁺ ≤ τ`,
  `s²_+ ≤ e^{δ/2}s²_-` and `τ ≤ (e^δ - e^{δ/2})s²_-`: `Σ⁺_Q ≤ e^δ Σ⁻_Q`;
* `nlbrackets_matrix`: the assembled statement with `δ = C'ρ log n`, explicit conditions for "large `n`";
* `nlbrackets_FR1`: all of (FR1): `Σ⁻_Q ≤ Σ_p ≤ Σ⁺_Q` for `p ∈ Q`, `Σ⁺_Q ≤ e^δΣ⁻_Q`, and `δ'_n ≤ 3C₄ρ log n`
  for frequencies `|k| ≤ n`.
-/

namespace GaussianLean

open Real MeasureTheory Matrix

set_option linter.unusedSectionVars false

section Noise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F →L[ℝ] ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (t : ι → F)

/-- The quadratic form of `Σ[g] + s I`. -/
lemma covMat_add_smul_one_quad {g : E → ℝ} (hg : Integrable g μ) (s : ℝ) (b : ι → ℝ) :
    b ⬝ᵥ ((covMat μ B t g + s • (1 : Matrix ι ι ℝ)) *ᵥ b) = gramForm μ B t g b + s * ∑ i, b i ^ 2 := by
  rw [add_mulVec, dotProduct_add, covMat_quad μ B t hg, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul]
  congr 2
  simp only [dotProduct, sq]

lemma covMat_add_smul_one_isHermitian (g : E → ℝ) (s : ℝ) :
    (covMat μ B t g + s • (1 : Matrix ι ι ℝ)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [star_trivial, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    covMat_apply_symm μ B t g j i]
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- Quadratic forms to Loewner order for noisy covariance matrices. -/
lemma posSemidef_of_noise_form_le {g₁ g₂ : E → ℝ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ)
    (c s₁ s₂ : ℝ)
    (h : ∀ b : ι → ℝ, gramForm μ B t g₁ b + s₁ * ∑ i, b i ^ 2 ≤
      c * (gramForm μ B t g₂ b + s₂ * ∑ i, b i ^ 2)) :
    (c • (covMat μ B t g₂ + s₂ • (1 : Matrix ι ι ℝ)) - (covMat μ B t g₁ + s₁ • (1 : Matrix ι ι ℝ))).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun b => ?_
  · have h2 := covMat_add_smul_one_isHermitian μ B t g₂ s₂
    have h1 := covMat_add_smul_one_isHermitian μ B t g₁ s₁
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← h2.apply i j, ← h1.apply i j]
    simp
  · rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
      covMat_add_smul_one_quad μ B t h₁, covMat_add_smul_one_quad μ B t h₂]
    linarith [h b]

/-- **The chain of `lem:nlbrackets`** in quadratic forms. -/
theorem noise_bracket_form {fm fp : E → ℝ} (hm : Integrable fm μ) (hp : Integrable fp μ)
    (hm0 : ∀ ω, 0 ≤ fm ω) (hp0 : ∀ ω, 0 ≤ fp ω) {A δ τ sm sp : ℝ}
    (hratio : ∀ ω, ‖ω‖ ≤ A → fp ω ≤ exp (δ / 2) * fm ω)
    (htail : Fintype.card ι * ∫ ω, ((fun ω : E => ‖ω‖) ⁻¹' Set.Ioi A).indicator fp ω ∂μ ≤ τ)
    (hsp : sp ≤ exp (δ / 2) * sm) (hτ : τ ≤ (exp δ - exp (δ / 2)) * sm) (hδ : 0 ≤ δ) :
    (exp δ • (covMat μ B t fm + sm • (1 : Matrix ι ι ℝ)) -
      (covMat μ B t fp + sp • (1 : Matrix ι ι ℝ))).PosSemidef := by
  set S := (fun ω : E => ‖ω‖) ⁻¹' Set.Ioi A
  have hS : MeasurableSet S := measurable_norm measurableSet_Ioi
  refine posSemidef_of_noise_form_le μ B t hp hm _ _ _ fun b => ?_
  have hsplit : fp = Sᶜ.indicator fp + S.indicator fp := by
    funext ω; simp only [Pi.add_apply]; rw [add_comm, Set.indicator_self_add_compl_apply]
  have h1 : gramForm μ B t (Sᶜ.indicator fp) b ≤ exp (δ / 2) * gramForm μ B t fm b := by
    rw [← gramForm_smul]
    refine gramForm_mono μ B t (hp.indicator hS.compl) (hm.const_mul _) (fun ω => ?_) b
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_notMem (by simpa using hω)]; exact mul_nonneg (exp_pos _).le (hm0 ω)
    · rw [Set.indicator_of_mem (by simpa using hω)]
      exact hratio ω (by simpa [S] using hω)
  have hb2 : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : gramForm μ B t (S.indicator fp) b ≤ τ * ∑ i, b i ^ 2 :=
    (gramForm_le_card μ B t (hp.indicator hS)
      (fun ω => Set.indicator_nonneg (fun ω _ => hp0 ω) ω) b).trans
      (mul_le_mul_of_nonneg_right htail hb2)
  have hsum : gramForm μ B t fp b =
      gramForm μ B t (Sᶜ.indicator fp) b + gramForm μ B t (S.indicator fp) b := by
    conv_lhs => rw [hsplit]
    exact gramForm_add μ B t (hp.indicator hS.compl) (hp.indicator hS) b
  have hg0 : 0 ≤ gramForm μ B t fm b := gramForm_nonneg μ B t hm0 b
  have he : exp (δ / 2) ≤ exp δ := exp_le_exp.2 (by linarith)
  have h3 := mul_le_mul_of_nonneg_right hsp hb2
  have h4 := mul_le_mul_of_nonneg_right hτ hb2
  have h5 := mul_le_mul_of_nonneg_right he hg0
  nlinarith

/-- **`lem:nlbrackets`, matrix order** (class 1): let `n = #T_n ≥ 3`, `f⁺ = f⁻e^{2C₄ρ(1+log(1+|ω|))}` with
`0 ≤ f⁺ ≤ C(1+|ω|)^{-s}`, `s > d`, both integrable; noise variance `σ² ≥ σ_lo > 0`, `s²_± = σ² ± ρ`,
`n^{-C_ρ} ≤ ρ ≤ σ²/2`; constants `C' ≥ max(8C₄(C₂+1), 8/σ_lo)`, `C₂(s-d) ≥ 2 + C_ρ` and `n ≥ 4K/(C'σ_lo)`
(`K` the tail constant). Then, with `δ = C'ρ log n`, `Σ⁺_Q = Σ[f⁺] + s²_+I ≤ e^δ(Σ[f⁻] + s²_-I) = e^δΣ⁻_Q`. -/
theorem nlbrackets_matrix {fm fp : E → ℝ} (hm : Integrable fm μ) (hp : Integrable fp μ)
    (hm0 : ∀ ω, 0 ≤ fm ω) {C s n C₂ C₄ C' ρ Cρ σ2 σlo : ℝ}
    (hfp : ∀ ω, fp ω = fm ω * exp (2 * (C₄ * ρ) * (1 + Real.log (1 + ‖ω‖))))
    (hfpC : ∀ ω, fp ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : (Module.finrank ℝ E : ℝ) < s)
    (hn : 3 ≤ (Fintype.card ι : ℝ)) (hnn : n = Fintype.card ι) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄)
    (hσlo : 0 < σlo) (hσ : σlo ≤ σ2) (hρσ : ρ ≤ σ2 / 2)
    (hρn : n ^ (-Cρ) ≤ ρ) (hC' : 8 * C₄ * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo)
    (hexp : 2 + Cρ ≤ C₂ * (s - Module.finrank ℝ E))
    (hnK : 4 * (C * Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) / (s - Module.finrank ℝ E)) /
      (C' * σlo) ≤ n) :
    (exp (C' * ρ * Real.log n) • (covMat μ B t fm + (σ2 - ρ) • (1 : Matrix ι ι ℝ)) -
      (covMat μ B t fp + (σ2 + ρ) • (1 : Matrix ι ι ℝ))).PosSemidef := by
  set dd : ℝ := (Module.finrank ℝ E : ℝ)
  set δ := C' * ρ * Real.log n
  have hn3 : 3 ≤ n := hnn ▸ hn
  have hn0 : 0 < n := by linarith
  have hρ : 0 < ρ := lt_of_lt_of_le (rpow_pos_of_pos hn0 _) hρn
  have hC'0 : 0 < C' := by
    by_contra h; push Not at h; nlinarith
  have hlogn : 1 ≤ Real.log n := by
    have : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) hn3
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := exp_one_lt_d9; norm_num at this ⊢; linarith
    linarith
  have hδ : 0 ≤ δ := by positivity
  have hp0 : ∀ ω, 0 ≤ fp ω := fun ω => by rw [hfp]; exact mul_nonneg (hm0 ω) (exp_pos _).le
  have hsm : σlo / 2 ≤ σ2 - ρ := by linarith
  -- the ratio on `|ω| ≤ n^{C₂}`
  have hratio : ∀ ω, ‖ω‖ ≤ n ^ C₂ → fp ω ≤ exp (δ / 2) * fm ω := by
    intro ω hω
    have hc := far_brackets_iii_constant hn3 hC₂ hC₄ hρ.le hC'
    rw [hfp, mul_comm (exp (δ / 2))]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hm0 ω)
    have : Real.log (1 + ‖ω‖) ≤ Real.log (1 + n ^ C₂) := Real.log_le_log (by positivity) (by linarith)
    have : 0 ≤ C₄ * ρ := mul_nonneg hC₄ hρ.le
    calc 2 * (C₄ * ρ) * (1 + Real.log (1 + ‖ω‖)) ≤ 2 * (C₄ * ρ) * (1 + Real.log (1 + n ^ C₂)) := by gcongr
      _ = 2 * C₄ * ρ * (1 + Real.log (1 + n ^ C₂)) := by ring
      _ ≤ C' * ρ * Real.log n / 2 := hc
  -- the tail
  set K := C * dd * μ.real (Metric.ball (0 : E) 1) / (s - dd)
  have htail0 := far_brackets_iii_tail μ hp hp0 hfpC hs (by linarith : (1:ℝ) ≤ n) (C₂ := C₂)
  rw [← hnn] at hn
  -- `s²_+ ≤ e^{δ/2} s²_-`
  have hsp : σ2 + ρ ≤ exp (δ / 2) * (σ2 - ρ) := by
    have h1 : 1 + δ / 2 ≤ exp (δ / 2) := by linarith [add_one_le_exp (δ / 2)]
    have h2 : 4 * ρ ≤ δ * (σ2 - ρ) := by
      have : C' * σlo * ρ ≤ C' * ρ * Real.log n * (2 * (σ2 - ρ)) := by
        have := mul_le_mul_of_nonneg_left hlogn (by positivity : (0:ℝ) ≤ C' * ρ)
        nlinarith
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ σ2 - ρ)]
  -- `τ ≤ (e^δ - e^{δ/2}) s²_-`
  have hτ : K * n ^ (1 - C₂ * (s - dd)) ≤ (exp δ - exp (δ / 2)) * (σ2 - ρ) := by
    have h1 : δ / 2 ≤ exp δ - exp (δ / 2) := exp_sub_exp_half_ge hδ
    have h3 : n ^ (1 - C₂ * (s - dd)) ≤ n ^ (-Cρ - 1) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hK0 : 0 ≤ K := by
      have hC : 0 ≤ C := by
        have := (hp0 0).trans (hfpC 0); simp at this; linarith
      have : 0 < s - dd := by linarith
      positivity
    have e : n ^ (-Cρ - 1) = n ^ (-Cρ) * n⁻¹ := by
      rw [rpow_sub hn0, rpow_one, div_eq_mul_inv]
    have hKn : K * n⁻¹ ≤ C' * σlo / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hn0]
      have : 4 * K / (C' * σlo) ≤ n := hnK
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have hnC : 0 < n ^ (-Cρ) := rpow_pos_of_pos hn0 _
    calc K * n ^ (1 - C₂ * (s - dd)) ≤ K * (n ^ (-Cρ) * n⁻¹) := by rw [← e]; gcongr
      _ = K * n⁻¹ * n ^ (-Cρ) := by ring
      _ ≤ C' * σlo / 4 * n ^ (-Cρ) := by gcongr
      _ ≤ C' * σlo / 4 * ρ := by gcongr
      _ ≤ δ / 2 * (σ2 - ρ) := by
          have : C' * ρ * 1 ≤ C' * ρ * Real.log n := by gcongr
          simp only [δ]; nlinarith
      _ ≤ (exp δ - exp (δ / 2)) * (σ2 - ρ) := by gcongr; linarith
  exact noise_bracket_form μ B t hm hp hm0 hp0 hratio (by rw [← hnn]; exact htail0) hsp hτ hδ

/-- **`lem:nlbrackets`** (class 1), all of (FR1) for one cube: `Σ⁻_Q ≤ Σ_p ≤ Σ⁺_Q` whenever
`f⁻ ≤ f_p ≤ f⁺` pointwise (`far_brackets_i_pointwise`) and `σ²_p ∈ [s²_-, s²_+]`; `Σ⁺_Q ≤ e^δΣ⁻_Q` with
`δ = C'ρ log n` (`nlbrackets_matrix`); and `|x_k(f⁺_Q) - x_k(p_Q)| = C₄ρ(1+log(1+|k|)) ≤ 3C₄ρ log n` for
`|k| ≤ n` (`δ'_n`). -/
theorem nlbrackets_FR1 {fm fp f_p : E → ℝ} (hm : Integrable fm μ) (hp : Integrable fp μ)
    (hfpl : Integrable f_p μ) (hm0 : ∀ ω, 0 ≤ fm ω) {C s n C₂ C₄ C' ρ Cρ σ2 σlo σp : ℝ}
    (hle1 : ∀ ω, fm ω ≤ f_p ω) (hle2 : ∀ ω, f_p ω ≤ fp ω) (hσp : σ2 - ρ ≤ σp ∧ σp ≤ σ2 + ρ)
    (hfp : ∀ ω, fp ω = fm ω * exp (2 * (C₄ * ρ) * (1 + Real.log (1 + ‖ω‖))))
    (hfpC : ∀ ω, fp ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : (Module.finrank ℝ E : ℝ) < s)
    (hn : 3 ≤ (Fintype.card ι : ℝ)) (hnn : n = Fintype.card ι) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄)
    (hσlo : 0 < σlo) (hσ : σlo ≤ σ2) (hρσ : ρ ≤ σ2 / 2)
    (hρn : n ^ (-Cρ) ≤ ρ) (hC' : 8 * C₄ * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo)
    (hexp : 2 + Cρ ≤ C₂ * (s - Module.finrank ℝ E))
    (hnK : 4 * (C * Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) / (s - Module.finrank ℝ E)) /
      (C' * σlo) ≤ n) :
    ((covMat μ B t f_p + σp • (1 : Matrix ι ι ℝ)) - (covMat μ B t fm + (σ2 - ρ) • 1)).PosSemidef ∧
    ((covMat μ B t fp + (σ2 + ρ) • (1 : Matrix ι ι ℝ)) - (covMat μ B t f_p + σp • 1)).PosSemidef ∧
    (exp (C' * ρ * Real.log n) • (covMat μ B t fm + (σ2 - ρ) • (1 : Matrix ι ι ℝ)) -
      (covMat μ B t fp + (σ2 + ρ) • (1 : Matrix ι ι ℝ))).PosSemidef ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ n → C₄ * ρ * (1 + Real.log (1 + r)) ≤ 3 * C₄ * ρ * Real.log n) := by
  have hρ : 0 ≤ ρ := le_trans (rpow_pos_of_pos (by linarith [hnn ▸ hn]) _).le hρn
  refine ⟨?_, ?_, nlbrackets_matrix μ B t hm hp hm0 hfp hfpC hs hn hnn hC₂ hC₄ hσlo hσ hρσ hρn hC' hC'σ
    hexp hnK, fun r hr0 hr => far_brackets_iii_deltaPrime (hnn ▸ hn) (mul_nonneg hC₄ hρ) hr0 hr⟩
  · have := posSemidef_of_noise_form_le μ B t hm hfpl 1 (σ2 - ρ) σp fun b => by
      have := gramForm_mono μ B t hm hfpl hle1 b
      have hb2 : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hσp.1 hb2]
    simpa using this
  · have := posSemidef_of_noise_form_le μ B t hfpl hp 1 σp (σ2 + ρ) fun b => by
      have := gramForm_mono μ B t hfpl hp hle2 b
      have hb2 : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hσp.2 hb2]
    simpa using this

end Noise

end GaussianLean
