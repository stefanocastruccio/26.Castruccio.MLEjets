import MLEJets.Constr2QuadLog

/-!
# The diagonal term of `lem:tv-generic` for a general weight envelope

`Constr2QuadLog` proves the Rayleigh form of the diagonal term for symbols with the logarithmic oscillation
`|g(ω) − g(k)| ≤ 2BW_k(ω)^{1/2}`, `W_k = logW k`. Its proofs only use `W_k ≥ 1`, measurability and `W_k f ∈ L¹`.
Here the same statements are proved for an arbitrary weight `Φ ≥ 1` with `Φ f ∈ L¹` in place of `W_k`
(used with `Φ = W_k(1 + ((1+|ω|)/(1+|k|))^{2α})` for symbols with polynomial growth, `prop:nlkl`).

* `abs_le_of_wEnv`, `memLp_wEnv_mul`, `memLp_pair_wEnv`;
* **`quad_close_w`**, **`quad_pCoef_w`**, **`quad_pCoef_mixed_w`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.TvClose

open MeasureTheory GaussianLean.WeightedL2 GaussianLean.Taper GaussianLean.ModelClose MLEJets.QuClose GaussianLean.R1
  MLEJets.QuCloseC

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma abs_le_of_wEnv (Φ : E → ℝ) (hΦ1 : ∀ ω, 1 ≤ Φ ω) {g : E → ℝ} {B : ℝ} (hB : 0 ≤ B) (k : E)
    (hgB : ∀ ω, |g ω - g k| ≤ 2 * B * Real.sqrt (Φ ω)) (ω : E) :
    |g ω| ≤ |g k| + 2 * B * Φ ω := by
  have h1 := hΦ1 ω
  have hs : Real.sqrt (Φ ω) ≤ Φ ω := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have := hgB ω
  have h2 : |g ω| ≤ |g ω - g k| + |g k| := by
    have := abs_add_le (g ω - g k) (g k); simpa using this
  nlinarith


/-- **`G F ∈ L²(f)`** for `|G| ≤ 2BW_k^{1/2}`, `F` bounded and `W_k f ∈ L¹`. -/
lemma memLp_wEnv_mul (Φ : E → ℝ) (hΦ1 : ∀ ω, 1 ≤ Φ ω) {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (k : E)
    (hWi : Integrable fun ω => Φ ω * f ω) {G : E → ℝ} (hGm : Measurable G) {B : ℝ}
    (hG : ∀ ω, |G ω| ≤ 2 * B * Real.sqrt (Φ ω)) {F : E → ℂ} (hFm : AEStronglyMeasurable F volume) {c : ℝ}
    (hF : ∀ ω, ‖F ω‖ ≤ c) : MemLp (fun ω => ((G ω : ℝ) : ℂ) * F ω) 2 (wμ volume f) := by
  have hm : AEStronglyMeasurable (fun ω => ((G ω : ℝ) : ℂ) * F ω) volume :=
    (Complex.measurable_ofReal.comp hGm).aestronglyMeasurable.mul hFm
  refine memLp_wμ_of_lintegral_lt_top hfm (hm.mono_ac (wμ_ac f)) ?_
  have hint : Integrable fun ω => (2 * B * c) ^ 2 * (Φ ω * f ω) := hWi.const_mul _
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hint.lintegral_lt_top
  have hW0 : 0 ≤ Φ ω := (zero_le_one.trans (hΦ1 ω))
  have hc : 0 ≤ c := (norm_nonneg _).trans (hF ω)
  have hn : ‖((G ω : ℝ) : ℂ) * F ω‖ ≤ 2 * B * c * Real.sqrt (Φ ω) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |G ω| * ‖F ω‖ ≤ 2 * B * Real.sqrt (Φ ω) * c :=
          mul_le_mul (hG ω) (hF ω) (norm_nonneg _) ((abs_nonneg _).trans (hG ω))
      _ = _ := by ring
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hf0 ω)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ‖((G ω : ℝ) : ℂ) * F ω‖ ^ 2 ≤ (2 * B * c) ^ 2 * Φ ω := by
    have h0 := norm_nonneg (((G ω : ℝ) : ℂ) * F ω)
    calc ‖((G ω : ℝ) : ℂ) * F ω‖ ^ 2 ≤ (2 * B * c * Real.sqrt (Φ ω)) ^ 2 := pow_le_pow_left₀ h0 hn 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hW0]
  calc f ω * ‖((G ω : ℝ) : ℂ) * F ω‖ ^ 2 ≤ f ω * ((2 * B * c) ^ 2 * Φ ω) :=
        mul_le_mul_of_nonneg_left h2 (hf0 ω)
    _ = _ := by ring


theorem quad_close_w (Φ : E → ℝ) (hΦ1 : ∀ ω, 1 ≤ Φ ω) {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (k : E) {g : E → ℝ} (hg : Measurable g) {B : ℝ}
    (hgB : ∀ ω, |g ω - g k| ≤ 2 * B * Real.sqrt (Φ ω)) (hWi : Integrable fun ω => Φ ω * f ω)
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
  have hGu := memLp_wEnv_mul Φ hΦ1 hf.meas (fun ω => (hf.pos ω).le) k hWi hGm hgB
    (F := fun ω => u ω - ut ω) ((hpm.const_smul P⁻¹).sub (hqm.const_smul Q⁻¹)) hdb
  have hGut := memLp_wEnv_mul Φ hΦ1 hf.meas (fun ω => (hf.pos ω).le) k hWi hGm hgB (F := ut) (hqm.const_smul Q⁻¹) hutb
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


theorem quad_pCoef_w (Φ : E → ℝ) (hΦ1 : ∀ ω, 1 ≤ Φ ω) {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {τ : Type*} [Fintype τ] (t : τ → E) (u : τ → E → ℝ) (k : E)
    {g : E → ℝ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hgB : ∀ ω, |g ω - g k| ≤ 2 * B * Real.sqrt (Φ ω)) (hWi : Integrable fun ω => Φ ω * f ω) {D : ℝ}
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
  have hD' := quad_close_w Φ hΦ1 hf hfi hχ hne k hg hgB hWi p (continuous_lprM t u _).aestronglyMeasurable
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
    have h1 := abs_le_of_wEnv Φ hΦ1 hB k hgB ω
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


lemma memLp_pair_wEnv (Φ : E → ℝ) (hΦ1 : ∀ ω, 1 ≤ Φ ω) {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) {χ : E → ℝ} (hχ : IsTaper χ)
    (k : E) (hWi : Integrable fun ω => Φ ω * f ω) {G : E → ℝ} (hGm : Measurable G) {B : ℝ}
    (hG : ∀ ω, |G ω| ≤ 2 * B * Real.sqrt (Φ ω)) {p : E → ℂ} (hpm : AEStronglyMeasurable p volume)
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
  · refine memLp_wEnv_mul Φ hΦ1 hfm hf0 k hWi hGm hG (F := fun ω => a • p ω - b • angFT (cplx χ) (ω - k))
      ((hpm.const_smul a).sub (hqm.const_smul b)) (c := |a| * c + |b| * Cq) fun ω => ?_
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hpb ω) (abs_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hqb ω) (abs_nonneg _)
  · refine memLp_wEnv_mul Φ hΦ1 hfm hf0 k hWi hGm hG (F := fun ω => b • angFT (cplx χ) (ω - k))
      (hqm.const_smul b) (c := |b| * Cq) fun ω => ?_
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hqb ω) (abs_nonneg _)


theorem quad_pCoef_mixed_w (Φ : E → ℝ) (hΦ1 : ∀ ω, 1 ≤ Φ ω) {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {τ : Type*} [Fintype τ] (t : τ → E) (u : τ → E → ℝ) (k : E)
    {g₁ g₂ : E → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) {A B : ℝ} (hA : ∀ ω, |g₁ ω| ≤ A) (hB : 0 ≤ B)
    (hgB : ∀ ω, |g₂ ω - g₂ k| ≤ 2 * B * Real.sqrt (Φ ω)) (hWi : Integrable fun ω => Φ ω * f ω)
    {D₁ D₂ : ℝ} (hD₁ : dqTV f χ (lprM t u (modul k (cplx χ))) k g₁ ≤ D₁)
    (hD₂ : dqTV f χ (lprM t u (modul k (cplx χ))) k g₂ ≤ D₂) (hp0 : pVec f χ t u k ≠ 0) :
    |(∫ ω, (g₁ ω + g₂ ω) * f ω * ‖∑ j, pCoef f χ t u k j * GaussianLean.Christoffel.wave (t j) ω‖ ^ 2) -
        (g₁ k + g₂ k)| ≤ ekC f χ (fun ω => g₁ ω + g₂ ω) k + (D₁ + D₂) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  -- the oscillation bounds
  have hosc₁ : ∀ ω, |g₁ ω - g₁ k| ≤ 2 * A * Real.sqrt (Φ ω) := fun ω => by
    have h1 : 1 ≤ Real.sqrt (Φ ω) := by
      rw [Real.le_sqrt zero_le_one (zero_le_one.trans (hΦ1 ω))]; simpa using hΦ1 ω
    have := abs_sub (g₁ ω) (g₁ k)
    nlinarith [hA ω, hA k]
  have hosc : ∀ ω, |(g₁ ω + g₂ ω) - (g₁ k + g₂ k)| ≤ 2 * (A + B) * Real.sqrt (Φ ω) := fun ω => by
    have := abs_add_le (g₁ ω - g₁ k) (g₂ ω - g₂ k)
    have e : (g₁ ω + g₂ ω) - (g₁ k + g₂ k) = (g₁ ω - g₁ k) + (g₂ ω - g₂ k) := by ring
    rw [e]; nlinarith [hosc₁ ω, hgB ω]
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (hf.pos ω).le
  obtain ⟨m1, m3⟩ := memLp_pair_wEnv Φ hΦ1 hf.meas hf0 hχ k hWi (hg₁.sub_const (g₁ k)) hosc₁
    (continuous_lprM t u (modul k (cplx χ))).aestronglyMeasurable (norm_lprM_le t u _)
    ((eLpNorm (lprM t u (modul k (cplx χ))) 2 (wμ volume f)).toReal)⁻¹
    ((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹
  obtain ⟨m2, m4⟩ := memLp_pair_wEnv Φ hΦ1 hf.meas hf0 hχ k hWi (hg₂.sub_const (g₂ k)) hgB
    (continuous_lprM t u (modul k (cplx χ))).aestronglyMeasurable (norm_lprM_le t u _)
    ((eLpNorm (lprM t u (modul k (cplx χ))) 2 (wμ volume f)).toReal)⁻¹
    ((eLpNorm (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume f)).toReal)⁻¹
  have hadd := dqTV_add_le (f := f) (χ := χ) (p := lprM t u (modul k (cplx χ))) (k := k) m1 m2 m3 m4
  refine quad_pCoef_w Φ hΦ1 hf hfi hχ hne t u k (hg₁.add hg₂) (by positivity) hosc hWi ?_ hp0
  exact hadd.trans (add_le_add hD₁ hD₂)


end MLEJets.TvClose
