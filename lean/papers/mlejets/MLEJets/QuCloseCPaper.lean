import MLEJets.QuClose
import MLEJets.TvClosePaper
import MLEJets.QuCloseTV
import GaussianLean.Tapers.GramUniform

/-!
# `lem:quclose`(c) for the test vectors (consequence for Construction 3)

For the test vectors `p_k = 𝓜(χe^{-i⟨k,·⟩})` (`lprM`), `q_k = 𝓕(χe^{-i⟨k,·⟩}) = χ̌(· - k)` in `L²(f₀)`, with
`ϵ = C₁ε^{β₀}log(e/ε)` (`log(e/ε) = 1 + log(1/ε)`), `|k| ≤ ε/h`, `ϵ ≤ 1/4`:

* `quclose_a_tv_power`, `quclose_a_tv_log`: part (a) instantiated at the test vectors (`g = χe^{-i⟨k,·⟩}`,
  `G = χ̌` with its rapid decay);
* `lem_quclose_c_power_paper`: **(c), power envelope**: `|g'| ≤ ∑_aB_aw_{γ_a}` (`γ_a ∈ [0,d/2]`) gives
  `d_k(g') ≤ C₂ϵ∑_aB_aw_{γ_a}(k)`;
* `lem_quclose_c_log_paper`: **(c), logarithmic envelope**: `|g'(ω) - g'(k)| ≤ 2BW_k(ω)^{1/2}` gives
  `d_k(g') ≤ C₂Bϵ` (`≤ Cϵm(k)` as `m(k) ≥ cB` for the logarithmic envelope).

The arithmetic linking (a) to the hypotheses of `lem:tv-close` (`Kε^{2β₀} ≤ ϵ²`, `Kε^{2β₀}f₀(k) ≤ ϵ²‖q_k‖²` via
`‖q_k‖² ≥ cf₀(k)`) and the `L²(f₀)` memberships are proved here.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

universe u

namespace MLEJets.QuCloseC

open MeasureTheory GaussianLean.WeightedL2 GaussianLean.Taper GaussianLean.ModelClose MLEJets.QuClose
  MLEJets.TvClose

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Data of the test vector at `k`: `g_k = χe^{-i⟨k,·⟩}` is a complex taper supported in `K₁`. -/
lemma tv_data {χ : E → ℝ} (hχ : IsTaper χ) {K₁ : Set E} (hχK : ∀ x, x ∉ K₁ → χ x = 0) (k : E) :
    MemLp (modul k (cplx χ)) 2 ∧ Integrable (modul k (cplx χ)) ∧ (∀ x, x ∉ K₁ → modul k (cplx χ) x = 0) ∧
      Measurable (angFT (modul k (cplx χ))) ∧ ∫ x, ‖modul k (cplx χ) x‖ ^ 2 = ∫ x, χ x ^ 2 := by
  have hg := hχ.cplx.modul k
  refine ⟨hg.smooth.continuous.memLp_of_hasCompactSupport hg.compact,
    hg.smooth.continuous.integrable_of_hasCompactSupport hg.compact, fun x hx => ?_,
    hg.continuous_angFT.measurable, ?_⟩
  · simp [modul, cplx, hχK x hx]
  · congr 1; ext x; rw [norm_modul]; simp [cplx, Complex.norm_real, sq_abs]

/-- Part (a), power weights, at the test vectors. -/
theorem quclose_a_tv_power (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) {γ b cf Cf M : ℝ} (hγ : 0 ≤ γ)
    (hb : (d : ℝ) < 2 * b) (hbm : 2 * b + 2 * γ < 2 * m + 2) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hMs : 2 * b + 2 * γ ≤ M) (hMd : (d : ℝ) < M) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h → ∀ {ε : ℝ}, h ≤ ε →
      ε ≤ 1 / 2 → ∀ {k : E}, ‖k‖ ≤ ε / h →
      ∀ {f : E → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ f ω) →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
        ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) *
            ‖lprM t u (modul k (cplx χ)) ω - angFT (cplx χ) (ω - k)‖ₑ ^ 2 ≤
          ENNReal.ofReal (K * ε ^ (2 * b) * ((1 + ‖k‖) ^ (-(2 * γ)) * f k)) := by
  have hfr : (Module.finrank ℝ E : ℝ) = d := by simp
  obtain ⟨CG, hCG, hdec⟩ := hχ.cplx.decay M
  obtain ⟨K, hK, hA⟩ := lem_quclose_a_power.{u} (V := E) CW m (γ := γ) (b := b) (cf := cf) (Cf := Cf)
    (Ng := ∫ x, χ x ^ 2) (CG := CG) (M := M) hγ (by rw [hfr]; exact hb) hbm hcf hCf
    (integral_nonneg fun x => sq_nonneg _) hMs (by rw [hfr]; exact hMd)
  refine ⟨K, hK, fun t u K₁ h κ hW hK₁ hχK hh ε hhε hε k hk f hfm hfl hfu => ?_⟩
  obtain ⟨h2, hi, hs, hm, hN⟩ := tv_data hχ hχK k
  have := hA t u K₁ h κ hW hK₁ hh hhε hε hk (modul k (cplx χ)) h2 hi hs hm hN.le hdec
    (fun ω => angFT_modul _ _ _) hfm hfl hfu
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) this
  rw [angFT_modul]

/-- Part (a), logarithmic weight `W_k`, at the test vectors. -/
theorem quclose_a_tv_log (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) {b cf Cf M : ℝ}
    (hb : (d : ℝ) < 2 * b) (hbm : 2 * b < 2 * m + 2) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hMs : 2 * b + 1 ≤ M) (hMd : (d : ℝ) < M) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h → ∀ {ε : ℝ}, h ≤ ε →
      ε ≤ 1 / 2 → ∀ {k : E}, ‖k‖ ≤ ε / h →
      ∀ {f : E → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ f ω) →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
        ∫⁻ ω, ENNReal.ofReal (logW k ω * f ω) *
            ‖lprM t u (modul k (cplx χ)) ω - angFT (cplx χ) (ω - k)‖ₑ ^ 2 ≤
          ENNReal.ofReal (K * ε ^ (2 * b) * (1 + Real.log (1 / ε)) ^ 2 * f k) := by
  have hfr : (Module.finrank ℝ E : ℝ) = d := by simp
  obtain ⟨CG, hCG, hdec⟩ := hχ.cplx.decay M
  obtain ⟨K, hK, hA⟩ := lem_quclose_a_log.{u} (V := E) CW m (b := b) (cf := cf) (Cf := Cf)
    (Ng := ∫ x, χ x ^ 2) (CG := CG) (M := M) (by rw [hfr]; exact hb) hbm hcf hCf
    (integral_nonneg fun x => sq_nonneg _) hMs (by rw [hfr]; exact hMd)
  refine ⟨K, hK, fun t u K₁ h κ hW hK₁ hχK hh ε hhε hε k hk f hfm hfl hfu => ?_⟩
  obtain ⟨h2, hi, hs, hm, hN⟩ := tv_data hχ hχK k
  have := hA t u K₁ h κ hW hK₁ hh hhε hε hk (modul k (cplx χ)) h2 hi hs hm hN.le hdec
    (fun ω => angFT_modul _ _ _) hfm hfl hfu
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) this
  rw [angFT_modul]

/-- **`lem:quclose`(c), power envelope**: with `ϵ = C₁ε^{β₀}log(e/ε) ≤ 1/4`, every power envelope
`|g'| ≤ ∑_aB_aw_{γ_a}` (`γ_a ∈ [0, d/2]`) has `d_k(g') ≤ C₂ϵ∑_aB_aw_{γ_a}(k)` for `|k| ≤ ε/h`. -/
theorem lem_quclose_c_power_paper (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    {f₀ : E → ℝ} {Cr Mr : ℝ} (hf : DensityRatio f₀ Cr Mr) (hfi : Integrable f₀) {β₀ cf Cf M : ℝ}
    (hb : (d : ℝ) < 2 * β₀) (hbm : 2 * β₀ + d < 2 * m + 2) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hMs : 2 * β₀ + d ≤ M) (hfl : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f₀ ω)
    (hfu : ∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀)))
    {ι' : Type*} (s : Finset ι') (γ : ι' → ℝ) (hγ : ∀ a ∈ s, 0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h → ∀ {ε : ℝ}, h ≤ ε →
      ε ≤ 1 / 2 → C₁ * ε ^ β₀ * (1 + Real.log (1 / ε)) ≤ 1 / 4 → ∀ (k : E), ‖k‖ ≤ ε / h →
      ∀ (Bw : ι' → ℝ) {g : E → ℝ}, (∀ a ∈ s, 0 ≤ Bw a) → Measurable g →
      (∀ ω, |g ω| ≤ ∑ a ∈ s, Bw a * (1 + ‖ω‖) ^ (-γ a)) →
      let p : E → ℂ := lprM t u (modul k (cplx χ))
      let q : E → ℂ := fun ω => angFT (cplx χ) (ω - k)
      let ν := wμ volume f₀
      let P := (eLpNorm p 2 ν).toReal
      let Q := (eLpNorm q 2 ν).toReal
      (eLpNorm (fun ω => (g ω - g k) • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal +
          (eLpNorm (fun ω => (g ω - g k) • (Q⁻¹ • q ω)) 2 ν).toReal *
            (eLpNorm (fun ω => P⁻¹ • p ω - Q⁻¹ • q ω) 2 ν).toReal ≤
        C₂ * (C₁ * ε ^ β₀ * (1 + Real.log (1 / ε))) * ∑ a ∈ s, Bw a * (1 + ‖k‖) ^ (-γ a) := by
  obtain ⟨c, hc, hlow⟩ := qnorm_sq_ge hf hfi hχ hne
  have hM : (d : ℝ) < M := by linarith
  obtain ⟨K0, hK0, hA0⟩ := quclose_a_tv_power.{u} CW m hχ (γ := 0) (b := β₀) le_rfl hb
    (by have : (0 : ℝ) ≤ d := by positivity
        linarith) hcf hCf (by have : (0 : ℝ) ≤ d := by positivity
                              linarith) hM
  have hex : ∀ a, ∃ Ka : ℝ, 0 ≤ Ka ∧ (0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2 →
      ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h → ∀ {ε : ℝ}, h ≤ ε →
      ε ≤ 1 / 2 → ∀ {k : E}, ‖k‖ ≤ ε / h →
      ∀ {f : E → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f ω) →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) →
        ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ a)) * f ω) *
            ‖lprM t u (modul k (cplx χ)) ω - angFT (cplx χ) (ω - k)‖ₑ ^ 2 ≤
          ENNReal.ofReal (Ka * ε ^ (2 * β₀) * ((1 + ‖k‖) ^ (-(2 * γ a)) * f k))) := by
    intro a
    by_cases ha : 0 ≤ γ a ∧ γ a ≤ (d : ℝ) / 2
    · obtain ⟨Ka, hKa, hAa⟩ := quclose_a_tv_power.{u} CW m hχ (γ := γ a) (b := β₀) (cf := cf) (Cf := Cf) (M := M)
        ha.1 hb (by linarith [ha.2]) hcf hCf (by linarith [ha.2]) hM
      exact ⟨Ka, hKa, fun _ => hAa⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' ha⟩
  choose Kf hKf hAf using hex
  set Ks := ∑ a ∈ s, Kf a
  have hKs : 0 ≤ Ks := Finset.sum_nonneg fun a _ => hKf a
  have hKa : ∀ a ∈ s, Kf a ≤ Ks := fun a ha => Finset.single_le_sum (f := Kf) (fun a _ => hKf a) ha
  set C₁ := Real.sqrt (K0 / c + Ks)
  have hC₁sq : C₁ ^ 2 = K0 / c + Ks := Real.sq_sqrt (by positivity)
  obtain ⟨C₂, hC₂, hTV⟩ := tv_close_a_power_paper hf hfi hχ hne s γ fun a ha => (hγ a ha).1
  refine ⟨C₁, C₂, Real.sqrt_nonneg _, hC₂, fun t u K₁ h κ hW hK₁ hχK hh ε hhε hε hϵ k hk Bw g hB hg hgB => ?_⟩
  intro p q ν P Q
  have hε0 : 0 < ε := hh.trans_le hhε
  set ϵ := C₁ * ε ^ β₀ * (1 + Real.log (1 / ε))
  have hϵ0 : 0 ≤ ϵ := by
    have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    positivity
  have hQ : 0 < Q := taper_qnorm_pos hf hfi hχ hne k
  have hlowk : c * f₀ k ≤ Q ^ 2 := hlow k
  have hfk := (hf.pos k).le
  have hp : MemLp p 2 ν := memLp_p hfi χ t u k
  -- the unweighted closeness `‖p - q‖ ≤ ϵQ`
  have ha1 : ∫⁻ ω, ENNReal.ofReal (f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((ϵ * Q) ^ 2) := by
    have h0 := hA0 t u K₁ h κ hW hK₁ hχK hh hhε hε hk hf.meas hfl hfu
    simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul] at h0
    refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : K0 * ε ^ (2 * β₀) * f₀ k ≤ K0 / c * ε ^ (2 * β₀) * Q ^ 2 := by
      have : f₀ k ≤ Q ^ 2 / c := by rw [le_div_iff₀ hc]; linarith
      calc K0 * ε ^ (2 * β₀) * f₀ k ≤ K0 * ε ^ (2 * β₀) * (Q ^ 2 / c) := by gcongr
        _ = _ := by ring
    have e2 := eps_sq_ge (K := K0 / c) (C₁ := C₁) (b := β₀) (by positivity) (by rw [hC₁sq]; linarith) hε0
      (by linarith)
    rw [mul_pow]
    nlinarith [sq_nonneg Q]
  have haW : ∀ a ∈ s, ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ a)) * f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (ϵ ^ 2 * (1 + ‖k‖) ^ (-(2 * γ a)) * f₀ k) := by
    intro a ha
    refine (hAf a (hγ a ha) t u K₁ h κ hW hK₁ hχK hh hhε hε hk hf.meas hfl hfu).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have e2 := eps_sq_ge (K := Kf a) (C₁ := C₁) (b := β₀) (hKf a)
      (by rw [hC₁sq]; have := hKa a ha; have : 0 ≤ K0 / c := by positivity
          linarith) hε0 (by linarith)
    have hw : 0 ≤ (1 + ‖k‖) ^ (-(2 * γ a)) * f₀ k := by positivity
    have := mul_le_mul_of_nonneg_right e2 hw
    simp only [ϵ]; nlinarith
  exact hTV k Bw hB hϵ0 hϵ hg hgB p hp ha1 haW

/-- **`lem:quclose`(c), logarithmic envelope** (weight `W_k`): with `ϵ = C₁ε^{β₀}log(e/ε) ≤ 1/4`, if
`|g'(ω) - g'(k)| ≤ 2BW_k(ω)^{1/2}` then `d_k(g') ≤ C₂Bϵ` for `|k| ≤ ε/h`. -/
theorem lem_quclose_c_log_paper (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    {f₀ : E → ℝ} {Cr Mr : ℝ} (hf : DensityRatio f₀ Cr Mr) (hfi : Integrable f₀) {β₀ cf Cf M : ℝ}
    (hb : (d : ℝ) < 2 * β₀) (hbm : 2 * β₀ < 2 * m + 2) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hMs : 2 * β₀ + 1 ≤ M) (hMd : (d : ℝ) < M) (hfl : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f₀ ω)
    (hfu : ∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h → ∀ {ε : ℝ}, h ≤ ε →
      ε ≤ 1 / 2 → C₁ * ε ^ β₀ * (1 + Real.log (1 / ε)) ≤ 1 / 4 → ∀ (k : E), ‖k‖ ≤ ε / h →
      ∀ {B : ℝ} {g : E → ℝ}, 0 ≤ B → Measurable g → (∀ ω, |g ω - g k| ≤ 2 * B * Real.sqrt (logW k ω)) →
      let p : E → ℂ := lprM t u (modul k (cplx χ))
      let q : E → ℂ := fun ω => angFT (cplx χ) (ω - k)
      let ν := wμ volume f₀
      let P := (eLpNorm p 2 ν).toReal
      let Q := (eLpNorm q 2 ν).toReal
      (eLpNorm (fun ω => (g ω - g k) • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal +
          (eLpNorm (fun ω => (g ω - g k) • (Q⁻¹ • q ω)) 2 ν).toReal *
            (eLpNorm (fun ω => P⁻¹ • p ω - Q⁻¹ • q ω) 2 ν).toReal ≤
        C₂ * B * (C₁ * ε ^ β₀ * (1 + Real.log (1 / ε))) := by
  obtain ⟨c, hc, hlow⟩ := qnorm_sq_ge hf hfi hχ hne
  obtain ⟨K0, hK0, hA0⟩ := quclose_a_tv_power.{u} CW m hχ (γ := 0) (b := β₀) (cf := cf) (Cf := Cf) (M := M)
    le_rfl hb (by linarith) hcf hCf (by linarith) hMd
  obtain ⟨KL, hKL, hAL⟩ := quclose_a_tv_log.{u} CW m hχ (b := β₀) (cf := cf) (Cf := Cf) (M := M) hb hbm hcf hCf
    hMs hMd
  set C₁ := Real.sqrt (K0 / c + KL / c)
  have hC₁sq : C₁ ^ 2 = K0 / c + KL / c := Real.sq_sqrt (by positivity)
  obtain ⟨C2, hC2, hTV⟩ := MLEJets.Partials.tv_close_b_taper hf hfi hχ hne
  refine ⟨C₁, 2 * (4 / 3 * (1 + C2) + 6 + 3 * C2), Real.sqrt_nonneg _, by positivity,
    fun t u K₁ h κ hW hK₁ hχK hh ε hhε hε hϵ k hk B g hB hg hgB => ?_⟩
  intro p q ν P Q
  have hε0 : 0 < ε := hh.trans_le hhε
  set ϵ := C₁ * ε ^ β₀ * (1 + Real.log (1 / ε))
  have hl0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hϵ0 : 0 ≤ ϵ := by positivity
  have hQ : 0 < Q := taper_qnorm_pos hf hfi hχ hne k
  have hlowk : c * f₀ k ≤ Q ^ 2 := hlow k
  have hfk := (hf.pos k).le
  have hfQ : f₀ k ≤ Q ^ 2 / c := by rw [le_div_iff₀ hc]; linarith
  have hp : MemLp p 2 ν := memLp_p hfi χ t u k
  have ha1 : ∫⁻ ω, ENNReal.ofReal (f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((ϵ * Q) ^ 2) := by
    have h0 := hA0 t u K₁ h κ hW hK₁ hχK hh hhε hε hk hf.meas hfl hfu
    simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul] at h0
    refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : K0 * ε ^ (2 * β₀) * f₀ k ≤ K0 / c * ε ^ (2 * β₀) * Q ^ 2 := by
      calc K0 * ε ^ (2 * β₀) * f₀ k ≤ K0 * ε ^ (2 * β₀) * (Q ^ 2 / c) := by gcongr
        _ = _ := by ring
    have e2 := eps_sq_ge (K := K0 / c) (C₁ := C₁) (b := β₀) (by positivity)
      (by rw [hC₁sq]; have : 0 ≤ KL / c := by positivity
          linarith) hε0 (by linarith)
    rw [mul_pow]
    nlinarith [sq_nonneg Q]
  have haW : ∫⁻ ω, ENNReal.ofReal (logW k ω * f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((ϵ * Q) ^ 2) := by
    refine (hAL t u K₁ h κ hW hK₁ hχK hh hhε hε hk hf.meas hfl hfu).trans (ENNReal.ofReal_le_ofReal ?_)
    have he : ε ^ (2 * β₀) = (ε ^ β₀) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; ring_nf
    have hKLc : KL / c ≤ C₁ ^ 2 := by rw [hC₁sq]; have : 0 ≤ K0 / c := by positivity
                                      linarith
    have hX : 0 ≤ ε ^ (2 * β₀) * (1 + Real.log (1 / ε)) ^ 2 := by positivity
    calc KL * ε ^ (2 * β₀) * (1 + Real.log (1 / ε)) ^ 2 * f₀ k
        ≤ KL * ε ^ (2 * β₀) * (1 + Real.log (1 / ε)) ^ 2 * (Q ^ 2 / c) := by gcongr
      _ = KL / c * (ε ^ (2 * β₀) * (1 + Real.log (1 / ε)) ^ 2) * Q ^ 2 := by ring
      _ ≤ C₁ ^ 2 * (ε ^ (2 * β₀) * (1 + Real.log (1 / ε)) ^ 2) * Q ^ 2 := by gcongr
      _ = (ϵ * Q) ^ 2 := by simp only [ϵ]; rw [he]; ring
  -- `W_k^{1/2} p ∈ L²(f₀)`
  have hWm : Measurable fun ω : E => 1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by fun_prop
  have hq := memLp_q hfi hχ k
  have hWq : MemLp (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • q ω) 2 ν := by
    obtain ⟨C2', -, h4⟩ := taper_weighted_log_le hf hfi hχ hne
    refine memLp_wμ_of_lintegral_lt_top hf.meas (hWm.aestronglyMeasurable.smul hq.aestronglyMeasurable) ?_
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt (h4 k) ENNReal.ofReal_lt_top)
    refine lintegral_congr fun ω => ?_
    have h0 : 0 ≤ 1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by positivity
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal h0, ← ENNReal.ofReal_pow h0, ← mul_assoc,
      ← ENNReal.ofReal_mul (hf.pos ω).le, mul_comm (f₀ ω)]
  have hWpq : MemLp (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • (p ω - q ω)) 2 ν := by
    refine memLp_wμ_of_lintegral_lt_top hf.meas (hWm.aestronglyMeasurable.smul (hp.sub hq).aestronglyMeasurable) ?_
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) (lt_of_le_of_lt haW ENNReal.ofReal_lt_top)
    have h0 : 0 ≤ 1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by positivity
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal h0, ← ENNReal.ofReal_pow h0, ← mul_assoc,
      ← ENNReal.ofReal_mul (hf.pos ω).le, mul_comm (f₀ ω)]
    rfl
  have hWp : MemLp (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • p ω) 2 ν := by
    have e : (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • p ω) =
        (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • (p ω - q ω)) +
          (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • q ω) := by
      ext ω; simp [smul_sub]
    rw [e]; exact hWpq.add hWq
  have := hTV k hB hϵ0 hϵ hg hgB p hp hWp ha1 haW
  refine this.trans (le_of_eq ?_)
  ring

/-- **`lem:quclose`(c), `ε_U ≤ Cϵ`**: in `L²(f₀)` (`pVec`, `qVec`), for every finite set `S` of lattice indices with
`|k| ≤ ε/h` and `ϵ = C₁ε^{β₀}log(e/ε) ≤ 1/4`, `‖∑_k c_k(u_k - ũ_k)‖ ≤ C₃ϵ|c|`; `C₃ = 2(1 + γ^{1/2})` with `γ` the
uniform bound on the model Gram matrix (`norm_sum_nrmz_qVec_le`). The closeness `‖p_k - q_k‖² ≤ ϵ²cf₀(k)` comes from
(a) with `W = 1`, the Gram condition from (b) (`lem_quclose_b_tv`). -/
theorem lem_quclose_c_epsU_paper (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 L)
    {f₀ : E → ℝ} {Cr Mr : ℝ} (hf : DensityRatio f₀ Cr Mr) (hfi : Integrable f₀) {β₀ cf Cf M : ℝ}
    (hb : (d : ℝ) < 2 * β₀) (hbm : 2 * β₀ < 2 * m + 2) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hMs : 2 * β₀ + d ≤ M) (hfl : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β₀)) ≤ f₀ ω)
    (hfu : ∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β₀))) :
    ∃ C₁ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₃ ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h → ∀ {ε : ℝ}, h ≤ ε →
      ε ≤ 1 / 2 → C₁ * ε ^ β₀ * (1 + Real.log (1 / ε)) ≤ 1 / 4 →
      ∀ (S : Finset (Fin d → ℤ)), (∀ n ∈ S, ‖lat L n‖ ≤ ε / h) → ∀ c : ↥S → ℂ,
      ‖∑ k : ↥S, c k • (GaussianLean.ModelClose.nrmz ℂ (pVec f₀ χ t u (lat L k.1)) -
          GaussianLean.ModelClose.nrmz ℂ (qVec f₀ χ (lat L k.1)))‖ ≤
        C₃ * (C₁ * ε ^ β₀ * (1 + Real.log (1 / ε))) * GaussianLean.ModelClose.l2 c := by
  obtain ⟨c₀, hc₀, hlow⟩ := qnorm_ge hf hχ.cplx (cplx_ne hne)
  have hM : (d : ℝ) < M := by linarith
  have hd0 : (0 : ℝ) ≤ d := by positivity
  obtain ⟨K0, hK0, hA0⟩ := quclose_a_tv_power.{u} CW m hχ (γ := 0) (b := β₀) (cf := cf) (Cf := Cf) (M := M)
    le_rfl hb (by linarith) hcf hCf (by linarith) hM
  obtain ⟨Kb, hKb, hB⟩ := lem_quclose_b_tv.{u} CW m hχ hne a0 hL h1 hsupp (Cr := Cr) (Mr := Mr) (b := β₀)
    (cf := cf) (Cf := Cf) (M := M) (lt_of_lt_of_le one_pos hf.one_le_Cf) hb hbm hcf hCf hMs hM
  obtain ⟨γ, hγ, hG⟩ := GaussianLean.TaperGrid.norm_sum_nrmz_qVec_le hf hfi hχ hne hL
  set C₁ := Real.sqrt (K0 / c₀ + Kb)
  have hC₁sq : C₁ ^ 2 = K0 / c₀ + Kb := Real.sq_sqrt (by positivity)
  refine ⟨C₁, 2 * (1 + Real.sqrt γ), Real.sqrt_nonneg _, by positivity,
    fun t u K₁ h κ hW hK₁ hχK hh ε hhε hε hϵ S hS c => ?_⟩
  have hε0 : 0 < ε := hh.trans_le hhε
  set ϵ := C₁ * ε ^ β₀ * (1 + Real.log (1 / ε))
  have hl0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hϵ0 : 0 ≤ ϵ := by positivity
  set P : ↥S → Lp ℂ 2 (wμ volume f₀) := fun k => pVec f₀ χ t u (lat L k.1)
  set Q : ↥S → Lp ℂ 2 (wμ volume f₀) := fun k => qVec f₀ χ (lat L k.1)
  have hnQ : ∀ k : ↥S, ‖Q k‖ = Real.sqrt (qnorm f₀ (angFT (cplx χ)) (lat L k.1)) := fun k =>
    GaussianLean.TaperGrid.norm_qVec hf hfi hχ _
  have hqpos : ∀ k : ↥S, 0 < qnorm f₀ (angFT (cplx χ)) (lat L k.1) := fun k =>
    lt_of_lt_of_le (mul_pos hc₀ (hf.pos _)) (hlow _)
  have hQ : ∀ k, Q k ≠ 0 := fun k => by
    rw [← norm_pos_iff, hnQ k]; exact Real.sqrt_pos.2 (hqpos k)
  have hq : ∀ k : ↥S, c₀ * f₀ (lat L k.1) ≤ ‖Q k‖ ^ 2 := fun k => by
    rw [hnQ k, Real.sq_sqrt (hqpos k).le]; exact hlow _
  have ha : ∀ k : ↥S, ‖P k - Q k‖ ^ 2 ≤ ϵ ^ 2 * (c₀ * f₀ (lat L k.1)) := by
    intro k
    have hk : ‖lat L k.1‖ ≤ ε / h := hS k.1 k.2
    have h0 := hA0 t u K₁ h κ hW hK₁ hχK hh hhε hε hk hf.meas hfl hfu
    simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul] at h0
    have hrep : ⇑(P k - Q k) =ᵐ[wμ volume f₀] fun ω =>
        lprM t u (modul (lat L k.1) (cplx χ)) ω - angFT (cplx χ) (ω - lat L k.1) := by
      filter_upwards [Lp.coeFn_sub (P k) (Q k), coeFn_vec (memLp_p hfi χ t u (lat L k.1)),
        coeFn_vec (memLp_q hfi hχ (lat L k.1))] with ω h1 h2 h3
      rw [h1, Pi.sub_apply]
      simp only [P, Q, pVec, qVec] at h2 h3 ⊢
      rw [h2, h3]
    have hn := ofReal_norm_sq hf.meas (P k - Q k) hrep
    have hfk := (hf.pos (lat L k.1)).le
    have e2 := eps_sq_ge (K := K0 / c₀) (C₁ := C₁) (b := β₀) (by positivity) (by rw [hC₁sq]; linarith) hε0
      (by linarith)
    have hle : ENNReal.ofReal (‖P k - Q k‖ ^ 2) ≤ ENNReal.ofReal (ϵ ^ 2 * (c₀ * f₀ (lat L k.1))) := by
      rw [hn]
      refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
      have : K0 * ε ^ (2 * β₀) = K0 / c₀ * ε ^ (2 * β₀) * c₀ := by field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_right e2 (mul_nonneg hc₀.le hfk)
      nlinarith
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  -- the Gram condition from (b)
  have hgram : ∀ c : ↥S → ℂ, ‖∑ k, c k • (((‖Q k‖ : ℂ))⁻¹ • (P k - Q k))‖ ≤ ϵ * GaussianLean.ModelClose.l2 c := by
    intro c
    set c' : (Fin d → ℤ) → ℂ := fun n => if hn : n ∈ S then c ⟨n, hn⟩ else 0
    have hb' := hB t u K₁ h κ hW hK₁ hχK hh hhε hε S hS c' hf hfl hfu
    have hn := ofReal_norm_sq_sum_pq hf.meas hfi hχ t u (fun k : ↥S => lat L k.1)
      (fun k => ((‖Q k‖ : ℂ))⁻¹) c
    have hfun : (fun ω => ∑ n ∈ S, tvCoef f₀ χ L c' n * (lprM t u (modul (lat L n) (cplx χ)) ω -
        angFT (modul (lat L n) (cplx χ)) ω)) = fun ω => ∑ i : ↥S, c i * ((‖Q i‖ : ℂ))⁻¹ *
          (lprM t u (modul (lat L i.1) (cplx χ)) ω - angFT (modul (lat L i.1) (cplx χ)) ω) := by
      funext ω
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [tvCoef, c', dite_eq_left i.2, hnQ i, div_eq_mul_inv]
    have e2 : ∑ n ∈ S, ‖c' n‖ ^ 2 = ∑ k : ↥S, ‖c k‖ ^ 2 := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c', dite_eq_left k.2]
    have hl2 : GaussianLean.ModelClose.l2 c ^ 2 = ∑ k : ↥S, ‖c k‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hKbC : Kb ≤ C₁ ^ 2 := by
      rw [hC₁sq]; have : 0 ≤ K0 / c₀ := by positivity
      linarith
    have e3 := eps_sq_ge (K := Kb) (C₁ := C₁) (b := β₀) hKb hKbC hε0 (by linarith)
    have hle : ENNReal.ofReal (‖∑ k, c k • (((‖Q k‖ : ℂ))⁻¹ • (P k - Q k))‖ ^ 2) ≤
        ENNReal.ofReal ((ϵ * GaussianLean.ModelClose.l2 c) ^ 2) := by
      rw [hn]
      refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hb'.trans (ENNReal.ofReal_le_ofReal ?_))
      · rw [← congrFun hfun ω]
      · rw [e2, mul_pow, hl2]
        have : 0 ≤ ∑ k : ↥S, ‖c k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact mul_le_mul_of_nonneg_right e3 this
    have hsq := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
    have hl0 : 0 ≤ GaussianLean.ModelClose.l2 c := Real.sqrt_nonneg _
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hGt : ∀ c : ↥S → ℂ, ‖∑ k, c k • GaussianLean.ModelClose.nrmz ℂ (Q k)‖ ≤
      Real.sqrt γ * GaussianLean.ModelClose.l2 c := by
    intro c
    set c' : (Fin d → ℤ) → ℂ := fun n => if hn : n ∈ S then c ⟨n, hn⟩ else 0
    have := hG S c'
    have e1 : ∑ k ∈ S, c' k • GaussianLean.ModelClose.nrmz ℂ (qVec f₀ χ (lat L k)) =
        ∑ k : ↥S, c k • GaussianLean.ModelClose.nrmz ℂ (Q k) := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c', dite_eq_left k.2, Q]
    have e2 : ∑ n ∈ S, ‖c' n‖ ^ 2 = ∑ k : ↥S, ‖c k‖ ^ 2 := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c', dite_eq_left k.2]
    rw [e1, e2] at this
    exact this
  exact lem_quclose_c_epsU (𝕜 := ℂ) hQ hϵ0 hϵ ha hq hgram hγ hGt c

/-- **`lem:quclose`(a) at the test vectors, power weights, uniformly in `b ∈ [b_-, b_+]`** (and in the densities with
the same constants). -/
theorem quclose_a_tv_power_unif (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) {γ bm bp cf Cf M : ℝ} (hγ : 0 ≤ γ)
    (hb : (d : ℝ) < 2 * bm) (hbm : 2 * bp + 2 * γ < 2 * m + 2) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hMs : 2 * bp + 2 * γ ≤ M) (hMd : (d : ℝ) < M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, bm ≤ b → b ≤ bp →
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h → ∀ {ε : ℝ}, h ≤ ε →
      ε ≤ 1 / 2 → ∀ {k : E}, ‖k‖ ≤ ε / h →
      ∀ {f : E → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ f ω) →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
        ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) *
            ‖lprM t u (modul k (cplx χ)) ω - angFT (cplx χ) (ω - k)‖ₑ ^ 2 ≤
          ENNReal.ofReal (K * ε ^ (2 * b) * ((1 + ‖k‖) ^ (-(2 * γ)) * f k)) := by
  have hfr : (Module.finrank ℝ E : ℝ) = d := by simp
  obtain ⟨CG, hCG, hdec⟩ := hχ.cplx.decay M
  obtain ⟨K, hK, hA⟩ := lem_quclose_a_power_unif.{u} (V := E) CW m (γ := γ) (bm := bm) (bp := bp) (cf := cf)
    (Cf := Cf) (Ng := ∫ x, χ x ^ 2) (CG := CG) (M := M) hγ (by rw [hfr]; exact hb) hbm hcf hCf
    (integral_nonneg fun x => sq_nonneg _) hMs (by rw [hfr]; exact hMd)
  refine ⟨K, hK, fun b hb1 hb2 => ?_⟩
  intro ι _ t u K₁ h κ hW hK₁ hχK hh ε hhε hε k hk f hfm hfl hfu
  obtain ⟨h2, hi, hs, hm, hN⟩ := tv_data hχ hχK k
  have := hA b hb1 hb2 t u K₁ h κ hW hK₁ hh hhε hε hk (modul k (cplx χ)) h2 hi hs hm hN.le hdec
    (fun ω => angFT_modul _ _ _) hfm hfl hfu
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) this
  rw [angFT_modul]

/-- **`lem:quclose`(a) at the test vectors, logarithmic weight, uniformly in `b ∈ [b_-, b_+]`**. -/
theorem quclose_a_tv_log_unif (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) {bm bp cf Cf M : ℝ}
    (hb : (d : ℝ) < 2 * bm) (hbm : 2 * bp < 2 * m + 2) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hMs : 2 * bp + 1 ≤ M) (hMd : (d : ℝ) < M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, bm ≤ b → b ≤ bp →
    ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → (∀ x, x ∉ K₁ → χ x = 0) → 0 < h → ∀ {ε : ℝ}, h ≤ ε →
      ε ≤ 1 / 2 → ∀ {k : E}, ‖k‖ ≤ ε / h →
      ∀ {f : E → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * b)) ≤ f ω) →
      (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * b))) →
        ∫⁻ ω, ENNReal.ofReal (logW k ω * f ω) *
            ‖lprM t u (modul k (cplx χ)) ω - angFT (cplx χ) (ω - k)‖ₑ ^ 2 ≤
          ENNReal.ofReal (K * ε ^ (2 * b) * (1 + Real.log (1 / ε)) ^ 2 * f k) := by
  have hfr : (Module.finrank ℝ E : ℝ) = d := by simp
  obtain ⟨CG, hCG, hdec⟩ := hχ.cplx.decay M
  obtain ⟨K, hK, hA⟩ := lem_quclose_a_log_unif.{u} (V := E) CW m (bm := bm) (bp := bp) (cf := cf) (Cf := Cf)
    (Ng := ∫ x, χ x ^ 2) (CG := CG) (M := M) (by rw [hfr]; exact hb) hbm hcf hCf
    (integral_nonneg fun x => sq_nonneg _) hMs (by rw [hfr]; exact hMd)
  refine ⟨K, hK, fun b hb1 hb2 => ?_⟩
  intro ι _ t u K₁ h κ hW hK₁ hχK hh ε hhε hε k hk f hfm hfl hfu
  obtain ⟨h2, hi, hs, hm, hN⟩ := tv_data hχ hχK k
  have := hA b hb1 hb2 t u K₁ h κ hW hK₁ hh hhε hε hk (modul k (cplx χ)) h2 hi hs hm hN.le hdec
    (fun ω => angFT_modul _ _ _) hfm hfl hfu
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) this
  rw [angFT_modul]

/-- The logarithmic envelope gives the hypothesis of `lem_quclose_c_log_paper`: if
`|g'(ω) - 2β log(K/(1+|ω|))| ≤ B` and `|β| ≤ B`, then `|g'(ω) - g'(k)| ≤ 2BW_k(ω)^{1/2}`. -/
lemma log_envelope_osc {g : E → ℝ} {β B Kc : ℝ} (hK : 0 < Kc) (hβ : |β| ≤ B)
    (hg : ∀ ω, |g ω - 2 * β * Real.log (Kc / (1 + ‖ω‖))| ≤ B) (k ω : E) :
    |g ω - g k| ≤ 2 * B * Real.sqrt (logW k ω) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hβ
  have hsq : Real.sqrt (logW k ω) = 1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by
    unfold logW; rw [Real.sqrt_sq (by positivity)]
  rw [hsq]
  have hω : 0 < 1 + ‖ω‖ := by positivity
  have hk : 0 < 1 + ‖k‖ := by positivity
  have e : Real.log (Kc / (1 + ‖ω‖)) - Real.log (Kc / (1 + ‖k‖)) = -Real.log ((1 + ‖ω‖) / (1 + ‖k‖)) := by
    rw [Real.log_div hK.ne' hω.ne', Real.log_div hK.ne' hk.ne', Real.log_div hω.ne' hk.ne']; ring
  have h1 := hg ω
  have h2 := hg k
  have h3 : |2 * β * (Real.log (Kc / (1 + ‖ω‖)) - Real.log (Kc / (1 + ‖k‖)))| ≤
      2 * B * |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by
    rw [e, abs_mul, abs_mul, abs_neg, abs_two]
    gcongr
  calc |g ω - g k| = |(g ω - 2 * β * Real.log (Kc / (1 + ‖ω‖))) - (g k - 2 * β * Real.log (Kc / (1 + ‖k‖))) +
        2 * β * (Real.log (Kc / (1 + ‖ω‖)) - Real.log (Kc / (1 + ‖k‖)))| := by ring_nf
    _ ≤ |g ω - 2 * β * Real.log (Kc / (1 + ‖ω‖))| + |g k - 2 * β * Real.log (Kc / (1 + ‖k‖))| +
        |2 * β * (Real.log (Kc / (1 + ‖ω‖)) - Real.log (Kc / (1 + ‖k‖)))| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ B + B + 2 * B * |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by linarith
    _ = 2 * B * (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) := by ring

end MLEJets.QuCloseC
