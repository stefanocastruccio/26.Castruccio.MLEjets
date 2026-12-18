import MLEJets.QuCloseC
import GaussianLean.Tapers.TaperWeightedNorm

/-!
# Partial rows completed from explicit named inputs (round 18b)

## `lem:tv-close` with the taper model (`supp/tool_test.tex`)

In `L²(f) = L²(wμ volume f)`, `q_k = 𝓕χ(· - k)` (the model of `gd-lem:taperc`), `p_k` any element of `L²(f)`,
`u_k = p_k/‖p_k‖`, `ũ_k = q_k/‖q_k‖`, `δ_k = u_k - ũ_k`, `d_k(g) = ‖(g-g(k))δ_k‖ + ‖(g-g(k))ũ_k‖‖δ_k‖`.
The inputs of `gd-lem:taperc`(4) (`‖w ũ_k‖ ≤ C₂ w(k)`), `q_k ∈ L²(f)`, `w q_k ∈ L²(f)` and `‖q_k‖ > 0` are discharged
(`taper_weighted_power_le`, `taper_weighted_log_le`, `taper_qnorm_pos`); the remaining hypotheses are exactly
the closeness hypotheses of `lem:tv-close` (`‖p_k-q_k‖ ≤ ϵ‖q_k‖`, `∫ W f|p_k-q_k|² ≤ ϵ² ‖q_k‖² W(k)`).

* `tv_close_a_taper`: `lem:tv-close`(a): `d_k(g) ≤ CBϵ w_γ(k)`, `C` depending only on `f`, `χ`, `γ`.
* `tv_close_b_taper`: `lem:tv-close`(b) with the weight `W_k` of `lem:quclose`: `d_k(g) ≤ CBϵ`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Partials

open MeasureTheory GaussianLean.WeightedL2 GaussianLean.Taper MLEJets.QuClose

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`lem:tv-close`(a) with the taper model**: for a density `f` with the ratio bound, integrable, a real taper
`χ ≢ 0` and `γ ≥ 0`, there is `C₂ ≥ 0` (from `gd-lem:taperc`(4)) such that for every `k`, every `p ∈ L²(f)` with
`w_γ p ∈ L²(f)`, `ϵ ≤ 1/4`, and `|g(ω) - g(k)| ≤ B(w_γ(ω) + w_γ(k))`: if `‖p - q_k‖ ≤ ϵ‖q_k‖` and
`∫ w_γ² f|p - q_k|² ≤ (ϵ‖q_k‖w_γ(k))²`, then `d_k(g) ≤ B((4/3)(1+C₂) + 6 + 3C₂)ϵ w_γ(k)`. -/
theorem tv_close_a_taper {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ C2, 0 ≤ C2 ∧ ∀ (k : E) {B ϵ : ℝ}, 0 ≤ B → 0 ≤ ϵ → ϵ ≤ 1 / 4 →
      ∀ {g' : E → ℝ}, Measurable g' → (∀ ω, |g' ω - g' k| ≤ B * ((1 + ‖ω‖) ^ (-γ) + (1 + ‖k‖) ^ (-γ))) →
      ∀ p : E → ℂ, MemLp p 2 (wμ volume f) → MemLp (fun ω => (1 + ‖ω‖) ^ (-γ) • p ω) 2 (wμ volume f) →
      let q : E → ℂ := fun ω => angFT (cplx χ) (ω - k)
      let ν := wμ volume f
      let P := (eLpNorm p 2 ν).toReal
      let Q := (eLpNorm q 2 ν).toReal
      ∫⁻ ω, ENNReal.ofReal (f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((ϵ * Q) ^ 2) →
      ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤
        ENNReal.ofReal ((ϵ * Q * (1 + ‖k‖) ^ (-γ)) ^ 2) →
      (eLpNorm (fun ω => (g' ω - g' k) • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal +
          (eLpNorm (fun ω => (g' ω - g' k) • (Q⁻¹ • q ω)) 2 ν).toReal *
            (eLpNorm (fun ω => P⁻¹ • p ω - Q⁻¹ • q ω) 2 ν).toReal ≤
        B * (4 / 3 * (1 + C2) + 6 + 3 * C2) * ϵ * (1 + ‖k‖) ^ (-γ) := by
  obtain ⟨C2, hC2, h4⟩ := taper_weighted_power_le hf hfi hχ hne hγ
  refine ⟨C2, hC2, fun k B ϵ hB hϵ0 hϵ g' hg' henv p hp hWp => ?_⟩
  intro q ν P Q ha1 haW
  have hWq : MemLp (fun ω => (1 + ‖ω‖) ^ (-γ) • q ω) 2 ν :=
    memLp_taper_weighted hfi hχ k ((measurable_const.add measurable_norm).pow_const _) (Bw := 1) fun ω => by
      rw [abs_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  exact lem_quclose_c_dk_power hf.meas (fun ω => (hf.pos ω).le) k hγ hB hϵ0 hϵ hC2 hg' henv p q hp
    (memLp_q hfi hχ k) hWp hWq (taper_qnorm_pos hf hfi hχ hne k) ha1 haW (h4 k)

/-- **`lem:tv-close`(b) with the taper model**, with the logarithmic weight `W_k = logW k` of `lem:quclose`:
there is `C₂ ≥ 0` (from `gd-lem:taperc`(4) for `W_k`, `taper_weighted_log_le`) such that if
`|g(ω) - g(k)| ≤ 2B W_k(ω)^{1/2}`, `‖p - q_k‖ ≤ ϵ‖q_k‖` and `∫ W_k f|p - q_k|² ≤ (ϵ‖q_k‖)²`, then
`d_k(g) ≤ 2B((4/3)(1+C₂) + 6 + 3C₂)ϵ`. -/
theorem tv_close_b_taper {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) :
    ∃ C2, 0 ≤ C2 ∧ ∀ (k : E) {B ϵ : ℝ}, 0 ≤ B → 0 ≤ ϵ → ϵ ≤ 1 / 4 →
      ∀ {g' : E → ℝ}, Measurable g' → (∀ ω, |g' ω - g' k| ≤ 2 * B * Real.sqrt (logW k ω)) →
      ∀ p : E → ℂ, MemLp p 2 (wμ volume f) →
      MemLp (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • p ω) 2 (wμ volume f) →
      let q : E → ℂ := fun ω => angFT (cplx χ) (ω - k)
      let ν := wμ volume f
      let P := (eLpNorm p 2 ν).toReal
      let Q := (eLpNorm q 2 ν).toReal
      ∫⁻ ω, ENNReal.ofReal (f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((ϵ * Q) ^ 2) →
      ∫⁻ ω, ENNReal.ofReal (logW k ω * f ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((ϵ * Q) ^ 2) →
      (eLpNorm (fun ω => (g' ω - g' k) • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal +
          (eLpNorm (fun ω => (g' ω - g' k) • (Q⁻¹ • q ω)) 2 ν).toReal *
            (eLpNorm (fun ω => P⁻¹ • p ω - Q⁻¹ • q ω) 2 ν).toReal ≤
        2 * B * (4 / 3 * (1 + C2) + 6 + 3 * C2) * ϵ := by
  obtain ⟨C2, hC2, h4⟩ := taper_weighted_log_le hf hfi hχ hne
  refine ⟨C2, hC2, fun k B ϵ hB hϵ0 hϵ g' hg' henv p hp hWp => ?_⟩
  intro q ν P Q ha1 haW
  have h4k := h4 k
  have hWm : Measurable fun ω : E => 1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by fun_prop
  have hWq : MemLp (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • q ω) 2 ν := by
    refine memLp_wμ_of_lintegral_lt_top hf.meas (hWm.aestronglyMeasurable.smul
      (hχ.cplx.continuous_angFT.comp (continuous_id.sub continuous_const)).aestronglyMeasurable) ?_
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt h4k ENNReal.ofReal_lt_top)
    refine lintegral_congr fun ω => ?_
    have h0 : 0 ≤ 1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by positivity
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal h0, ← ENNReal.ofReal_pow h0, ← mul_assoc,
      ← ENNReal.ofReal_mul (hf.pos ω).le, mul_comm (f ω)]
  exact lem_quclose_c_dk_log hf.meas (fun ω => (hf.pos ω).le) k hB hϵ0 hϵ hC2 hg' henv p q hp
    (memLp_q hfi hχ k) hWp hWq (taper_qnorm_pos hf hfi hχ hne k) ha1 haW h4k

end MLEJets.Partials
