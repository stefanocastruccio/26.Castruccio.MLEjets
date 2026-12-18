import MLEJets.QuClose
import GaussianLean.Traces.ModelClosenessDelta

/-!
# `lem:quclose`(c): the `d_k` bounds in `L²(f₀)` (`supp/tool_test.tex`)

`L²(f₀)` is `L²(ν)`, `ν = f₀ dω`. For `p = p_k`, `q = q_k` with `Q = ‖q_k‖_{f₀} > 0`, `u_k = p/‖p‖`,
`ũ_k = q/Q`, `δ_k = u_k - ũ_k` and `h = g' - g'(k)`, `d_k(g') = ‖hδ_k‖ + ‖hũ_k‖‖δ_k‖`.
The closeness inputs are taken in the integral form produced by part (a) (`lem_quclose_a_power`,
`lem_quclose_a_log`: same integrands) combined with `‖q_k‖² ≥ c f₀(k)` (`qnorm_ge`), i.e. with `ϵ² Q²` on the right;
the input from `gd-lem:taperc`(4) is `∫ W f₀ |q_k|² ≤ C₂² Q² w²` (`weighted_qnorm_le`).

* `lem_quclose_c_dk_power`: power envelope, `|g'(ω) - g'(k)| ≤ B(w_γ(ω) + w_γ(k))`, `w_γ = (1+|·|)^{-γ}`:
  `d_k ≤ B((4/3)(1+C₂) + 6 + 3C₂) ϵ w_γ(k)`.
* `lem_quclose_c_dk_log`: logarithmic envelope, `|g'(ω) - g'(k)| ≤ 2B W_k(ω)^{1/2}`:
  `d_k ≤ 2B((4/3)(1+C₂) + 6 + 3C₂) ϵ` (the paper's `CBϵ`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.QuClose

open MeasureTheory GaussianLean.ModelClose
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **`lem:quclose`(c), power envelope**, in `L²(f₀)`. -/
theorem lem_quclose_c_dk_power {f₀ : V → ℝ} (hf : Measurable f₀) (hf0 : ∀ ω, 0 ≤ f₀ ω) (k : V)
    {γ B ϵ C2 : ℝ} (hγ : 0 ≤ γ) (hB : 0 ≤ B) (hϵ0 : 0 ≤ ϵ) (hϵ : ϵ ≤ 1 / 4) (hC2 : 0 ≤ C2)
    {g' : V → ℝ} (hg' : Measurable g') (henv : ∀ ω, |g' ω - g' k| ≤ B * ((1 + ‖ω‖) ^ (-γ) + (1 + ‖k‖) ^ (-γ)))
    (p q : V → ℂ) (hp : MemLp p 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)))
    (hq : MemLp q 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)))
    (hWp : MemLp (fun ω => (1 + ‖ω‖) ^ (-γ) • p ω) 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)))
    (hWq : MemLp (fun ω => (1 + ‖ω‖) ^ (-γ) • q ω) 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)))
    (hQ : 0 < (eLpNorm q 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω))).toReal)
    (ha1 : ∫⁻ ω, ENNReal.ofReal (f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 ≤
      ENNReal.ofReal ((ϵ * (eLpNorm q 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω))).toReal) ^ 2))
    (haW : ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 ≤
      ENNReal.ofReal ((ϵ * (eLpNorm q 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω))).toReal *
        (1 + ‖k‖) ^ (-γ)) ^ 2))
    (h4 : ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f₀ ω) * ‖q ω‖ₑ ^ 2 ≤
      ENNReal.ofReal ((C2 * (eLpNorm q 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω))).toReal *
        (1 + ‖k‖) ^ (-γ)) ^ 2)) :
    let ν := volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)
    let P := (eLpNorm p 2 ν).toReal
    let Q := (eLpNorm q 2 ν).toReal
    (eLpNorm (fun ω => (g' ω - g' k) • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal +
        (eLpNorm (fun ω => (g' ω - g' k) • (Q⁻¹ • q ω)) 2 ν).toReal *
          (eLpNorm (fun ω => P⁻¹ • p ω - Q⁻¹ • q ω) 2 ν).toReal ≤
      B * (4 / 3 * (1 + C2) + 6 + 3 * C2) * ϵ * (1 + ‖k‖) ^ (-γ) := by
  intro ν P Q
  have hW2 : ∀ ω : V, ((1 + ‖ω‖) ^ (-γ)) ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ)) := fun ω => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  have hw : 0 ≤ (1 + ‖k‖) ^ (-γ) := by positivity
  have hQ0 : 0 ≤ Q := hQ.le
  have hpq : MemLp (fun ω => (1 + ‖ω‖) ^ (-γ) • (p ω - q ω)) 2 ν := by
    have e : (fun ω => (1 + ‖ω‖) ^ (-γ) • (p ω - q ω)) =
        (fun ω => (1 + ‖ω‖) ^ (-γ) • p ω) - (fun ω => (1 + ‖ω‖) ^ (-γ) • q ω) := by
      ext ω; simp [smul_sub]
    rw [e]; exact hWp.sub hWq
  have ha1' : (eLpNorm (p - q) 2 ν).toReal ≤ ϵ * Q := by
    have := eLpNorm_withDensity_weighted_le (μ := volume) hf hf0 (fun _ => (1 : ℝ))
      (fun ω => p ω - q ω) (A := ϵ * Q) (by positivity)
      (((hp.sub hq).const_smul (1 : ℝ)).aestronglyMeasurable)
      (by simpa only [one_pow, one_mul] using ha1)
    simp only [one_smul] at this
    exact this
  have haW' := eLpNorm_withDensity_weighted_le (μ := volume) hf hf0 (fun ω => (1 + ‖ω‖) ^ (-γ))
    (fun ω => p ω - q ω) (A := ϵ * Q * (1 + ‖k‖) ^ (-γ)) (by positivity) hpq.aestronglyMeasurable
    (by simpa only [hW2] using haW)
  have h4' := eLpNorm_withDensity_weighted_le (μ := volume) hf hf0 (fun ω => (1 + ‖ω‖) ^ (-γ))
    q (A := C2 * Q * (1 + ‖k‖) ^ (-γ)) (by positivity) hWq.aestronglyMeasurable
    (by simpa only [hW2] using h4)
  refine dk_le_of_close (fun ω => g' ω - g' k) (fun ω => (1 + ‖ω‖) ^ (-γ)) p q hB hw hϵ0 hϵ hC2
    (hg'.sub measurable_const).aestronglyMeasurable hp hq hQ hWp hWq
    (Filter.Eventually.of_forall fun ω => ?_) ha1' haW' h4'
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ω‖) ^ (-γ))]
  exact henv ω

/-- **`lem:quclose`(c), logarithmic envelope**, in `L²(f₀)`, with `W_k = logW k` (the weight of part (a)):
`|g'(ω) - g'(k)| ≤ 2B W_k(ω)^{1/2}` gives `d_k ≤ 2B((4/3)(1+C₂) + 6 + 3C₂)ϵ`. -/
theorem lem_quclose_c_dk_log {f₀ : V → ℝ} (hf : Measurable f₀) (hf0 : ∀ ω, 0 ≤ f₀ ω) (k : V)
    {B ϵ C2 : ℝ} (hB : 0 ≤ B) (hϵ0 : 0 ≤ ϵ) (hϵ : ϵ ≤ 1 / 4) (hC2 : 0 ≤ C2)
    {g' : V → ℝ} (hg' : Measurable g') (henv : ∀ ω, |g' ω - g' k| ≤ 2 * B * Real.sqrt (logW k ω))
    (p q : V → ℂ) (hp : MemLp p 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)))
    (hq : MemLp q 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)))
    (hWp : MemLp (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • p ω) 2
      (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)))
    (hWq : MemLp (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • q ω) 2
      (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)))
    (hQ : 0 < (eLpNorm q 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω))).toReal)
    (ha1 : ∫⁻ ω, ENNReal.ofReal (f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 ≤
      ENNReal.ofReal ((ϵ * (eLpNorm q 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω))).toReal) ^ 2))
    (haW : ∫⁻ ω, ENNReal.ofReal (logW k ω * f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 ≤
      ENNReal.ofReal ((ϵ * (eLpNorm q 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω))).toReal) ^ 2))
    (h4 : ∫⁻ ω, ENNReal.ofReal (logW k ω * f₀ ω) * ‖q ω‖ₑ ^ 2 ≤
      ENNReal.ofReal ((C2 * (eLpNorm q 2 (volume.withDensity fun ω => ENNReal.ofReal (f₀ ω))).toReal) ^ 2)) :
    let ν := volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)
    let P := (eLpNorm p 2 ν).toReal
    let Q := (eLpNorm q 2 ν).toReal
    (eLpNorm (fun ω => (g' ω - g' k) • (P⁻¹ • p ω - Q⁻¹ • q ω)) 2 ν).toReal +
        (eLpNorm (fun ω => (g' ω - g' k) • (Q⁻¹ • q ω)) 2 ν).toReal *
          (eLpNorm (fun ω => P⁻¹ • p ω - Q⁻¹ • q ω) 2 ν).toReal ≤
      2 * B * (4 / 3 * (1 + C2) + 6 + 3 * C2) * ϵ := by
  intro ν P Q
  set Wt : V → ℝ := fun ω => 1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| with hWt
  have hWt0 : ∀ ω, 0 ≤ Wt ω := fun ω => by positivity
  have hW2 : ∀ ω, Wt ω ^ 2 = logW k ω := fun ω => rfl
  have hpq : MemLp (fun ω => Wt ω • (p ω - q ω)) 2 ν := by
    have e : (fun ω => Wt ω • (p ω - q ω)) = (fun ω => Wt ω • p ω) - (fun ω => Wt ω • q ω) := by
      ext ω; simp [smul_sub]
    rw [e]; exact hWp.sub hWq
  have ha1' : (eLpNorm (p - q) 2 ν).toReal ≤ ϵ * Q := by
    have := eLpNorm_withDensity_weighted_le (μ := volume) hf hf0 (fun _ => (1 : ℝ))
      (fun ω => p ω - q ω) (A := ϵ * Q) (by positivity)
      (((hp.sub hq).const_smul (1 : ℝ)).aestronglyMeasurable)
      (by simpa only [one_pow, one_mul] using ha1)
    simp only [one_smul] at this
    exact this
  have haW' := eLpNorm_withDensity_weighted_le (μ := volume) hf hf0 Wt
    (fun ω => p ω - q ω) (A := ϵ * Q) (by positivity) hpq.aestronglyMeasurable
    (by simpa only [hW2] using haW)
  have h4' := eLpNorm_withDensity_weighted_le (μ := volume) hf hf0 Wt
    q (A := C2 * Q) (by positivity) hWq.aestronglyMeasurable (by simpa only [hW2] using h4)
  have hres := dk_le_of_close (fun ω => g' ω - g' k) Wt p q (by positivity : (0 : ℝ) ≤ 2 * B) zero_le_one
    hϵ0 hϵ hC2 (hg'.sub measurable_const).aestronglyMeasurable hp hq hQ hWp hWq
    (Filter.Eventually.of_forall fun ω => ?_) ha1' (by rw [mul_one]; exact haW')
    (by rw [mul_one]; exact h4')
  · simpa only [mul_one] using hres
  · rw [abs_of_nonneg (hWt0 ω)]
    have hs : Real.sqrt (logW k ω) = Wt ω := by rw [← hW2, Real.sqrt_sq (hWt0 ω)]
    have := henv ω
    rw [hs] at this
    nlinarith
