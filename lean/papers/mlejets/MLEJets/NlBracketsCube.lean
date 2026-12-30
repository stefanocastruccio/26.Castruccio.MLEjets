import MLEJets.NlBrackets
import GaussianLean.Traces.GramBessel

/-!
# `lem:nlbrackets` on one cube of the cover, from the log-score bound (FR1 of `cor:far`(c))

Paper: `supp/tool_far.tex`, `lem:far-brackets`(i) and `lem:nlbrackets` (brackets with noise), used in (FR1) of the proof
of `cor:far`(c). General (no model): a family of spectral densities `f_p > 0` with the log-score bound
`|∂_{p_a} log f_p(ω)| ≤ M(1 + log(1+|ω|))` on a convex parameter set `U`, and a noise variance `nv(p)`.

For a cube centre `p_Q ∈ U` and `ρ > 0`, with `C₄ = qM/2`, `X(ω) = 1 + log(1+|ω|)`:
`f⁻_Q = f_{p_Q}e^{-C₄ρX}`, `f⁺_Q = f_{p_Q}e^{C₄ρX}`, `Σ⁻_Q = Σ[f⁻_Q] + (σ²_Q - ρ)I`, `Σ⁺_Q = Σ[f⁺_Q] + (σ²_Q + ρ)I`,
`σ²_Q = nv(p_Q)`.

* `covMat_posSemidef`: `Σ[g] ⪰ 0` for `g ≥ 0`.
* `fplus_power_bound`: `f_{p_Q} ≤ C₀(1+|ω|)^{-s₀}` and `C₄ρ ≤ min(1, s₀ - s)` give `f⁺_Q ≤ C₀e(1+|ω|)^{-s}`.
* **`nlbrackets_cube`**: all of (FR1) on the cube `{p ∈ U, |p - p_Q|_∞ ≤ ρ/2}` from the log-score bound, the power bound of
  `f_{p_Q}` and `|nv(p) - nv(p_Q)| ≤ ρ` on the cube: `Σ⁻_Q ≤ Σ_p ≤ Σ⁺_Q`, `Σ⁺_Q ≤ e^{C'ρ log n}Σ⁻_Q`, `Σ⁻_Q ≻ 0`,
  `Σ⁺_Q ≻ 0`, and `C₄ρ(1 + log(1+r)) ≤ 3C₄ρ log n` for `0 ≤ r ≤ n`.
* `specCov_eq_covMat`: `specCov μ x w = covMat μ (innerSL ℝ) x w` (the design covariance as a `covMat`).
-/

namespace GaussianLean

open Real MeasureTheory Matrix
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

section Cube

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F →L[ℝ] ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (t : ι → F)

/-- `Σ[g] ⪰ 0` for `g ≥ 0` integrable. -/
theorem covMat_posSemidef {g : E → ℝ} (hg : Integrable g μ) (hg0 : ∀ ω, 0 ≤ g ω) :
    (covMat μ B t g).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (covMat_symm μ B t g) fun b => ?_
  rw [star_trivial, covMat_quad μ B t hg]
  exact gramForm_nonneg μ B t hg0 b

/-- `Σ[g] + sI ≻ 0` for `g ≥ 0` integrable and `s > 0`. -/
theorem covMat_add_posDef {g : E → ℝ} (hg : Integrable g μ) (hg0 : ∀ ω, 0 ≤ g ω) {s : ℝ} (hs : 0 < s) :
    (covMat μ B t g + s • (1 : Matrix ι ι ℝ)).PosDef := by
  simpa [add_comm] using (PosDef.one.smul hs).add_posSemidef (covMat_posSemidef μ B t hg hg0)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
/-- **The power bound on `f⁺_Q`**: `f ≤ C₀(1+|ω|)^{-s₀}`, `a ≤ 1`, `a ≤ s₀ - s` give
`f(ω)e^{a(1+log(1+|ω|))} ≤ C₀e(1+|ω|)^{-s}`. -/
theorem fplus_power_bound {f : E → ℝ} {C₀ s₀ s a : ℝ} (hC₀ : 0 ≤ C₀)
    (hf : ∀ ω, f ω ≤ C₀ * (1 + ‖ω‖) ^ (-s₀)) (ha1 : a ≤ 1) (has : a ≤ s₀ - s) (ω : E) :
    f ω * exp (a * (1 + Real.log (1 + ‖ω‖))) ≤ C₀ * exp 1 * (1 + ‖ω‖) ^ (-s) := by
  have h1 : 0 < 1 + ‖ω‖ := by positivity
  have h1' : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have hexp : exp (a * (1 + Real.log (1 + ‖ω‖))) = exp a * (1 + ‖ω‖) ^ a := by
    rw [mul_add, mul_one, exp_add, rpow_def_of_pos h1, mul_comm a]
  rw [hexp]
  calc f ω * (exp a * (1 + ‖ω‖) ^ a) ≤ C₀ * (1 + ‖ω‖) ^ (-s₀) * (exp a * (1 + ‖ω‖) ^ a) :=
        mul_le_mul_of_nonneg_right (hf ω) (by positivity)
    _ = C₀ * exp a * (1 + ‖ω‖) ^ (a - s₀) := by
        rw [sub_eq_add_neg, rpow_add h1]; ring
    _ ≤ C₀ * exp 1 * (1 + ‖ω‖) ^ (-s) := by
        gcongr
        · linarith

/-- **`lem:nlbrackets` on one cube from the log-score bound** (all of (FR1) for the cube
`{p ∈ U : |p - p_Q|_∞ ≤ ρ/2}`). Hypotheses: `f_p > 0` (integrable for `p ∈ U`) with the log-score bound
`|∂_a log f_p(ω)| ≤ M(1+log(1+|ω|))` on the convex `U ∋ p_Q` (`far_brackets_i_pointwise`); `f_{p_Q} ≤ C₀(1+|ω|)^{-s₀}`
with `s₀ > s > dim E` and `C₄ρ ≤ min(1, s₀-s)` (`C₄ = qM/2`); noise `|nv(p) - nv(p_Q)| ≤ ρ` on the cube with
`σ_lo ≤ nv(p_Q)`, `ρ ≤ nv(p_Q)/2`; and the constants of `nlbrackets_matrix` (`n = #ι ≥ 3`, `n^{-C_ρ} ≤ ρ`,
`C' ≥ max(8C₄(C₂+1), 8/σ_lo)`, `C₂(s - d) ≥ 2 + C_ρ`, `n ≥ 4K/(C'σ_lo)` with `C = C₀e`).
Conclusions, with `Σ⁻ = Σ[f⁻] + (σ²_Q - ρ)I` and `Σ⁺ = Σ[f⁺] + (σ²_Q + ρ)I`: `Σ_p - Σ⁻ ⪰ 0` and `Σ⁺ - Σ_p ⪰ 0` on the
cube, `e^{C'ρ log n}Σ⁻ - Σ⁺ ⪰ 0`, `Σ⁻ ≻ 0`, `Σ⁺ ≻ 0`, and the `δ'` bound. -/
theorem nlbrackets_cube {q : ℕ} {f : (Fin q → ℝ) → E → ℝ} (hf : ∀ p ω, 0 < f p ω)
    {U : Set (Fin q → ℝ)} (hfi : ∀ p ∈ U, Integrable (f p) μ) (hU : Convex ℝ U)
    {F' : E → (Fin q → ℝ) → (Fin q → ℝ) →L[ℝ] ℝ}
    (hF : ∀ ω, ∀ x ∈ U, HasFDerivWithinAt (fun p => Real.log (f p ω)) (F' ω x) U x) {M : ℝ} (hM : 0 ≤ M)
    (hscore : ∀ ω, ∀ x ∈ U, ∀ a, |F' ω x (Pi.single a 1)| ≤ M * (1 + Real.log (1 + ‖ω‖)))
    {nv : (Fin q → ℝ) → ℝ} {pQ : Fin q → ℝ} (hpQ : pQ ∈ U) {ρ : ℝ}
    (hnv : ∀ p ∈ U, ‖p - pQ‖ ≤ ρ / 2 → |nv p - nv pQ| ≤ ρ)
    {C₀ s₀ s : ℝ} (hC₀ : 0 ≤ C₀) (hfQ : ∀ ω, f pQ ω ≤ C₀ * (1 + ‖ω‖) ^ (-s₀))
    (hρ1 : q * M / 2 * ρ ≤ 1) (hρs : q * M / 2 * ρ ≤ s₀ - s) (hs : (Module.finrank ℝ E : ℝ) < s)
    {n C₂ C' Cρ σlo : ℝ} (hn : 3 ≤ (Fintype.card ι : ℝ)) (hnn : n = Fintype.card ι) (hC₂ : 0 ≤ C₂)
    (hσlo : 0 < σlo) (hσ : σlo ≤ nv pQ) (hρσ : ρ ≤ nv pQ / 2)
    (hρn : n ^ (-Cρ) ≤ ρ) (hC' : 8 * (q * M / 2) * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo)
    (hexp : 2 + Cρ ≤ C₂ * (s - Module.finrank ℝ E))
    (hnK : 4 * (C₀ * exp 1 * Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) / (s - Module.finrank ℝ E)) /
      (C' * σlo) ≤ n) :
    (∀ p ∈ U, ‖p - pQ‖ ≤ ρ / 2 →
      ((covMat μ B t (f p) + nv p • (1 : Matrix ι ι ℝ)) -
        (covMat μ B t (fun ω => f pQ ω * exp (-(q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖))))) +
          (nv pQ - ρ) • 1)).PosSemidef ∧
      ((covMat μ B t (fun ω => f pQ ω * exp (q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖)))) +
          (nv pQ + ρ) • (1 : Matrix ι ι ℝ)) - (covMat μ B t (f p) + nv p • 1)).PosSemidef) ∧
    (exp (C' * ρ * Real.log n) •
        (covMat μ B t (fun ω => f pQ ω * exp (-(q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖))))) +
          (nv pQ - ρ) • (1 : Matrix ι ι ℝ)) -
      (covMat μ B t (fun ω => f pQ ω * exp (q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖)))) +
          (nv pQ + ρ) • 1)).PosSemidef ∧
    (covMat μ B t (fun ω => f pQ ω * exp (-(q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖))))) +
          (nv pQ - ρ) • (1 : Matrix ι ι ℝ)).PosDef ∧
    (covMat μ B t (fun ω => f pQ ω * exp (q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖)))) +
          (nv pQ + ρ) • (1 : Matrix ι ι ℝ)).PosDef ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ n → q * M / 2 * ρ * (1 + Real.log (1 + r)) ≤ 3 * (q * M / 2) * ρ * Real.log n) := by
  set C₄ : ℝ := q * M / 2 with hC₄def
  have hC₄ : 0 ≤ C₄ := by positivity
  have hn0 : 0 < n := by rw [hnn]; linarith
  have hρ : 0 ≤ ρ := le_trans (rpow_pos_of_pos hn0 _).le hρn
  set X : E → ℝ := fun ω => 1 + Real.log (1 + ‖ω‖)
  have hX : Continuous X := by
    refine continuous_const.add (Continuous.log (continuous_const.add continuous_norm) fun ω => ?_)
    positivity
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => by
    have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1:ℝ) ≤ 1 + ‖ω‖)
    simp only [X]; linarith
  set fm : E → ℝ := fun ω => f pQ ω * exp (-(C₄ * ρ * X ω))
  set fp : E → ℝ := fun ω => f pQ ω * exp (C₄ * ρ * X ω)
  have hm0 : ∀ ω, 0 ≤ fm ω := fun ω => (mul_pos (hf pQ ω) (exp_pos _)).le
  have hp0 : ∀ ω, 0 ≤ fp ω := fun ω => (mul_pos (hf pQ ω) (exp_pos _)).le
  have hmeas : AEStronglyMeasurable (f pQ) μ := (hfi pQ hpQ).aestronglyMeasurable
  have hm : Integrable fm μ := by
    refine (hfi pQ hpQ).mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (by have := hX0 ω; have := mul_nonneg (mul_nonneg hC₄ hρ) this; linarith)
  have hpC : ∀ ω, fp ω ≤ C₀ * exp 1 * (1 + ‖ω‖) ^ (-s) := fun ω =>
    fplus_power_bound hC₀ hfQ hρ1 hρs ω
  have hp : Integrable fp μ := by
    have hint : Integrable (fun ω : E => C₀ * exp 1 * (1 + ‖ω‖) ^ (-s)) μ :=
      (integrable_one_add_norm hs).const_mul _
    refine hint.mono' (hmeas.mul (by fun_prop)) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp0 ω)]
    exact hpC ω
  have hfp : ∀ ω, fp ω = fm ω * exp (2 * (C₄ * ρ) * (1 + Real.log (1 + ‖ω‖))) := fun ω => by
    simp only [fp, fm, X, mul_assoc, ← exp_add]
    congr 2; ring
  have hs0 : 0 < nv pQ - ρ := by linarith
  refine ⟨fun p hpU hpq => ?_, ?_, covMat_add_posDef μ B t hm hm0 hs0,
    covMat_add_posDef μ B t hp hp0 (by linarith), fun r hr0 hr => ?_⟩
  · have hbr := far_brackets_i_pointwise f hf hU hF hM hscore hpU hpQ hpq
    have h := nlbrackets_FR1 μ B t hm hp (hfi p hpU) hm0 (C := C₀ * exp 1) (s := s) (n := n) (C₂ := C₂) (C₄ := C₄)
      (C' := C') (ρ := ρ) (Cρ := Cρ) (σ2 := nv pQ) (σlo := σlo) (σp := nv p)
      (fun ω => (hbr ω).1) (fun ω => (hbr ω).2)
      ⟨by linarith [(abs_le.1 (hnv p hpU hpq)).1], by linarith [(abs_le.1 (hnv p hpU hpq)).2]⟩
      hfp hpC hs hn hnn hC₂ hC₄ hσlo hσ hρσ hρn hC' hC'σ hexp hnK
    exact ⟨h.1, h.2.1⟩
  · have hbr := far_brackets_i_pointwise f hf hU hF hM hscore hpQ hpQ (ρ := ρ) (by simp; positivity)
    exact (nlbrackets_FR1 μ B t hm hp (hfi pQ hpQ) hm0 (C := C₀ * exp 1) (s := s) (n := n) (C₂ := C₂) (C₄ := C₄)
      (C' := C') (ρ := ρ) (Cρ := Cρ) (σ2 := nv pQ) (σlo := σlo) (σp := nv pQ)
      (fun ω => (hbr ω).1) (fun ω => (hbr ω).2) ⟨by linarith, by linarith⟩
      hfp hpC hs hn hnn hC₂ hC₄ hσlo hσ hρσ hρn hC' hC'σ hexp hnK).2.2.1
  · exact far_brackets_iii_deltaPrime (hnn ▸ hn) (mul_nonneg hC₄ hρ) hr0 hr

end Cube

/-- **The design covariance as a `covMat`**: `specCov μ x w = covMat μ (innerSL ℝ) x w`. -/
theorem specCov_eq_covMat {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    [BorelSpace V] (μ : Measure V) {n : ℕ} (x : Fin n → V) (w : V → ℝ) :
    specCov μ x w = covMat μ (innerSL ℝ) x w := by
  ext j k
  simp only [specCov, covMat, Matrix.of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  show cos ⟪ω, x j - x k⟫_ℝ * w ω = w ω * cos (innerSL ℝ ω (x j - x k))
  rw [mul_comm, innerSL_apply_apply]

end GaussianLean
