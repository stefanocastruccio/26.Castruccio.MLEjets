import MLEJets.Bridge.FarFR1

/-!
# (FR1) of `cor:far`(c) for log-linear (exponential-family) spectral densities with noise

Paper: `supp/tool_far.tex`, `lem:far-brackets`(i) / `lem:nlbrackets` with the log-score bound of the parametric family.
General: `f_p(ω) = f₀(ω)exp(∑_a p_a ψ_a(ω))` (e.g. the affine-link family `log f_p = log f₀ + p₀ + p₁(2L - log(a+|ω|²))`
in raw coordinates, the noise coordinate having `ψ = 0`), with `|ψ_a(ω)| ≤ M(1 + log(1+|ω|))`. The log-score is the
constant linear map `v ↦ ∑_a v_aψ_a(ω)`, so the hypotheses `hF`, `hscore` of `farFR1_noisy` hold on every convex `U`.

* `expFam_hasFDerivAt`: `∇_p log f_p(ω) = ∑_a ψ_a(ω) proj_a`.
* `expFam_score`: `|∂_{p_a} log f_p(ω)| = |ψ_a(ω)|`.
* **`farFR1_expFam`**: `farFR1_noisy` for this family (log-score inputs discharged).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.FarBlocks

open MeasureTheory Matrix Real Finset GaussianLean

section ExpFam

variable {V : Type*} {q : ℕ}

/-- The exponential family `f_p = f₀ exp(∑_a p_a ψ_a)`. -/
def expFam (f₀ : V → ℝ) (ψ : Fin q → V → ℝ) (p : Fin q → ℝ) (ω : V) : ℝ := f₀ ω * exp (∑ a, p a * ψ a ω)

/-- The log-score of `expFam`: `v ↦ ∑_a v_a ψ_a(ω)`. -/
def expFamScore (ψ : Fin q → V → ℝ) (ω : V) : (Fin q → ℝ) →L[ℝ] ℝ :=
  ∑ a, ψ a ω • ContinuousLinearMap.proj a

lemma expFamScore_apply (ψ : Fin q → V → ℝ) (ω : V) (v : Fin q → ℝ) :
    expFamScore ψ ω v = ∑ a, v a * ψ a ω := by
  simp [expFamScore, mul_comm]

lemma expFam_pos {f₀ : V → ℝ} (hf₀ : ∀ ω, 0 < f₀ ω) (ψ : Fin q → V → ℝ) (p : Fin q → ℝ) (ω : V) :
    0 < expFam f₀ ψ p ω := mul_pos (hf₀ ω) (exp_pos _)

theorem expFam_hasFDerivAt {f₀ : V → ℝ} (hf₀ : ∀ ω, 0 < f₀ ω) (ψ : Fin q → V → ℝ) (ω : V) (x : Fin q → ℝ) :
    HasFDerivAt (fun p => Real.log (expFam f₀ ψ p ω)) (expFamScore ψ ω) x := by
  have e : (fun p => Real.log (expFam f₀ ψ p ω)) = fun p => Real.log (f₀ ω) + expFamScore ψ ω p := by
    funext p
    rw [expFam, Real.log_mul (hf₀ ω).ne' (exp_pos _).ne', Real.log_exp, expFamScore_apply]
  rw [e]
  exact (expFamScore ψ ω).hasFDerivAt.const_add _

lemma expFam_score (ψ : Fin q → V → ℝ) (ω : V) (a : Fin q) :
    expFamScore ψ ω (Pi.single a 1) = ψ a ω := by
  rw [expFamScore_apply]
  simp [Pi.single_apply]

end ExpFam

/-- **(FR1) for an exponential family with noise**: `farFR1_noisy` for `f_p = f₀exp(∑_a p_aψ_a)` with
`|ψ_a(ω)| ≤ M(1+log(1+|ω|))` (the log-score inputs discharged), `f₀ > 0`, `f_p` integrable for `p ∈ U`. -/
theorem farFR1_expFam {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [FiniteDimensional ℝ V] [Nontrivial V] (μ : Measure V) [μ.IsAddHaarMeasure] {dim : ℕ} (x : Fin dim → V)
    {q : ℕ} {f₀ : V → ℝ} (hf₀ : ∀ ω, 0 < f₀ ω) {ψ : Fin q → V → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hψ : ∀ ω a, |ψ a ω| ≤ M * (1 + Real.log (1 + ‖ω‖)))
    {U : Set (Fin q → ℝ)} (hfi : ∀ p ∈ U, Integrable (expFam f₀ ψ p) μ) (hU : Convex ℝ U)
    {nv : (Fin q → ℝ) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hnv : ∀ p ∈ U, ∀ p' ∈ U, ‖p - p'‖ ≤ ρ / 2 → |nv p - nv p'| ≤ ρ)
    {S : Set (Fin q → ℝ)} (hSU : S ⊆ U) (hS0 : S.Nonempty) {R : ℝ} (hR : 0 ≤ R) (hSR : ∀ p ∈ S, ∀ i, |p i| ≤ R)
    {C₀ s₀ s : ℝ} (hC₀ : 0 ≤ C₀) (hfS : ∀ p ∈ S, ∀ ω, expFam f₀ ψ p ω ≤ C₀ * (1 + ‖ω‖) ^ (-s₀))
    (hρ1 : q * M / 2 * ρ ≤ 1) (hρs : q * M / 2 * ρ ≤ s₀ - s) (hs : (Module.finrank ℝ V : ℝ) < s)
    {n C₂ C' Cρ σlo : ℝ} (hn : 3 ≤ (dim : ℝ)) (hnn : n = dim) (hC₂ : 0 ≤ C₂)
    (hσlo : 0 < σlo) (hσ : ∀ p ∈ S, σlo ≤ nv p) (hρσ : ρ ≤ σlo / 2)
    (hρn : n ^ (-Cρ) ≤ ρ) (hC' : 8 * (q * M / 2) * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo)
    (hexp : 2 + Cρ ≤ C₂ * (s - Module.finrank ℝ V))
    (hnK : 4 * (C₀ * exp 1 * Module.finrank ℝ V * μ.real (Metric.ball (0 : V) 1) / (s - Module.finrank ℝ V)) /
      (C' * σlo) ≤ n)
    {Θ : Type*} (φ : Θ → (Fin q → ℝ)) (Θfar : Set Θ) (hφ : ∀ θ ∈ Θfar, φ θ ∈ S)
    (Sig : Θ → Matrix (Fin dim) (Fin dim) ℝ)
    (hSig : ∀ θ ∈ Θfar, Sig θ = specCov μ x (expFam f₀ ψ (φ θ)) + nv (φ θ) • 1) :
    ∃ A : FarFR1 Θ (Fin q → ℤ) Sig Θfar, A.δ = C' * ρ * Real.log n ∧
      (A.s.card : ℝ) ≤ (4 * R / ρ + 2) ^ q ∧
      ∃ c : (Fin q → ℤ) → (Fin q → ℝ), (∀ k, c k ∈ S) ∧
        (∀ k, A.Sm k = specCov μ x (fun ω => expFam f₀ ψ (c k) ω *
          exp (-(q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖))))) + (nv (c k) - ρ) • 1) ∧
        (∀ k, A.Sp k = specCov μ x (fun ω => expFam f₀ ψ (c k) ω *
          exp (q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖)))) + (nv (c k) + ρ) • 1) :=
  farFR1_noisy μ x (f := expFam f₀ ψ) (expFam_pos hf₀ ψ) hfi hU (F' := fun ω _ => expFamScore ψ ω)
    (fun ω y _ => (expFam_hasFDerivAt hf₀ ψ ω y).hasFDerivWithinAt) hM
    (fun ω _ _ a => by rw [expFam_score]; exact hψ ω a) hρ hnv hSU hS0 hR hSR hC₀ hfS hρ1 hρs hs hn hnn hC₂
    hσlo hσ hρσ hρn hC' hC'σ hexp hnK φ Θfar hφ Sig hSig

end MLEJets.FarBlocks
