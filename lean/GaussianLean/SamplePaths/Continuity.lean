import Mathlib
import GaussianLean.SamplePaths.KolmogorovCondition
import GaussianLean.SamplePaths.Pathwise
/-!
# Path continuity of the Gaussian field, modulo the Kolmogorov–Chentsov theorem (sample-path layer, part 9)

The Kolmogorov–Chentsov theorem is not (yet) in Mathlib: Mathlib has the hypothesis
(`ProbabilityTheory.IsKolmogorovProcess`) and the chaining lemma `EMetric.pair_reduction`, but not the
existence of a continuous modification. We isolate it as the named statement `KolmogorovChentsovStatement E`
(it is a theorem of probability theory, true for every finite-dimensional `E`; it is a *hypothesis* here, not an
axiom) and derive from it, with the results of `SPKolmogorov` and `SPPathwise`:

* `exists_continuous_modification`: if `2 (K(0) - K(x)) ≤ C ‖x‖^α` (`α > 0`), the field has a modification with
  continuous paths and measurable coordinates;
* `ae_pathIntegral_eq_fourierCoeff`: for such a modification the pathwise tapered Fourier coefficients
  `∫ χ(t) e^{-i⟪k,t⟫} Ỹ(t) dt` coincide a.s. with the mean-square coefficients `X_k` (whose covariances,
  pseudo-covariances and Isserlis identity are proved in `SPSpectralCov`, `SPCoeffIsserlis`, `SPDensity`).
-/

open MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GaussianLean

universe u

/-- **The Kolmogorov–Chentsov theorem on a finite-dimensional space `E`**, as a statement: a real process
satisfying the Kolmogorov condition with exponent `q > dim E` has a modification with continuous paths and
measurable coordinates. (Not in Mathlib at the time of writing; used as a hypothesis.) -/
def KolmogorovChentsovStatement (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : E → Ω → ℝ)
    (p q : ℝ) (M : ℝ≥0), IsKolmogorovProcess X P p q M → (Module.finrank ℝ E : ℝ) < q →
    ∃ X' : E → Ω → ℝ, (∀ ω, Continuous fun t => X' t ω) ∧ (∀ t, Measurable (X' t)) ∧
      ∀ t, X' t =ᵐ[P] X t

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-- **Continuous modification** of the Gaussian field under a Hölder bound on the incremental variance, given the
Kolmogorov–Chentsov theorem. -/
theorem exists_continuous_modification (hKC : KolmogorovChentsovStatement.{u} E) {C α : ℝ} (hC : 0 ≤ C)
    (hα : 0 < α) (hK : ∀ x, 2 * (spectralCov μ 0 - spectralCov μ x) ≤ C * ‖x‖ ^ α) :
    ∃ Y' : E → (E → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      ∀ t, Y' t =ᵐ[gaussianField μ] fun ω => ω t := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  set p : ℝ := 2 * (d + 1) / α
  have hp : 0 < p := by positivity
  have hq : d < p * α / 2 := by
    have : p * α / 2 = d + 1 := by simp only [p]; field_simp
    rw [this]; linarith
  exact hKC (E → ℝ) (gaussianField μ) (fun t ω => ω t) p (p * α / 2) _
    (isKolmogorovProcess_gaussianField μ hC hα hK hp) hq

/-- **Pathwise = mean-square coefficients for the continuous modification** (given Kolmogorov–Chentsov):
there is a continuous modification `Y'`, and for every integrable taper `χ` and frequency `k`,
`∫ χ(t) e^{-i⟪k,t⟫} Y'(t, ω) dν(t) = X_k(ω)` for `P`-a.e. `ω`. -/
theorem exists_continuous_modification_fourierCoeff [SecondCountableTopology E]
    (hKC : KolmogorovChentsovStatement.{u} E) {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hK : ∀ x, 2 * (spectralCov μ 0 - spectralCov μ x) ≤ C * ‖x‖ ^ α) (ν : Measure E) [SFinite ν] :
    ∃ Y' : E → (E → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧
      ∀ {χ : E → ℝ}, Integrable χ ν → ∀ k : E,
        (fun ω => ∫ t, (χ t : ℂ) * Complex.exp (-(⟪k, t⟫_ℝ : ℂ) * I) * (Y' t ω : ℂ) ∂ν)
          =ᵐ[gaussianField μ] (fourierCoeff μ ν χ k : (E → ℝ) → ℂ) := by
  obtain ⟨Y', hc, hm, hmod⟩ := exists_continuous_modification μ hKC hC hα hK
  exact ⟨Y', hc, fun hχ k => pathIntegral_ae_eq_fourierCoeff_of_continuous μ ν hc hm hmod hχ k⟩

end GaussianLean
