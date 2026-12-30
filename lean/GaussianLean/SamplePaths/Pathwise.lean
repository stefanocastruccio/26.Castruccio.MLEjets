import Mathlib
import GaussianLean.SamplePaths.SpectralCov
/-!
# Pathwise integrals of a measurable modification equal the mean-square integrals (sample-path layer, part 7)

Let `Y' : E → Ω → ℝ` (`Ω = E → ℝ`, `P = gaussianField μ`) be a **modification** of the coordinate process
(`Y' t = Y(t)` `P`-a.s. for each `t`) that is **jointly measurable** in `(t, ω)`, e.g. a modification with
continuous paths (`stronglyMeasurable_uncurry_of_continuous`). Then for every `ν`-integrable weight `a`, the
pathwise integral `∫ a(t) Y'(t, ω) dν(t)` equals the mean-square integral `X_a` of `SPComplexCoeff`, `P`-a.s.

* `pathIntegral_ae_eq_fieldIntegralC`;
* `pathIntegral_ae_eq_fourierCoeff`: for the paper's coefficients,
  `∫ χ(t) e^{-i⟪k,t⟫} Y'(t, ω) dt = X_k(ω)` for `P`-a.e. `ω`;
* `stronglyMeasurable_uncurry_of_continuous`: a modification with continuous paths and measurable
  coordinates is jointly measurable, so the above applies to it (`pathIntegral_ae_eq_fourierCoeff_of_continuous`).

Proof: `Z(ω) = ∫ a(t) Y'(t, ω) dν(t)` is integrable (Fubini, `E|Y(t)| ≤ 1 + K(0)`), and for every measurable `A`,
`∫_A Z dP = ∫ a(t) ∫_A Y(t) dP dν(t) = ⟪1_A, X_a⟫ = ∫_A X_a dP`; hence `Z = X_a` a.e.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E] (μ : Measure E) [IsFiniteMeasure μ]
  (ν : Measure E) [SFinite ν]

lemma integral_abs_eval_le (t : E) :
    ∫ ω, |ω t| ∂(gaussianField μ) ≤ 1 + spectralCov μ 0 := by
  have hsq : Integrable (fun ω : E → ℝ => (ω t) ^ 2) (gaussianField μ) :=
    (memLp_eval_gaussianField μ t).integrable_sq
  have h2 : ∫ ω, (ω t) ^ 2 ∂(gaussianField μ) = spectralCov μ 0 := by
    have := integral_mul_eval_gaussianField μ t t
    rw [sub_self] at this; simpa [sq] using this
  calc ∫ ω, |ω t| ∂(gaussianField μ) ≤ ∫ ω, (1 + (ω t) ^ 2) ∂(gaussianField μ) := by
        refine integral_mono ((memLp_eval_gaussianField μ t).integrable one_le_two).abs
          ((integrable_const 1).add hsq) fun ω => ?_
        nlinarith [sq_nonneg (|ω t| - 1), sq_abs (ω t), abs_nonneg (ω t)]
    _ = 1 + spectralCov μ 0 := by
        rw [integral_add (integrable_const 1) hsq, h2]; simp

variable {Y' : E → (E → ℝ) → ℝ} (hmeas : StronglyMeasurable (Function.uncurry Y'))
  (hmod : ∀ t, Y' t =ᵐ[gaussianField μ] fun ω => ω t)
include hmeas hmod

lemma integrable_pathIntegrand {a : E → ℂ} (ha : Integrable a ν) :
    Integrable (fun p : (E → ℝ) × E => a p.2 * (Y' p.2 p.1 : ℂ)) ((gaussianField μ).prod ν) := by
  have hm : AEStronglyMeasurable (fun p : (E → ℝ) × E => a p.2 * (Y' p.2 p.1 : ℂ))
      ((gaussianField μ).prod ν) := by
    refine ha.aestronglyMeasurable.comp_snd.mul ?_
    have : StronglyMeasurable fun p : (E → ℝ) × E => Y' p.2 p.1 :=
      hmeas.comp_measurable measurable_swap
    exact (Complex.continuous_ofReal.comp_stronglyMeasurable this).aestronglyMeasurable
  rw [integrable_prod_iff' hm]
  constructor
  · refine Filter.Eventually.of_forall fun t => ?_
    have hY : Integrable (Y' t) (gaussianField μ) :=
      ((memLp_eval_gaussianField μ t).integrable one_le_two).congr (hmod t).symm
    exact hY.ofReal.const_mul (a t)
  · refine Integrable.mono' (ha.norm.mul_const (1 + spectralCov μ 0)) ?_
      (Filter.Eventually.of_forall fun t => ?_)
    · exact hm.norm.prod_swap.integral_prod_right'
    · have h1 : ∫ ω, ‖a t * (Y' t ω : ℂ)‖ ∂(gaussianField μ) = ‖a t‖ * ∫ ω, |ω t| ∂(gaussianField μ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hmod t] with ω h
        rw [norm_mul, Complex.norm_real, h, Real.norm_eq_abs]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), h1]
      exact mul_le_mul_of_nonneg_left (integral_abs_eval_le μ t) (norm_nonneg _)

lemma setIntegral_fieldIntegralC {a : E → ℂ} (ha : Integrable a ν) {A : Set (E → ℝ)}
    (hA : MeasurableSet A) :
    ∫ ω in A, fieldIntegralC μ ν a ω ∂(gaussianField μ) =
      ∫ t, a t * ∫ ω in A, ((ω t : ℝ) : ℂ) ∂(gaussianField μ) ∂ν := by
  rw [← L2.inner_indicatorConstLp_one hA (measure_ne_top _ _), fieldIntegralC,
    ← integral_inner (integrable_fieldIntegrandC μ ν ha)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [inner_smul_right]
  rw [L2.inner_indicatorConstLp_one]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (fieldL2C_ae μ t)] with ω h
  rw [h]

/-- **Pathwise = mean-square**: for a jointly measurable modification `Y'`,
`∫ a(t) Y'(t, ω) dν(t) = X_a(ω)` for `P`-a.e. `ω`. -/
theorem pathIntegral_ae_eq_fieldIntegralC {a : E → ℂ} (ha : Integrable a ν) :
    (fun ω => ∫ t, a t * (Y' t ω : ℂ) ∂ν) =ᵐ[gaussianField μ] (fieldIntegralC μ ν a : (E → ℝ) → ℂ) := by
  set P := gaussianField μ
  have hF := integrable_pathIntegrand μ ν hmeas hmod ha
  have hZ : Integrable (fun ω => ∫ t, a t * (Y' t ω : ℂ) ∂ν) P := hF.integral_prod_left
  have hX : Integrable (fieldIntegralC μ ν a : (E → ℝ) → ℂ) P :=
    (Lp.memLp (fieldIntegralC μ ν a)).integrable one_le_two
  have hdiff := ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (μ := P)
    (f := fun ω => (∫ t, a t * (Y' t ω : ℂ) ∂ν) - fieldIntegralC μ ν a ω)
    (fun s _ _ => (hZ.sub hX).integrableOn) (fun A hA _ => ?_)
  · filter_upwards [hdiff] with ω h
    exact sub_eq_zero.1 h
  · rw [integral_sub hZ.integrableOn hX.integrableOn, setIntegral_fieldIntegralC μ ν hmeas hmod ha hA,
      sub_eq_zero]
    have hFA : Integrable (Function.uncurry fun ω t => a t * (Y' t ω : ℂ)) ((P.restrict A).prod ν) := by
      rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict]
      exact hF.restrict
    rw [integral_integral_swap hFA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hmod t)] with ω h
    rw [h]

/-- **The paper's coefficients**: `∫ χ(t) e^{-i⟪k,t⟫} Y'(t, ω) dν(t) = X_k(ω)` for `P`-a.e. `ω`. -/
theorem pathIntegral_ae_eq_fourierCoeff {χ : E → ℝ} (hχ : Integrable χ ν) (k : E) :
    (fun ω => ∫ t, (χ t : ℂ) * Complex.exp (-(⟪k, t⟫_ℝ : ℂ) * I) * (Y' t ω : ℂ) ∂ν)
      =ᵐ[gaussianField μ] (fourierCoeff μ ν χ k : (E → ℝ) → ℂ) :=
  pathIntegral_ae_eq_fieldIntegralC μ ν hmeas hmod (integrable_coeffWeight hχ k)

omit hmeas hmod in
/-- A process with continuous paths and measurable coordinates is jointly measurable. -/
lemma stronglyMeasurable_uncurry_of_continuous (hcont : ∀ ω, Continuous fun t => Y' t ω)
    (hm : ∀ t, Measurable (Y' t)) : StronglyMeasurable (Function.uncurry Y') :=
  stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hcont fun t => (hm t).stronglyMeasurable

end GaussianLean

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E] (μ : Measure E) [IsFiniteMeasure μ]
  (ν : Measure E) [SFinite ν]

/-- **Continuous modification**: if `Y'` has continuous paths, measurable coordinates and is a modification of
`Y`, its pathwise tapered Fourier coefficients equal the mean-square ones a.s. -/
theorem pathIntegral_ae_eq_fourierCoeff_of_continuous {Y' : E → (E → ℝ) → ℝ}
    (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField μ] fun ω => ω t) {χ : E → ℝ} (hχ : Integrable χ ν) (k : E) :
    (fun ω => ∫ t, (χ t : ℂ) * Complex.exp (-(⟪k, t⟫_ℝ : ℂ) * I) * (Y' t ω : ℂ) ∂ν)
      =ᵐ[gaussianField μ] (fourierCoeff μ ν χ k : (E → ℝ) → ℂ) :=
  pathIntegral_ae_eq_fourierCoeff μ ν (stronglyMeasurable_uncurry_of_continuous hcont hm) hmod hχ k

end GaussianLean
