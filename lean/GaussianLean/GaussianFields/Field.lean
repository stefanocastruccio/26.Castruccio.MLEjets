import Mathlib
import GaussianLean.GaussianFields.Kernel
import GaussianLean.GaussianFields.Law
/-!
# The stationary Gaussian random field with spectral measure `μ` (model layer, part A.2)

For a finite spectral measure `μ` on `E` (in the paper `E = ℝ^d = EuclideanSpace ℝ (Fin d)` and `μ = f dω`,
see `spectralMeasure`), `gaussianField μ` is the law on the path space `E → ℝ` (product σ-algebra; this is
`Microergodic.Path d` for `E = Freq d`) of the centered Gaussian field `Y` with covariance
`E[Y(s) Y(t)] = K(s - t) = ∫ cos⟪ω, s - t⟫ dμ`.

* `isGaussianProcess_gaussianField`: the coordinate process is a Gaussian process (Mathlib `IsGaussianProcess`);
* `hasLaw_restrict_gaussianField`: its finite-dimensional laws are `multivariateGaussian 0 [K(t_j - t_k)]`;
* `integral_eval_gaussianField`, `covariance_eval_gaussianField`, `integral_mul_eval_gaussianField`:
  mean `0`, covariance `K(s - t)`, which equals `⟪e_s, e_t⟫_{L²(μ)}` (`covariance_eval_eq_inner`);
* `map_translate_gaussianField` (**stationarity**): the law is invariant under all translations;
* `eq_gaussianField_of_covariance`: uniqueness of the law with these moments.
-/

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E]

/-- The stationary covariance kernel `(s, t) ↦ K(s - t)`. -/
noncomputable def stationaryKernel (μ : Measure E) (s t : E) : ℝ := spectralCov μ (s - t)

lemma isPSDKernel_stationaryKernel (μ : Measure E) [IsFiniteMeasure μ] :
    IsPSDKernel (stationaryKernel μ) :=
  fun I => posSemidef_spectralCov μ (fun i : I => (i : E))

/-- **The law of the stationary Gaussian field** with spectral measure `μ`, on path space `E → ℝ`. -/
noncomputable def gaussianField (μ : Measure E) [IsFiniteMeasure μ] : Measure (E → ℝ) :=
  gaussLaw (stationaryKernel μ) (isPSDKernel_stationaryKernel μ)

variable (μ : Measure E) [IsFiniteMeasure μ]

instance isProbabilityMeasure_gaussianField : IsProbabilityMeasure (gaussianField μ) := by
  unfold gaussianField; infer_instance

/-- The finite-dimensional laws: `(Y(t))_{t ∈ I} ∼ N(0, [K(s - t)]_{s,t ∈ I})`. -/
theorem hasLaw_restrict_gaussianField (I : Finset E) :
    HasLaw (fun ω : E → ℝ => I.restrict ω) (gaussFDD (stationaryKernel μ) I) (gaussianField μ) :=
  hasLaw_restrict_gaussLaw _ I

/-- The coordinate process `Y(t)(ω) = ω t` is a Gaussian process. -/
theorem isGaussianProcess_gaussianField :
    IsGaussianProcess (fun t (ω : E → ℝ) => ω t) (gaussianField μ) := by
  exact isGaussianProcess_gaussLaw _

theorem integral_eval_gaussianField (t : E) : ∫ ω, ω t ∂(gaussianField μ) = 0 := by
  exact integral_eval_gaussLaw _ t

/-- `cov[Y(s), Y(t)] = K(s - t)`. -/
theorem covariance_eval_gaussianField (s t : E) :
    cov[fun ω : E → ℝ => ω s, fun ω => ω t; gaussianField μ] = spectralCov μ (s - t) := by
  exact covariance_eval_gaussLaw _ s t

/-- `E[Y(s) Y(t)] = K(s - t)`. -/
theorem integral_mul_eval_gaussianField (s t : E) :
    ∫ ω, ω s * ω t ∂(gaussianField μ) = spectralCov μ (s - t) := by
  exact integral_mul_eval_gaussLaw _ s t

/-- **Key identity** `E[Y(s) Y(t)] = K(s - t) = ⟪e_s, e_t⟫_{L²(μ)}`. -/
theorem integral_mul_eval_eq_inner (s t : E) :
    ∫ ω, ω s * ω t ∂(gaussianField μ) = ⟪spectralVec μ s, spectralVec μ t⟫_ℝ := by
  rw [integral_mul_eval_gaussianField, real_inner_spectralVec]

/-- **Uniqueness**: a law on `E → ℝ` under which the coordinates form a centered Gaussian process with covariance
`K(s - t)` is `gaussianField μ`. -/
theorem eq_gaussianField_of_covariance {Q : Measure (E → ℝ)}
    (h1 : IsGaussianProcess (fun t (ω : E → ℝ) => ω t) Q) (h2 : ∀ t, ∫ ω, ω t ∂Q = 0)
    (h3 : ∀ s t, cov[fun ω : E → ℝ => ω s, fun ω => ω t; Q] = spectralCov μ (s - t)) :
    Q = gaussianField μ := by
  exact eq_gaussLaw_of_covariance _ h1 h2 h3

/-- The translation `(τ_h ω)(t) = ω(t + h)` of paths. -/
def translate (h : E) (ω : E → ℝ) : E → ℝ := fun t => ω (t + h)

lemma measurable_translate (h : E) : Measurable (translate h : (E → ℝ) → E → ℝ) :=
  measurable_pi_iff.2 fun t => measurable_pi_apply (t + h)

/-- **Stationarity**: the law of the field is invariant under translations. -/
theorem map_translate_gaussianField (h : E) : (gaussianField μ).map (translate h) = gaussianField μ := by
  have hm := measurable_translate (E := E) h
  have hG := isGaussianProcess_gaussianField μ
  refine eq_gaussianField_of_covariance μ ⟨fun I => ?_⟩ (fun t => ?_) (fun s t => ?_)
  · have h' := (hG.comp_right (· + h)).hasGaussianLaw I
    have hr : Measurable (fun ω : E → ℝ => I.restrict ((fun t (ω : E → ℝ) => ω t) · ω)) :=
      Finset.measurable_restrict I
    refine ⟨hr.aemeasurable, ?_⟩
    rw [Measure.map_map hr hm]
    exact h'.isGaussian_map
  · rw [integral_map hm.aemeasurable (measurable_pi_apply t).aestronglyMeasurable]
    exact integral_eval_gaussianField μ (t + h)
  · rw [covariance_map (measurable_pi_apply s).aestronglyMeasurable
      (measurable_pi_apply t).aestronglyMeasurable hm.aemeasurable]
    rw [show (fun ω : E → ℝ => ω s) ∘ translate h = fun ω => ω (s + h) from rfl,
      show (fun ω : E → ℝ => ω t) ∘ translate h = fun ω => ω (t + h) from rfl,
      covariance_eval_gaussianField, add_sub_add_right_eq_sub]

/-- Stationarity in terms of finite-dimensional laws: `(Y(t + h))_{t ∈ I}` has the same law as `(Y(t))_{t ∈ I}`. -/
theorem measurePreserving_translate (h : E) :
    MeasurePreserving (translate h) (gaussianField μ) (gaussianField μ) :=
  ⟨measurable_translate h, map_translate_gaussianField μ h⟩

end GaussianLean
