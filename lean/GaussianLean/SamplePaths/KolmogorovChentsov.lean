import Mathlib
import GaussianLean.SamplePaths.KCProbability
import GaussianLean.SamplePaths.Continuity
/-!
# Kolmogorov–Chentsov, part 3: finite-dimensional index spaces; discharging `KolmogorovChentsovStatement`

* `exists_continuous_modification_of_finiteDimensional`: the Kolmogorov–Chentsov theorem for a real process indexed
  by a finite-dimensional real normed space `E` (transferred from `Fin d → ℝ` through a linear isomorphism);
* `kolmogorovChentsovStatement`: `KolmogorovChentsovStatement E` holds for every finite-dimensional real inner
  product space `E` (in particular `EuclideanSpace ℝ (Fin d)`);
* `exists_continuous_modification_gaussianField`, `exists_continuous_modification_fourierCoeff_gaussianField`:
  the results of `SPContinuity` with the Kolmogorov–Chentsov hypothesis discharged.

(The finite-dimensionality assumption is necessary: for infinite-dimensional `E`, `finrank ℝ E = 0` and the
statement would fail, e.g. for the isonormal process on a Hilbert space.)
-/

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

namespace GaussianLean

/-- **Kolmogorov–Chentsov theorem** for a real process indexed by a finite-dimensional real normed space. -/
theorem exists_continuous_modification_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : E → Ω → ℝ} {p q : ℝ} {M : ℝ≥0} (hX : IsKolmogorovProcess X P p q M)
    (hdq : (Module.finrank ℝ E : ℝ) < q) :
    ∃ X' : E → Ω → ℝ, (∀ ω, Continuous fun t => X' t ω) ∧ (∀ t, Measurable (X' t)) ∧
      ∀ t, X' t =ᵐ[P] X t := by
  set d := Module.finrank ℝ E
  let L : (Fin d → ℝ) ≃L[ℝ] E :=
    ((Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv).symm
  set Y : (Fin d → ℝ) → Ω → ℝ := fun x => X (L x)
  have hq : 0 < q := hX.q_pos
  have hmeas : ∀ x, Measurable (Y x) := fun x => hX.measurable (L x)
  have hkol : ∀ s t, ∫⁻ ω, edist (Y s ω) (Y t ω) ^ p ∂P ≤ (M * ‖(L : (Fin d → ℝ) →L[ℝ] E)‖₊ ^ q : ℝ≥0) *
      edist s t ^ q := by
    intro s t
    refine (hX.kolmogorovCondition (L s) (L t)).trans ?_
    have hL : edist (L s) (L t) ≤ ‖(L : (Fin d → ℝ) →L[ℝ] E)‖₊ * edist s t :=
      (L : (Fin d → ℝ) →L[ℝ] E).lipschitzWith.edist_le_mul s t
    calc (M : ℝ≥0∞) * edist (L s) (L t) ^ q
        ≤ M * ((‖(L : (Fin d → ℝ) →L[ℝ] E)‖₊ : ℝ≥0∞) * edist s t) ^ q := by
          gcongr
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.coe_rpow_of_nonneg _ hq.le,
            ENNReal.coe_mul, mul_assoc]
  obtain ⟨Y', hcont, hm, hmod⟩ := exists_continuous_modification_pi hmeas hkol hX.p_pos hdq
  refine ⟨fun t => Y' (L.symm t), fun ω => (hcont ω).comp L.symm.continuous, fun t => hm _,
    fun t => ?_⟩
  have := hmod (L.symm t)
  simpa [Y] using this

/-- **`KolmogorovChentsovStatement E` holds for every finite-dimensional real inner product space `E`.** -/
theorem kolmogorovChentsovStatement.{u, v} (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : KolmogorovChentsovStatement.{u} E := by
  intro Ω _ P _ X p q M hX hdq
  exact exists_continuous_modification_of_finiteDimensional hX hdq

/-- The case used: `ℝ^d`. -/
theorem kolmogorovChentsovStatement_euclidean.{u} (d : ℕ) :
    KolmogorovChentsovStatement.{u} (EuclideanSpace ℝ (Fin d)) :=
  kolmogorovChentsovStatement _

section Gaussian

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [FiniteDimensional ℝ E] (μ : Measure E) [IsFiniteMeasure μ]

/-- **Continuous modification of the Gaussian field** (no Kolmogorov–Chentsov hypothesis). -/
theorem exists_continuous_modification_gaussianField {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hK : ∀ x, 2 * (spectralCov μ 0 - spectralCov μ x) ≤ C * ‖x‖ ^ α) :
    ∃ Y' : E → (E → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      ∀ t, Y' t =ᵐ[gaussianField μ] fun ω => ω t :=
  exists_continuous_modification μ (kolmogorovChentsovStatement E) hC hα hK

/-- **Pathwise = mean-square Fourier coefficients for a continuous modification** (no Kolmogorov–Chentsov
hypothesis). -/
theorem exists_continuous_modification_fourierCoeff_gaussianField [SecondCountableTopology E]
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hK : ∀ x, 2 * (spectralCov μ 0 - spectralCov μ x) ≤ C * ‖x‖ ^ α) (ν : Measure E) [SFinite ν] :
    ∃ Y' : E → (E → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧
      ∀ {χ : E → ℝ}, Integrable χ ν → ∀ k : E,
        (fun ω => ∫ t, (χ t : ℂ) * Complex.exp (-(⟪k, t⟫_ℝ : ℂ) * I) * (Y' t ω : ℂ) ∂ν)
          =ᵐ[gaussianField μ] (fourierCoeff μ ν χ k : (E → ℝ) → ℂ) :=
  exists_continuous_modification_fourierCoeff μ (kolmogorovChentsovStatement E) hC hα hK ν

end Gaussian

end GaussianLean
