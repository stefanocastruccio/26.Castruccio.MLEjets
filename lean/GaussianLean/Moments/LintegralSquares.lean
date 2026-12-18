import Mathlib

/-!
# Lower integrals of squares

Moved from `MLEJets.LkBounds` (general part). Namespace `GaussianLean.R1` kept.
* `lint_sq_le_of_abs_le`: `|h| ≤ M` gives `∫⁻ h² dμ ≤ ∫⁻ M² dμ`;
* `lintegral_mul_sq_le`: Cauchy–Schwarz for lower integrals, `(∫⁻ f g)² ≤ ∫⁻ f² ∫⁻ g²`.
-/

namespace GaussianLean.R1

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Pointwise to integral: `|h| ≤ M` gives `∫ h² dμ ≤ ∫ M² dμ`. -/
theorem lint_sq_le_of_abs_le (h M : X → ℝ) (hM : ∀ x, |h x| ≤ M x) :
    ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (M x ^ 2) ∂μ :=
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
    have := hM x; have := abs_nonneg (h x); rw [← sq_abs]; nlinarith)

/-- **Cauchy–Schwarz for lower integrals**: `(∫ f g)² ≤ ∫ f² ∫ g²`. -/
theorem lintegral_mul_sq_le {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have cs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply] at cs
  have e : ∀ h : X → ℝ≥0∞, (∫⁻ x, h x ^ (2 : ℝ) ∂μ) = ∫⁻ x, h x ^ 2 ∂μ := fun h => by
    congr 1; funext x; exact ENNReal.rpow_two (h x)
  rw [e f, e g] at cs
  calc (∫⁻ x, f x * g x ∂μ) ^ 2
      ≤ ((∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

end GaussianLean.R1
