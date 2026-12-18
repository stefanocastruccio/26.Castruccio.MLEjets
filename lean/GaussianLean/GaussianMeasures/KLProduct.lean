import GaussianLean.GaussianMeasures.KLReal
import GaussianLean.GaussianMeasures.KLMap

/-!
# Kullback–Leibler divergence between Gaussian vectors with independent coordinates

For independent centred coordinates with variances `a i` and `b i`,
`KL = ∑ ½ (a i / b i - 1 - log (a i / b i))`: the eigenvalue form of the Gaussian divergence.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

theorem klDiv_pi_gaussianReal {n : ℕ} (m m' : Fin n → ℝ) (va vb : Fin n → ℝ≥0)
    (ha : ∀ i, va i ≠ 0) (hb : ∀ i, vb i ≠ 0) :
    klDiv (Measure.pi fun i => gaussianReal (m i) (va i)) (Measure.pi fun i => gaussianReal (m' i) (vb i)) =
      ∑ i, ENNReal.ofReal ((1 / 2) * ((va i : ℝ) / vb i - 1 - Real.log ((va i : ℝ) / vb i) + (m i - m' i) ^ 2 / vb i)) := by
  rw [klDiv_pi_fin]
  exact Finset.sum_congr rfl fun i _ => klDiv_gaussianReal (ha i) (hb i)

/-- Centred case, as a real number: `KL = ½ ∑ φ(a i / b i)`, `φ(x) = x - 1 - log x`. -/
theorem toReal_klDiv_pi_gaussianReal_centred {n : ℕ} (va vb : Fin n → ℝ≥0)
    (ha : ∀ i, va i ≠ 0) (hb : ∀ i, vb i ≠ 0) :
    (klDiv (Measure.pi fun i => gaussianReal 0 (va i)) (Measure.pi fun i => gaussianReal 0 (vb i))).toReal =
      (1 / 2) * ∑ i, ((va i : ℝ) / vb i - 1 - Real.log ((va i : ℝ) / vb i)) := by
  rw [klDiv_pi_gaussianReal (fun _ => 0) (fun _ => 0) va vb ha hb, ENNReal.toReal_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpos : 0 < (va i : ℝ) / vb i := by
      have := (ha i); have := (hb i); positivity
    rw [ENNReal.toReal_ofReal]
    · simp
    · have := Real.log_le_sub_one_of_pos hpos
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
      nlinarith
  · intro i _; exact ENNReal.ofReal_ne_top

end GaussianLean
