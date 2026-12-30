import GaussianLean.GaussianMeasures.KLMultivariate
import GaussianLean.Elementary.LogDivergence

/-!
# Both Kullback–Leibler divergences between Gaussian vectors are comparable with `∑ (λᵢ - 1)²`

This is the measure-level form of the comparison used throughout likelihood theory for Gaussian data: when the eigenvalues of
`Σ₀^{-1/2} Σ₁ Σ₀^{-1/2}` lie in `[a, b]`, `0 < a`, each divergence is between constant multiples of the squared Hilbert–Schmidt
norm `∑ (λᵢ - 1)²`.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory InformationTheory Matrix

variable {n : ℕ}

/-- The reverse divergence, `KL(N(0,Σ₀) ‖ N(0,Σ₁)) = ½ ∑ (λᵢ⁻¹ - 1 - log λᵢ⁻¹)`, with the same `λᵢ`. -/
theorem klDiv_multivariateGaussian_reverse (S₀ S₁ B : Matrix (Fin n) (Fin n) ℝ) (h₀ : S₀.PosDef) (h₁ : S₁.PosDef)
    (hB : IsUnit B) (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (hB0 : B * S₀ * Bᵀ = 1) (hB1 : B * S₁ * Bᵀ = diagonal lam) :
    (klDiv (multivariateGaussian 0 S₀) (multivariateGaussian 0 S₁)).toReal =
      (1 / 2) * ∑ i, ((lam i)⁻¹ - 1 - Real.log ((lam i)⁻¹)) := by
  set C : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => (Real.sqrt (lam i))⁻¹
  have hCt : Cᵀ = C := by simp [C]
  have hdiag : ∀ d : Fin n → ℝ, C * diagonal d * C = diagonal fun i => d i / lam i := by
    intro d; simp only [C, diagonal_mul_diagonal]; congr 1; funext i
    have h := hlam i
    have hs : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt h.le
    have hs0 : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    field_simp; rw [hs]; ring
  have e1 : (C * B) * S₁ * (C * B)ᵀ = 1 := by
    calc (C * B) * S₁ * (C * B)ᵀ = C * (B * S₁ * Bᵀ) * C := by
          simp only [transpose_mul, hCt, Matrix.mul_assoc]
      _ = 1 := by
          rw [hB1, hdiag, ← diagonal_one]; congr 1; funext i; exact div_self (hlam i).ne'
  have e0 : (C * B) * S₀ * (C * B)ᵀ = diagonal fun i => ((Real.toNNReal (lam i)⁻¹ : NNReal) : ℝ) := by
    calc (C * B) * S₀ * (C * B)ᵀ = C * (B * S₀ * Bᵀ) * C := by
          simp only [transpose_mul, hCt, Matrix.mul_assoc]
      _ = _ := by
          rw [hB0, ← diagonal_one, hdiag]; congr 1; funext i
          simp [(inv_pos.mpr (hlam i)).le]
  have hCu : IsUnit C := isUnit_of_congr_one (S := diagonal lam) (by
    rw [hCt, hdiag, ← diagonal_one]; congr 1; funext i; exact div_self (hlam i).ne')
  rw [klDiv_multivariateGaussian S₁ S₀ (C * B) h₁.posSemidef h₀.posSemidef (hCu.mul hB) _
    (fun i => by simpa using inv_pos.mpr (hlam i)) e1 e0]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  simp [(inv_pos.mpr (hlam i)).le]

/-- **Comparison.** If the simultaneous eigenvalues lie in `[a, b]`, both divergences lie between
`m ∑ (λᵢ - 1)²` and `M ∑ (λᵢ - 1)²`, with `m = 1/(2 max{(√b+1)², b²(√(1/a)+1)²})` and `M = 1/(2 min{a, a² b⁻¹})`. -/
theorem klDiv_multivariateGaussian_comparable (S₀ S₁ B : Matrix (Fin n) (Fin n) ℝ) (h₀ : S₀.PosDef) (h₁ : S₁.PosDef)
    (hB : IsUnit B) (lam : Fin n → ℝ) {a b : ℝ} (ha : 0 < a) (hab : ∀ i, a ≤ lam i ∧ lam i ≤ b)
    (hB0 : B * S₀ * Bᵀ = 1) (hB1 : B * S₁ * Bᵀ = diagonal lam) :
    (1 / 2) * (∑ i, (lam i - 1) ^ 2) / (Real.sqrt b + 1) ^ 2 ≤
        (klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₀)).toReal ∧
      (klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₀)).toReal ≤ (1 / 2) * (∑ i, (lam i - 1) ^ 2) / a ∧
      (1 / 2) * (∑ i, (lam i - 1) ^ 2) / (b ^ 2 * (Real.sqrt a⁻¹ + 1) ^ 2) ≤
        (klDiv (multivariateGaussian 0 S₀) (multivariateGaussian 0 S₁)).toReal ∧
      (klDiv (multivariateGaussian 0 S₀) (multivariateGaussian 0 S₁)).toReal ≤
        (1 / 2) * (∑ i, (lam i - 1) ^ 2) / (a ^ 2 * b⁻¹) := by
  have hlam : ∀ i, 0 < lam i := fun i => lt_of_lt_of_le ha (hab i).1
  have hF : (klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₀)).toReal =
      (1 / 2) * ∑ i, phi (lam i) := by
    have hl' : B * S₁ * Bᵀ = diagonal fun i => ((Real.toNNReal (lam i) : NNReal) : ℝ) := by
      rw [hB1]; congr 1; funext i; simp [(hlam i).le]
    rw [klDiv_multivariateGaussian S₀ S₁ B h₀.posSemidef h₁.posSemidef hB _ (fun i => by simpa using hlam i) hB0 hl']
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    simp [phi, (hlam i).le]
  have hR : (klDiv (multivariateGaussian 0 S₀) (multivariateGaussian 0 S₁)).toReal =
      (1 / 2) * ∑ i, phi (lam i)⁻¹ := by
    rw [klDiv_multivariateGaussian_reverse S₀ S₁ B h₀ h₁ hB lam hlam hB0 hB1]; rfl
  have s := sum_phi_comparable Finset.univ lam ha (fun i _ => hab i)
  have sR : (∑ i, (lam i - 1) ^ 2) / (b ^ 2 * (Real.sqrt a⁻¹ + 1) ^ 2) ≤ ∑ i, phi (lam i)⁻¹ ∧
      ∑ i, phi (lam i)⁻¹ ≤ (∑ i, (lam i - 1) ^ 2) / (a ^ 2 * b⁻¹) := by
    constructor
    · rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ => (phi_inv_comparable ha (hab i).1 (hab i).2).1
    · rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ => (phi_inv_comparable ha (hab i).1 (hab i).2).2
  rw [hF, hR]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left s.1 (by norm_num)
  · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left s.2 (by norm_num)
  · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left sR.1 (by norm_num)
  · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left sR.2 (by norm_num)

end GaussianLean
