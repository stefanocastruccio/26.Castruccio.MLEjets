import GaussianLean.GaussianMeasures.LinearImage
import GaussianLean.GaussianMeasures.KLProduct
import GaussianLean.Matrices.SimultaneousDiag

/-!
# Kullback–Leibler divergence between centred multivariate Gaussian laws

If an invertible `B` simultaneously diagonalizes the covariances, `B Σ₀ Bᵀ = I` and `B Σ₁ Bᵀ = diag λ`, then
`KL(N(0,Σ₁) ‖ N(0,Σ₀)) = ½ ∑ (λᵢ - 1 - log λᵢ)`. The `λᵢ` are the eigenvalues of `Σ₀^{-1/2} Σ₁ Σ₀^{-1/2}`.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The continuous linear equivalence of `EuclideanSpace` given by an invertible matrix. -/
noncomputable def matrixEquiv (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.equivOfInverse (toEuclideanCLM (𝕜 := ℝ) B) (toEuclideanCLM (𝕜 := ℝ) B⁻¹)
    (fun x => by
      have h := congrArg (fun A => toEuclideanCLM (𝕜 := ℝ) A x)
        (Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB))
      simpa [map_mul] using h)
    (fun x => by
      have h := congrArg (fun A => toEuclideanCLM (𝕜 := ℝ) A x)
        (Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB))
      simpa [map_mul] using h)

theorem klDiv_multivariateGaussian (S₀ S₁ B : Matrix (Fin n) (Fin n) ℝ) (hS₀ : S₀.PosSemidef) (hS₁ : S₁.PosSemidef)
    (hB : IsUnit B) (lam : Fin n → ℝ≥0) (hlam : ∀ i, lam i ≠ 0)
    (h₀ : B * S₀ * Bᵀ = 1) (h₁ : B * S₁ * Bᵀ = diagonal fun i => (lam i : ℝ)) :
    (klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₀)).toReal =
      (1 / 2) * ∑ i, ((lam i : ℝ) - 1 - Real.log (lam i)) := by
  let e := (matrixEquiv B hB).toHomeomorph.toMeasurableEquiv
  have he : (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = toEuclideanCLM (𝕜 := ℝ) B := rfl
  rw [← klDiv_map_measurableEquiv _ _ e, he, map_multivariateGaussian _ _ hS₁, map_multivariateGaussian _ _ hS₀,
    h₀, h₁]
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ) = diagonal fun i => ((1 : ℝ≥0) : ℝ) := by
    simp [Matrix.diagonal_one]
  rw [hone, multivariateGaussian_diagonal, multivariateGaussian_diagonal]
  rw [← MeasurableEquiv.coe_toLp, klDiv_map_measurableEquiv, toReal_klDiv_pi_gaussianReal_centred _ _ hlam (fun _ => one_ne_zero)]
  simp

/-- **Kullback–Leibler divergence between centred multivariate Gaussian laws.** For positive definite covariances there
are positive numbers `λᵢ` (the eigenvalues of `Σ₀^{-1/2} Σ₁ Σ₀^{-1/2}`, realised by an invertible `B` with `B Σ₀ Bᵀ = I`,
`B Σ₁ Bᵀ = diag λ`) such that `KL(N(0,Σ₁) ‖ N(0,Σ₀)) = ½ ∑ (λᵢ - 1 - log λᵢ)`. -/
theorem klDiv_multivariateGaussian_posDef (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ) (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) :
    ∃ lam : Fin n → ℝ, (∀ i, 0 < lam i) ∧
      (∃ B : Matrix (Fin n) (Fin n) ℝ, IsUnit B ∧ B * S₀ * Bᵀ = 1 ∧ B * S₁ * Bᵀ = diagonal lam) ∧
      (klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₀)).toReal =
        (1 / 2) * ∑ i, (lam i - 1 - Real.log (lam i)) := by
  obtain ⟨B, hB, hB0, lam, hlam, hB1⟩ := exists_simultaneous_diag S₀ S₁ h₀ h₁
  refine ⟨lam, hlam, ⟨B, hB, hB0, hB1⟩, ?_⟩
  have h₁' : B * S₁ * Bᵀ = diagonal fun i => ((Real.toNNReal (lam i) : ℝ≥0) : ℝ) := by
    rw [hB1]; congr 1; funext i; simp [(hlam i).le]
  rw [klDiv_multivariateGaussian S₀ S₁ B h₀.posSemidef h₁.posSemidef hB _
    (fun i => by simpa using hlam i) hB0 h₁']
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  simp [(hlam i).le]

end GaussianLean
