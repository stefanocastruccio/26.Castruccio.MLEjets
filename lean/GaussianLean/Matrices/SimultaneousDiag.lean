import Mathlib

/-!
# Simultaneous diagonalization of two positive definite matrices

For real positive definite `S₀`, `S₁` there is an invertible `B` with `B S₀ Bᵀ = I` and `B S₁ Bᵀ = diag λ`, `λᵢ > 0`.
-/

namespace GaussianLean

open Matrix

variable {n : ℕ}

/-- Real spectral decomposition `A = V diag(μ) Vᵀ` with `Vᵀ V = 1`. -/
lemma real_spectral (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun i => hA.eigenvalues i) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ ∧
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  constructor
  · conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  · have := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

/-- A matrix `R` with `R S Rᵀ = 1` is invertible. -/
lemma isUnit_of_congr_one {R S : Matrix (Fin n) (Fin n) ℝ} (h : R * S * Rᵀ = 1) : IsUnit R := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  have := congrArg Matrix.det h
  rw [det_mul, det_mul, det_transpose, h0, det_one] at this
  simp at this

theorem exists_simultaneous_diag (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ) (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, IsUnit B ∧ B * S₀ * Bᵀ = 1 ∧
      ∃ lam : Fin n → ℝ, (∀ i, 0 < lam i) ∧ B * S₁ * Bᵀ = diagonal lam := by
  -- whiten `S₀`
  obtain ⟨hS₀, hV⟩ := real_spectral S₀ h₀.isHermitian
  set V : Matrix (Fin n) (Fin n) ℝ := (h₀.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set μ := h₀.isHermitian.eigenvalues
  have hμ : ∀ i, 0 < μ i := h₀.eigenvalues_pos
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => (Real.sqrt (μ i))⁻¹
  set R := D * Vᵀ
  have hR : R * S₀ * Rᵀ = 1 := by
    have hDt : Dᵀ = D := by simp [D]
    calc R * S₀ * Rᵀ = D * (Vᵀ * V) * diagonal (fun i => μ i) * (Vᵀ * V) * D := by
          rw [hS₀]; simp only [R, transpose_mul, transpose_transpose, hDt, Matrix.mul_assoc]
      _ = 1 := by
          rw [hV, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
          congr 1; funext i
          have h := hμ i
          have hs : Real.sqrt (μ i) ^ 2 = μ i := Real.sq_sqrt h.le
          have hs0 : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
          field_simp
          nlinarith [hs]
  have hRu : IsUnit R := isUnit_of_congr_one hR
  -- diagonalize `R S₁ Rᵀ`
  have hA : (R * S₁ * Rᵀ).PosDef := by
    have := h₁.mul_mul_conjTranspose_same (B := R) ?_
    · simpa [conjTranspose_eq_transpose_of_trivial] using this
    · exact (Matrix.vecMul_injective_iff_isUnit).mpr hRu
  obtain ⟨hAeq, hW⟩ := real_spectral _ hA.isHermitian
  set W : Matrix (Fin n) (Fin n) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hB0 : Wᵀ * R * S₀ * (Wᵀ * R)ᵀ = 1 := by
    calc Wᵀ * R * S₀ * (Wᵀ * R)ᵀ = Wᵀ * (R * S₀ * Rᵀ) * W := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hR, Matrix.mul_one, hW]
  refine ⟨Wᵀ * R, isUnit_of_congr_one hB0, hB0, hA.isHermitian.eigenvalues, hA.eigenvalues_pos, ?_⟩
  calc Wᵀ * R * S₁ * (Wᵀ * R)ᵀ = Wᵀ * (R * S₁ * Rᵀ) * W := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = Wᵀ * (W * diagonal (fun i => hA.isHermitian.eigenvalues i) * Wᵀ) * W := by rw [← hAeq]
    _ = (Wᵀ * W) * diagonal (fun i => hA.isHermitian.eigenvalues i) * (Wᵀ * W) := by
        simp only [Matrix.mul_assoc]
    _ = diagonal (fun i => hA.isHermitian.eigenvalues i) := by rw [hW, Matrix.one_mul, Matrix.mul_one]

end GaussianLean
