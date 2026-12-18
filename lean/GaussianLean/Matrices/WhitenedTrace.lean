import GaussianLean.Matrices.Whitening
import GaussianLean.Matrices.SimultaneousDiag

/-!
# Whitened traces, spectral brackets, polarization of limits

* `trace_inv_mul_sub_one_sq`: for a whitening `BSBᵀ = I`, `tr((S⁻¹S' - I)²) = tr((BS'Bᵀ - I)²)`.
* `congr_apply_self`: `(BSBᵀ)ᵢᵢ = bᵢᵀSbᵢ`, `bᵢ` the `i`-th row of `B`.
* `exists_whiten_diag_bracket`: for positive definite `S₀, S₁` with the Loewner bracket `cS₀ ≤ S₁ ≤ CS₀` there are
  `B`, `λ` with `BS₀Bᵀ = I`, `BS₁Bᵀ = diag λ`, `λᵢ ∈ [c,C]` and `∑(λᵢ-1)² = tr((S₀⁻¹S₁ - I)²)`;
  `trace_inv_mul_sub_one_sq_nonneg`: this trace is `≥ 0`.
* `tendsto_zero_of_quad_tendsto`: symmetric matrices `Aₙ` with `vᵀAₙv → 0` for every `v` tend to `0` (polarization).
-/

namespace GaussianLean

open Matrix Filter Topology

variable {k : ℕ}

/-- For a whitening `BSBᵀ = I`, `tr((S⁻¹S' - I)²) = tr((BS'Bᵀ - I)²)`. -/
lemma trace_inv_mul_sub_one_sq {S S' B : Matrix (Fin k) (Fin k) ℝ} (h : B * S * Bᵀ = 1) :
    ((S⁻¹ * S' - 1) * (S⁻¹ * S' - 1)).trace = ((B * S' * Bᵀ - 1) * (B * S' * Bᵀ - 1)).trace := by
  have e1 : ∀ X : Matrix (Fin k) (Fin k) ℝ, (X - 1) * (X - 1) = X * X - X - X + 1 := by
    intro X; noncomm_ring
  rw [e1, e1]
  simp only [trace_add, trace_sub]
  have h2 := trace_whiten₂ (S₁ := S') (S₂ := S') h
  rw [show S⁻¹ * S' * S⁻¹ * S' = S⁻¹ * S' * (S⁻¹ * S') by simp only [Matrix.mul_assoc]] at h2
  rw [h2, trace_whiten h]

lemma trace_diagonal_sub_one_sq (lam : Fin k → ℝ) :
    ((diagonal lam - 1) * (diagonal lam - 1)).trace = ∑ i, (lam i - 1) ^ 2 := by
  have e : diagonal lam - 1 = diagonal (fun i => lam i - 1) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  rw [e, diagonal_mul_diagonal, trace_diagonal]; simp [sq]

/-- `(BSBᵀ)ᵢᵢ = bᵢᵀSbᵢ` with `bᵢ` the `i`-th row of `B`. -/
lemma congr_apply_self (B S : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) :
    (B * S * Bᵀ) i i = B i ⬝ᵥ (S *ᵥ B i) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum]

/-- **Spectral bracket by simultaneous diagonalization.** For positive definite `S₀, S₁` with
`c xᵀS₀x ≤ xᵀS₁x ≤ C xᵀS₀x` for all `x`, there are an invertible `B` and `λ` with `BS₀Bᵀ = I`, `BS₁Bᵀ = diag λ`,
`λᵢ ∈ [c,C]` and `∑(λᵢ-1)² = tr((S₀⁻¹S₁ - I)²)`. -/
theorem exists_whiten_diag_bracket {S₀ S₁ : Matrix (Fin k) (Fin k) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) {c C : ℝ}
    (hbr : ∀ x, c * (x ⬝ᵥ (S₀ *ᵥ x)) ≤ x ⬝ᵥ (S₁ *ᵥ x) ∧ x ⬝ᵥ (S₁ *ᵥ x) ≤ C * (x ⬝ᵥ (S₀ *ᵥ x))) :
    ∃ (B : Matrix (Fin k) (Fin k) ℝ) (lam : Fin k → ℝ), IsUnit B ∧ B * S₀ * Bᵀ = 1 ∧
      B * S₁ * Bᵀ = diagonal lam ∧ (∀ i, c ≤ lam i ∧ lam i ≤ C) ∧
      ∑ i, (lam i - 1) ^ 2 = ((S₀⁻¹ * S₁ - 1) * (S₀⁻¹ * S₁ - 1)).trace := by
  obtain ⟨B, hB, hB0, lam, -, hB1⟩ := exists_simultaneous_diag S₀ S₁ h₀ h₁
  refine ⟨B, lam, hB, hB0, hB1, fun i => ?_, ?_⟩
  · have e0 : B i ⬝ᵥ (S₀ *ᵥ B i) = 1 := by rw [← congr_apply_self, hB0, one_apply_eq]
    have e1 : B i ⬝ᵥ (S₁ *ᵥ B i) = lam i := by rw [← congr_apply_self, hB1, diagonal_apply_eq]
    have := hbr (B i)
    rw [e0, e1] at this
    simpa using this
  · rw [trace_inv_mul_sub_one_sq hB0, hB1, trace_diagonal_sub_one_sq]

/-- `tr((S₀⁻¹S₁ - I)²) ≥ 0` for positive definite `S₀, S₁`. -/
lemma trace_inv_mul_sub_one_sq_nonneg {S₀ S₁ : Matrix (Fin k) (Fin k) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) :
    0 ≤ ((S₀⁻¹ * S₁ - 1) * (S₀⁻¹ * S₁ - 1)).trace := by
  obtain ⟨B, hB, hB0, lam, -, hB1⟩ := exists_simultaneous_diag S₀ S₁ h₀ h₁
  rw [trace_inv_mul_sub_one_sq hB0, hB1, trace_diagonal_sub_one_sq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- **Polarization of limits.** Symmetric matrices `Aₙ` with `vᵀAₙv → 0` for every `v` tend to `0`. -/
theorem tendsto_zero_of_quad_tendsto {q : ℕ} {A : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hs : ∀ n i j, A n i j = A n j i) (h : ∀ v : Fin q → ℝ, Tendsto (fun n => v ⬝ᵥ (A n *ᵥ v)) atTop (𝓝 0)) :
    Tendsto A atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  set x : Fin q → ℝ := Pi.single i 1
  set y : Fin q → ℝ := Pi.single j 1
  have key : ∀ n, A n i j = ((x + y) ⬝ᵥ (A n *ᵥ (x + y)) - (x - y) ⬝ᵥ (A n *ᵥ (x - y))) / 4 := by
    intro n
    have hxy : x ⬝ᵥ (A n *ᵥ y) = A n i j := by simp [x, y, mulVec_single]
    have hyx : y ⬝ᵥ (A n *ᵥ x) = A n j i := by simp [x, y, mulVec_single]
    simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    rw [hxy, hyx, hs n j i]; ring
  have := ((h (x + y)).sub (h (x - y))).div_const 4
  simp only [sub_zero, zero_div] at this
  simpa [key] using this

end GaussianLean
