import GaussianLean.Traces.Projections
import GaussianLean.Matrices.SimultaneousDiag

/-!
# The trace representation of Gaussian Fisher information

Let the covariance be `Σ = Φᵀ Φ` (the Gram matrix of the observation vectors, the columns of `Φ`), invertible, and let a
perturbation be `Σ[g] = Φᵀ S Φ` for a symmetric "multiplication" matrix `S`. With `Π = Φ Σ⁻¹ Φᵀ` (the orthogonal projection
onto the span of the observation vectors):
* `Π` is an orthogonal projection of trace `n`;
* `tr(Σ⁻¹ Σ[g] Σ⁻¹ Σ[g']) = tr(S Π S' Π)` (`lem:trace`): the Fisher information is `½ tr(S_a Π S_b Π)`;
* `tr(Σ⁻¹ Σ[g]) = tr(Π S)`.
-/

namespace GaussianLean

open Matrix

variable {N n : ℕ}

theorem proj_of_gram (Φ : Matrix (Fin N) (Fin n) ℝ) (h : IsUnit (Φᵀ * Φ).det) :
    let Pr := Φ * (Φᵀ * Φ)⁻¹ * Φᵀ
    Pr * Pr = Pr ∧ Prᵀ = Pr ∧ Pr.trace = n := by
  intro Pr
  have hsym : ((Φᵀ * Φ)⁻¹)ᵀ = (Φᵀ * Φ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pr]
    rw [show Φ * (Φᵀ * Φ)⁻¹ * Φᵀ * (Φ * (Φᵀ * Φ)⁻¹ * Φᵀ) = Φ * ((Φᵀ * Φ)⁻¹ * (Φᵀ * Φ)) * (Φᵀ * Φ)⁻¹ * Φᵀ by
      simp only [Matrix.mul_assoc], Matrix.nonsing_inv_mul _ h, Matrix.mul_one]
  · simp only [Pr, Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
  · simp only [Pr]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.trace_one, Fintype.card_fin]

/-- `lem:trace`: `tr(Σ⁻¹ Φᵀ S Φ Σ⁻¹ Φᵀ S' Φ) = tr(S Π S' Π)`. -/
theorem trace_rep (Φ : Matrix (Fin N) (Fin n) ℝ) (S S' : Matrix (Fin N) (Fin N) ℝ) :
    ((Φᵀ * Φ)⁻¹ * (Φᵀ * S * Φ) * (Φᵀ * Φ)⁻¹ * (Φᵀ * S' * Φ)).trace =
      (S * (Φ * (Φᵀ * Φ)⁻¹ * Φᵀ) * S' * (Φ * (Φᵀ * Φ)⁻¹ * Φᵀ)).trace := by
  set X := (Φᵀ * Φ)⁻¹ * Φᵀ
  have e1 : (Φᵀ * Φ)⁻¹ * (Φᵀ * S * Φ) * (Φᵀ * Φ)⁻¹ * (Φᵀ * S' * Φ) = X * (S * Φ * X * S' * Φ) := by
    simp only [X, Matrix.mul_assoc]
  have e2 : S * (Φ * (Φᵀ * Φ)⁻¹ * Φᵀ) * S' * (Φ * (Φᵀ * Φ)⁻¹ * Φᵀ) = (S * Φ * X * S' * Φ) * X := by
    simp only [X, Matrix.mul_assoc]
  rw [e1, e2, Matrix.trace_mul_comm]

/-- `tr(Σ⁻¹ Φᵀ S Φ) = tr(Π S)`. -/
theorem trace_rep_one (Φ : Matrix (Fin N) (Fin n) ℝ) (S : Matrix (Fin N) (Fin N) ℝ) :
    ((Φᵀ * Φ)⁻¹ * (Φᵀ * S * Φ)).trace = (Φ * (Φᵀ * Φ)⁻¹ * Φᵀ * S).trace := by
  rw [show (Φᵀ * Φ)⁻¹ * (Φᵀ * S * Φ) = ((Φᵀ * Φ)⁻¹ * Φᵀ * S) * Φ by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end GaussianLean

namespace GaussianLean

open Matrix

variable {n : ℕ}

/-- **Information of the noise variance** (`prop:nlnoise`): if `Σ ≥ σ² I` in the Loewner order, then
`tr(Σ⁻¹ Σ⁻¹) ≤ n / σ⁴`, so `I_εε = ½ tr(Σ⁻²) ≤ n / (2σ⁴)`. -/
theorem trace_inv_sq_le (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (s : ℝ) (hs : 0 < s)
    (h : (A - s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    (A⁻¹ * A⁻¹).trace ≤ n / s ^ 2 := by
  obtain ⟨hAeq, hV⟩ := real_spectral A hA
  set V : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set lam := hA.eigenvalues
  have hVt : V * Vᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    simpa [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  -- eigenvalues are at least `s`
  have hlam : ∀ i, s ≤ lam i := by
    have hc := h.conjTranspose_mul_mul_same V
    have e : Vᴴ * (A - s • 1) * V = diagonal fun i => lam i - s := by
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, hAeq]
      rw [show Vᵀ * (V * diagonal (fun i => lam i) * Vᵀ) * V = (Vᵀ * V) * diagonal (fun i => lam i) * (Vᵀ * V) by
        simp only [Matrix.mul_assoc], hV, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hV, Matrix.smul_one_eq_diagonal, ← diagonal_sub]
    rw [e] at hc
    intro i
    have := hc.diag_nonneg (i := i)
    simp at this
    linarith
  have hpos : ∀ i, 0 < lam i := fun i => lt_of_lt_of_le hs (hlam i)
  -- the inverse
  have hinv : A⁻¹ = V * diagonal (fun i => (lam i)⁻¹) * Vᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [hAeq, show V * diagonal (fun i => (lam i)⁻¹) * Vᵀ * (V * diagonal (fun i => lam i) * Vᵀ) =
      V * (diagonal (fun i => (lam i)⁻¹) * (Vᵀ * V) * diagonal (fun i => lam i)) * Vᵀ by simp only [Matrix.mul_assoc],
      hV, Matrix.mul_one, diagonal_mul_diagonal]
    rw [show (fun i => (lam i)⁻¹ * lam i) = fun _ => (1 : ℝ) from funext fun i => inv_mul_cancel₀ (hpos i).ne',
      diagonal_one, Matrix.mul_one, hVt]
  have htr : (A⁻¹ * A⁻¹).trace = ∑ i, ((lam i)⁻¹) ^ 2 := by
    rw [hinv, show V * diagonal (fun i => (lam i)⁻¹) * Vᵀ * (V * diagonal (fun i => (lam i)⁻¹) * Vᵀ) =
      V * (diagonal (fun i => (lam i)⁻¹) * (Vᵀ * V) * diagonal (fun i => (lam i)⁻¹) * Vᵀ) by
        simp only [Matrix.mul_assoc], hV, Matrix.mul_one, diagonal_mul_diagonal, Matrix.trace_mul_comm,
      Matrix.mul_assoc, hV, Matrix.mul_one, trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [htr]
  calc ∑ i, ((lam i)⁻¹) ^ 2 ≤ ∑ _i : Fin n, (s⁻¹) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact pow_le_pow_left₀ (by have := hpos i; positivity) (inv_anti₀ hs (hlam i)) 2
    _ = n / s ^ 2 := by simp [div_eq_mul_inv]

end GaussianLean
