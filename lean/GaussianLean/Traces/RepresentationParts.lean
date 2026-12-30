import GaussianLean.Traces.TraceRepresentation

/-!
# Representation (`lem:tr-rep`(a)), matrix part

The observation vectors `v_k` are the columns of `Φ` (an `N × n` matrix; in the paper they live in `L²(f₀) ⊕ ℓ²`, used only
through their Gram matrix and the compressions below, so the finite-dimensional form is faithful), `Σ₀ = Φᵀ Φ` their Gram
matrix, `M[G] = Φᵀ G Φ` for a symmetric `G`, `Π = Φ Σ₀⁻¹ Φᵀ`. Let `W` be a symmetric inverse square root of `Σ₀`
(`W Σ₀ W = 1`; one exists when `Σ₀` is positive definite, `exists_inv_sqrt`), and `φ = Φ W` (`φᵢ = ∑ₖ (Σ₀^{-1/2})_{ik} v_k`).
Then (`tr_rep_a`):
* `φ` is an orthonormal basis of `V = range Π`: `φᵀ φ = 1`, `Π = φ φᵀ`, `Π φ = φ`;
* `Σ₀^{-1/2} M[G] Σ₀^{-1/2}` is the matrix of `Π G Π` in the basis `φ`: `φᵀ (Π G Π) φ = W M[G] W`;
* `tr(Σ₀⁻¹ M[G]) = tr(Π G Π)` and `tr(Σ₀⁻¹ M[G] Σ₀⁻¹ M[G']) = tr(Π G Π G')`;
* `Σ_p = Σ₀ + M[R_p] = Σ₀^{1/2} (I + E_p) Σ₀^{1/2}` with `Σ₀^{1/2} = W⁻¹` and `E_p = W M[R_p] W`.
-/

namespace GaussianLean

open Matrix

variable {N n : ℕ}

/-- A positive definite matrix has a symmetric inverse square root. -/
theorem exists_inv_sqrt (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    ∃ W : Matrix (Fin n) (Fin n) ℝ, Wᵀ = W ∧ W * S * W = 1 := by
  obtain ⟨hSeq, hV⟩ := real_spectral S hS.isHermitian
  set V : Matrix (Fin n) (Fin n) ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set lam := hS.isHermitian.eigenvalues
  have hlam : ∀ i, 0 < lam i := hS.eigenvalues_pos
  have hVV : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => (Real.sqrt (lam i))⁻¹
  refine ⟨V * D * Vᵀ, ?_, ?_⟩
  · simp [D, Matrix.transpose_mul, Matrix.mul_assoc]
  · have hDlD : D * diagonal (fun i => lam i) * D = 1 := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i
      have h := hlam i
      have hs : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt h.le
      have hs0 : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      field_simp
      linarith
    rw [hSeq]
    calc V * D * Vᵀ * (V * diagonal (fun i => lam i) * Vᵀ) * (V * D * Vᵀ)
        = V * D * (Vᵀ * V) * diagonal (fun i => lam i) * (Vᵀ * V) * D * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (D * diagonal (fun i => lam i) * D) * Vᵀ := by rw [hV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hDlD, Matrix.mul_one, hVV]

/-- **`lem:tr-rep`(a), matrix part.** See the module docstring. -/
theorem tr_rep_a (Φ : Matrix (Fin N) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (hWt : Wᵀ = W)
    (hW : W * (Φᵀ * Φ) * W = 1) (G G' R : Matrix (Fin N) (Fin N) ℝ) :
    let S := Φᵀ * Φ
    let Pr := Φ * S⁻¹ * Φᵀ
    let φ := Φ * W
    φᵀ * φ = 1 ∧ Pr = φ * φᵀ ∧ Pr * φ = φ ∧
      φᵀ * (Pr * G * Pr) * φ = W * (Φᵀ * G * Φ) * W ∧
      (S⁻¹ * (Φᵀ * G * Φ)).trace = (Pr * G * Pr).trace ∧
      (S⁻¹ * (Φᵀ * G * Φ) * S⁻¹ * (Φᵀ * G' * Φ)).trace = (Pr * G * Pr * G').trace ∧
      S + Φᵀ * R * Φ = W⁻¹ * (1 + W * (Φᵀ * R * Φ) * W) * W⁻¹ := by
  intro S Pr φ
  -- `W` is invertible, `W⁻¹ = S W`, `S⁻¹ = W W`
  have h1 : W * (S * W) = 1 := by rw [← Matrix.mul_assoc]; exact hW
  have h2 : (S * W) * W = 1 := mul_eq_one_comm.mp h1
  have hWinv : W⁻¹ = S * W := Matrix.inv_eq_right_inv h1
  have hSinv : S⁻¹ = W * W := Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc]; exact h2)
  have hPr : Pr = φ * φᵀ := by
    simp only [Pr, φ, hSinv, Matrix.transpose_mul, hWt, Matrix.mul_assoc]
  have hφφ : φᵀ * φ = 1 := by
    simp only [φ, Matrix.transpose_mul, hWt]
    rw [show W * Φᵀ * (Φ * W) = W * (Φᵀ * Φ) * W by simp only [Matrix.mul_assoc], hW]
  have hPrφ : Pr * φ = φ := by rw [hPr, Matrix.mul_assoc, hφφ, Matrix.mul_one]
  have hφPr : φᵀ * Pr = φᵀ := by rw [hPr, ← Matrix.mul_assoc, hφφ, Matrix.one_mul]
  refine ⟨hφφ, hPr, hPrφ, ?_, ?_, ?_, ?_⟩
  · rw [show φᵀ * (Pr * G * Pr) * φ = (φᵀ * Pr) * G * (Pr * φ) by simp only [Matrix.mul_assoc], hφPr, hPrφ]
    simp only [φ, Matrix.transpose_mul, hWt, Matrix.mul_assoc]
  · rw [trace_rep_one, trace_mul_proj Pr G]
    exact (proj_of_gram Φ (Matrix.isUnit_det_of_right_inverse (B := W * W)
      (by rw [← Matrix.mul_assoc]; exact h2))).1
  · rw [trace_rep]
    show (G * Pr * G' * Pr).trace = (Pr * G * Pr * G').trace
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  · have hW' : W * W⁻¹ = 1 := by rw [hWinv]; exact h1
    have hW'' : W⁻¹ * W = 1 := by rw [hWinv]; exact h2
    have hSS : W⁻¹ * W⁻¹ = S := by
      rw [hWinv, show S * W * (S * W) = S * (W * S * W) by simp only [Matrix.mul_assoc], hW, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSS]
    rw [show W⁻¹ * (W * (Φᵀ * R * Φ) * W) * W⁻¹ = (W⁻¹ * W) * (Φᵀ * R * Φ) * (W * W⁻¹) by
      simp only [Matrix.mul_assoc], hW', hW'', Matrix.one_mul, Matrix.mul_one]

end GaussianLean
