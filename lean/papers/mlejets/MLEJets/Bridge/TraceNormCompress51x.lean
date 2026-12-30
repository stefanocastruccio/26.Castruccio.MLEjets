import Mathlib

/-!
# the trace norm decreases under compression

`tr|Q M Qᵀ| ≤ tr|M|` for a real symmetric `M` and `Q` with orthonormal rows (`Q Qᵀ = 1`), the trace norm of a
symmetric matrix being the sum of the absolute values of its eigenvalues (`sum_abs_eigenvalues_compress_le`).
Proof: with `M = V diag(λ) Vᵀ`, `Q M Qᵀ = W diag(μ) Wᵀ` and `G = WᵀQV` (orthonormal rows), `μᵢ = ∑ⱼ Gᵢⱼ²λⱼ`, so
`∑ᵢ|μᵢ| ≤ ∑ⱼ|λⱼ|∑ᵢGᵢⱼ² ≤ ∑ⱼ|λⱼ|` (columns of `G` have norm `≤ 1`, `colSq_le_one`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Matrix

/-- Columns of a matrix with orthonormal rows have norm at most one. -/
theorem colSq_le_one {k m : ℕ} (G : Matrix (Fin k) (Fin m) ℝ) (hG : G * Gᵀ = 1) (j : Fin m) :
    ∑ i, G i j ^ 2 ≤ 1 := by
  set P := Gᵀ * G with hP
  have hPP : P * P = P := by
    rw [hP, Matrix.mul_assoc, ← Matrix.mul_assoc G, hG, Matrix.one_mul]
  have hPjj : P j j = ∑ i, G i j ^ 2 := by
    simp [hP, Matrix.mul_apply, sq]
  have hsym : ∀ a b, P a b = P b a := fun a b => by
    simp [hP, Matrix.mul_apply, mul_comm]
  have hp : P j j = ∑ l, P j l ^ 2 := by
    conv_lhs => rw [← hPP]
    simp only [Matrix.mul_apply, sq]
    exact Finset.sum_congr rfl fun l _ => by rw [hsym l j]
  have hge : P j j ^ 2 ≤ P j j := by
    rw [hp]
    exact Finset.single_le_sum (f := fun l => P j l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j) |>.trans_eq'
      (by rw [← hp])
  have h0 : 0 ≤ P j j := by rw [hPjj]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← hPjj]
  nlinarith

/-- Real form of the diagonalisation: `Uᵀ A U = diag(λ)` and `A = U diag(λ) Uᵀ` with `U` orthogonal. -/
theorem herm_diag_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ * A * (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      diagonal hA.eigenvalues ∧
    A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * diagonal hA.eigenvalues *
      ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ ∧
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ = 1 ∧
    ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ * (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h1 := hA.conjStarAlgAut_star_eigenvectorUnitary
  have h2 := hA.spectral_theorem
  have hs : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hc : (RCLike.ofReal ∘ hA.eigenvalues : Fin n → ℝ) = hA.eigenvalues := by
    funext i; simp
  rw [Unitary.conjStarAlgAut_star_apply, hc, hs] at h1
  rw [Unitary.conjStarAlgAut_apply, hc, hs] at h2
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [← hs]; exact Unitary.coe_mul_star_self _
  · rw [← hs]; exact Unitary.coe_star_mul_self _

/-- **The trace norm decreases under compression**: `tr|QMQᵀ| ≤ tr|M|` for `M` symmetric and `Q Qᵀ = 1`. -/
theorem sum_abs_eigenvalues_compress_le {k m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (Q : Matrix (Fin k) (Fin m) ℝ) (hQ : Q * Qᵀ = 1) (hC : (Q * M * Qᵀ).IsHermitian) :
    ∑ i, |hC.eigenvalues i| ≤ ∑ j, |hM.eigenvalues j| := by
  obtain ⟨hW1, -, -, hWtW⟩ := herm_diag_real hC
  obtain ⟨-, hV2, hVVt, -⟩ := herm_diag_real hM
  set W := (hC.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  set V := (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  set G := Wᵀ * Q * V with hG
  have hGG : G * Gᵀ = 1 := by
    rw [hG, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Wᵀ * Q * V * (Vᵀ * (Qᵀ * W)) = Wᵀ * Q * (V * Vᵀ) * Qᵀ * W := by simp only [Matrix.mul_assoc]
      _ = Wᵀ * W := by rw [hVVt, Matrix.mul_one, Matrix.mul_assoc Wᵀ Q Qᵀ, hQ, Matrix.mul_one]
      _ = 1 := hWtW
  have hD : diagonal hC.eigenvalues = G * diagonal hM.eigenvalues * Gᵀ := by
    rw [← hW1]
    conv_lhs => rw [hV2]
    rw [hG, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hμ : ∀ i, hC.eigenvalues i = ∑ j, G i j ^ 2 * hM.eigenvalues j := fun i => by
    have := congrFun (congrFun hD i) i
    rw [diagonal_apply_eq] at this
    rw [this, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  calc ∑ i, |hC.eigenvalues i| ≤ ∑ i, ∑ j, G i j ^ 2 * |hM.eigenvalues j| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hμ i]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ = ∑ j, |hM.eigenvalues j| * ∑ i, G i j ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j, |hM.eigenvalues j| * 1 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (colSq_le_one G hGG j) (abs_nonneg _)
    _ = _ := by simp

end MLEJets.Bridge
