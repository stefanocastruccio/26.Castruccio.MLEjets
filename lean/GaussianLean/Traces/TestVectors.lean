import GaussianLean.Traces.Projections

/-!
# Lower bounds on `tr(Π S Π S)` from test vectors

If `uₖ` lie in the range of the orthogonal projection `Π` and the Hadamard square of their Gram matrix has quadratic form at
most `g`, then `tr(Π S Π S) ≥ g⁻¹ ∑ₖ ⟨S uₖ, uₖ⟩²`. This is the Hilbert–Schmidt test behind every lower bound on Fisher
information from test vectors.
-/

namespace GaussianLean

open Matrix

variable {n K : ℕ}

/-- Cauchy–Schwarz for the trace inner product of symmetric matrices. -/
theorem trace_mul_sq_le (X Y : Matrix (Fin n) (Fin n) ℝ) (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (X * Y).trace ^ 2 ≤ (X * X).trace * (Y * Y).trace := by
  have q : ∀ t : ℝ, 0 ≤ (X * X).trace - 2 * t * (X * Y).trace + t ^ 2 * (Y * Y).trace := by
    intro t
    have h := trace_transpose_mul_self_nonneg (X - t • Y)
    have hxy : (Y * X).trace = (X * Y).trace := Matrix.trace_mul_comm _ _
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, hX, hY, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, smul_smul, hxy] at h
    nlinarith [h]
  have hYY : 0 ≤ (Y * Y).trace := by simpa [hY] using trace_transpose_mul_self_nonneg Y
  rcases hYY.lt_or_eq with hpos | hzero
  · have := q ((X * Y).trace / (Y * Y).trace)
    field_simp at this
    nlinarith [this]
  · rw [← hzero, mul_zero]
    by_contra hc
    push Not at hc
    have hb : (X * Y).trace ≠ 0 := by intro h; rw [h] at hc; simp at hc
    have := q (((X * X).trace + 1) / (2 * (X * Y).trace))
    rw [← hzero] at this
    have e : 2 * (((X * X).trace + 1) / (2 * (X * Y).trace)) * (X * Y).trace = (X * X).trace + 1 := by
      field_simp
    rw [e] at this
    linarith

theorem trace_proj_test_ge (P S : Matrix (Fin n) (Fin n) ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (hSt : Sᵀ = S)
    (u : Fin K → Fin n → ℝ) (hu : ∀ k, P *ᵥ u k = u k) (g : ℝ) (hg0 : 0 < g)
    (hg : ∀ a : Fin K → ℝ, ∑ k, ∑ l, a k * a l * (u k ⬝ᵥ u l) ^ 2 ≤ g * ∑ k, a k ^ 2) :
    (∑ k, (u k ⬝ᵥ S *ᵥ u k) ^ 2) / g ≤ (P * S * P * S).trace := by
  set c : Fin K → ℝ := fun k => u k ⬝ᵥ S *ᵥ u k
  set M := P * S * P
  set B : Matrix (Fin n) (Fin n) ℝ := ∑ k, c k • vecMulVec (u k) (u k)
  have hMt : Mᵀ = M := by simp [M, Matrix.transpose_mul, hPt, hSt, Matrix.mul_assoc]
  have hBt : Bᵀ = B := by
    simp only [B, Matrix.transpose_sum, Matrix.transpose_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; ext i j; simp [vecMulVec, mul_comm]
  have hMB : (M * B).trace = ∑ k, c k ^ 2 := by
    simp only [B, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, mul_vecMulVec, trace_vecMulVec,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : M *ᵥ u k ⬝ᵥ u k = c k := by
      simp only [M, c, ← Matrix.mulVec_mulVec, hu]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPt, hu]
    rw [this]; ring
  have hBB : (B * B).trace = ∑ k, ∑ l, c k * c l * (u k ⬝ᵥ u l) ^ 2 := by
    simp only [B, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, vecMulVec_mul_vecMulVec, trace_vecMulVec, smul_eq_mul, dotProduct_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dotProduct_comm (u l) (u k)]; ring
  have hMM : (M * M).trace = (P * S * P * S).trace := by
    have e1 : M * M = P * S * P * S * P := by
      simp only [M]
      rw [show P * S * P * (P * S * P) = P * S * (P * P) * S * P by simp only [Matrix.mul_assoc], hP]
    rw [e1, Matrix.trace_mul_comm (P * S * P * S) P,
      show P * (P * S * P * S) = (P * P) * S * P * S by simp only [Matrix.mul_assoc], hP]
  have cs := trace_mul_sq_le M B hMt hBt
  rw [hMB, hBB, hMM] at cs
  have hgc := hg c
  have hnn : 0 ≤ (P * S * P * S).trace := by
    rw [← hMM]; simpa [hMt] using trace_transpose_mul_self_nonneg M
  set s := ∑ k, c k ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun k _ => sq_nonneg _
  rcases hs.lt_or_eq with hspos | hszero
  · rw [div_le_iff₀ hg0]
    have : s ^ 2 ≤ (P * S * P * S).trace * (g * s) := le_trans cs (mul_le_mul_of_nonneg_left hgc hnn)
    nlinarith
  · rw [← hszero]; simpa using hnn

end GaussianLean
