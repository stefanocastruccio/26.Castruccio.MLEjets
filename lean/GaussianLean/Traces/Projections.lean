import Mathlib

/-!
# Trace inequalities for projections

Fisher information of Gaussian data is a trace `½ tr(Π S Π S)`, where `Π` is the orthogonal projection onto the span of the
observations and `S` a (multiplication) operator. Its basic upper bound is Bessel's inequality `tr(Π S Π S) ≤ tr(Π S²)`.
Here it is proved for real matrices.
-/

namespace GaussianLean

open Matrix

variable {n : Type*} [Fintype n]

/-- `tr(Mᵀ M) ≥ 0` (it is the squared Frobenius norm). -/
theorem trace_transpose_mul_self_nonneg (M : Matrix n n ℝ) : 0 ≤ (Mᵀ * M).trace := by
  unfold Matrix.trace
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-- Bessel's inequality in trace form: for an orthogonal projection `P` and a symmetric `S`,
`tr(P S P S) ≤ tr(P S S)`, the gap being the squared Frobenius norm of `(1 - P) S P`. -/
theorem trace_proj_mul_le [DecidableEq n] (P S : Matrix n n ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (hSt : Sᵀ = S) :
    (P * S * P * S).trace ≤ (P * S * S).trace := by
  set Q : Matrix n n ℝ := 1 - P with hQ
  have hQQ : Q * Q = Q := by
    simp only [hQ, sub_mul, mul_sub, one_mul, mul_one, hP]; abel
  have hQt : Qᵀ = Q := by simp [hQ, hPt]
  -- `tr(P S S) = tr(P S P S) + tr(P S Q S)`
  have split : (P * S * S).trace = (P * S * P * S).trace + (P * S * Q * S).trace := by
    have : P * S * S = P * S * P * S + P * S * Q * S := by
      simp only [hQ, mul_sub, sub_mul, mul_one]; abel
    rw [this, Matrix.trace_add]
  -- `tr(P S Q S) = tr(Mᵀ M)` with `M = Q S P`
  have gap : (P * S * Q * S).trace = ((Q * S * P)ᵀ * (Q * S * P)).trace := by
    have ht : (Q * S * P)ᵀ = P * S * Q := by
      simp [Matrix.transpose_mul, hPt, hSt, hQt, Matrix.mul_assoc]
    rw [ht]
    have e1 : (P * S * Q) * (Q * S * P) = (P * S * Q * S) * P := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q Q, hQQ]
    calc (P * S * Q * S).trace = ((P * P) * S * Q * S).trace := by rw [hP]
      _ = (P * (P * S * Q * S)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P * S * Q * S) * P).trace := Matrix.trace_mul_comm _ _
      _ = ((P * S * Q) * (Q * S * P)).trace := by rw [e1]
  have := trace_transpose_mul_self_nonneg (Q * S * P)
  linarith

end GaussianLean

namespace GaussianLean

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `tr(P Y) = tr(P Y P)` for an idempotent `P`. -/
theorem trace_mul_proj (P Y : Matrix n n ℝ) (hP : P * P = P) : (P * Y).trace = (P * Y * P).trace := by
  calc (P * Y).trace = ((P * P) * Y).trace := by rw [hP]
    _ = (P * (P * Y)).trace := by rw [Matrix.mul_assoc]
    _ = ((P * Y) * P).trace := Matrix.trace_mul_comm _ _

/-- **Low-rank trace bound.** If `-c I ≤ Y ≤ c I` (Loewner order) and `P` is an orthogonal projection, then
`|tr(P Y)| ≤ c · tr(P)`, and `tr(P)` is the rank of `P`. This is the estimate behind finite-rank changes of a projection. -/
theorem abs_trace_proj_mul_le (P Y : Matrix n n ℝ) (c : ℝ) (hP : P * P = P) (hPt : Pᵀ = P)
    (hup : (c • (1 : Matrix n n ℝ) - Y).PosSemidef) (hlo : (c • (1 : Matrix n n ℝ) + Y).PosSemidef) :
    |(P * Y).trace| ≤ c * P.trace := by
  have key : ∀ Z : Matrix n n ℝ, Z.PosSemidef → 0 ≤ (P * Z).trace := by
    intro Z hZ
    rw [trace_mul_proj P Z hP]
    have := hZ.mul_mul_conjTranspose_same P
    simpa [conjTranspose_eq_transpose_of_trivial, hPt] using this.trace_nonneg
  have h1 := key _ hup
  have h2 := key _ hlo
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at h1
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at h2
  rw [abs_le]; constructor <;> linarith

/-- The trace of `P X` only sees the symmetric part of `X`. -/
theorem trace_proj_mul_symm (P X : Matrix n n ℝ) (hPt : Pᵀ = P) :
    (P * X).trace = (P * ((1 / 2 : ℝ) • (X + Xᵀ))).trace := by
  have h : (P * Xᵀ).trace = (P * X).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hPt, Matrix.trace_mul_comm]
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, h, smul_eq_mul]; ring

/-- Non-symmetric version of the low-rank bound: if the symmetric part of `X` lies between `-c I` and `c I`,
`|tr(P X)| ≤ c · tr(P)`. -/
theorem abs_trace_proj_mul_le' (P X : Matrix n n ℝ) (c : ℝ) (hP : P * P = P) (hPt : Pᵀ = P)
    (hup : (c • (1 : Matrix n n ℝ) - (1 / 2 : ℝ) • (X + Xᵀ)).PosSemidef)
    (hlo : (c • (1 : Matrix n n ℝ) + (1 / 2 : ℝ) • (X + Xᵀ)).PosSemidef) :
    |(P * X).trace| ≤ c * P.trace := by
  rw [trace_proj_mul_symm P X hPt]; exact abs_trace_proj_mul_le P _ c hP hPt hup hlo

/-- **Finite-rank change of a projection** (the matrix form of the lemma behind REML). If `Π = Q + P` with `P` an
orthogonal projection and `P Q = 0`, then `tr(Π S Π S') - tr(Q S Q S') = tr(P (S Π S')) + tr(P (S' Q S))`; hence, when the
symmetric parts of `S Π S'` and `S' Q S` lie between `∓c₁ I` and `∓c₂ I`,
`|tr(Π S Π S') - tr(Q S Q S')| ≤ (c₁ + c₂) · tr(P)`, and `tr(P)` is the rank of `P`. -/
theorem trace_finite_rank_change (Q P S S' : Matrix n n ℝ) (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    ((Q + P) * S * (Q + P) * S').trace - (Q * S * Q * S').trace =
      (P * (S * (Q + P) * S')).trace + (P * (S' * Q * S)).trace := by
  have e : (Q + P) * S * (Q + P) * S' = Q * S * Q * S' + Q * S * P * S' + P * (S * (Q + P) * S') := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
  have c : (Q * S * P * S').trace = (P * (S' * Q * S)).trace := by
    rw [show Q * S * P * S' = (Q * S) * (P * S') by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_add, Matrix.trace_add, c]; ring

theorem abs_trace_finite_rank_change_le (Q P S S' : Matrix n n ℝ) (hP : P * P = P) (hPt : Pᵀ = P)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (c₁ c₂ : ℝ)
    (h₁u : (c₁ • (1 : Matrix n n ℝ) - (1 / 2 : ℝ) • (S * (Q + P) * S' + (S * (Q + P) * S')ᵀ)).PosSemidef)
    (h₁l : (c₁ • (1 : Matrix n n ℝ) + (1 / 2 : ℝ) • (S * (Q + P) * S' + (S * (Q + P) * S')ᵀ)).PosSemidef)
    (h₂u : (c₂ • (1 : Matrix n n ℝ) - (1 / 2 : ℝ) • (S' * Q * S + (S' * Q * S)ᵀ)).PosSemidef)
    (h₂l : (c₂ • (1 : Matrix n n ℝ) + (1 / 2 : ℝ) • (S' * Q * S + (S' * Q * S)ᵀ)).PosSemidef) :
    |((Q + P) * S * (Q + P) * S').trace - (Q * S * Q * S').trace| ≤ (c₁ + c₂) * P.trace := by
  rw [trace_finite_rank_change Q P S S' hPQ hQP]
  have a := abs_trace_proj_mul_le' P _ c₁ hP hPt h₁u h₁l
  have b := abs_trace_proj_mul_le' P _ c₂ hP hPt h₂u h₂l
  calc _ ≤ |(P * (S * (Q + P) * S')).trace| + |(P * (S' * Q * S)).trace| := abs_add_le _ _
    _ ≤ _ := by linarith

end GaussianLean
