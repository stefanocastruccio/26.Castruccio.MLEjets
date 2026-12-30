import Mathlib

/-!
# Rank-one increment of `tr(ΠSΠS)`

`trace_rankOne_increment`: for real symmetric `Π`, `S` with `Π² = Π` and `P = eeᵀ`,
`tr((Π+P)S(Π+P)S) - tr(ΠSΠS) = 2|ΠSe|² + (eᵀSe)²`; `trace_rankOne_increment_bounds`: for a unit vector `e`
the increment lies in `[0, 3|Se|²]`. This is the bounded-difference step of `prop:gdconc` (adding a point adds to
`Π` the projection onto the normalised residual `e` of the new exponential; with `|s_v| ≤ B`, `|Se| ≤ B`).
-/

open Matrix

namespace GaussianLean

variable {m : Type*} [Fintype m] [DecidableEq m]

lemma trace_mul_vecMulVec_self (A : Matrix m m ℝ) (e : m → ℝ) : trace (A * vecMulVec e e) = e ⬝ᵥ (A *ᵥ e) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

lemma dot_mulVec_eq (A : Matrix m m ℝ) (y z : m → ℝ) : y ⬝ᵥ (A *ᵥ z) = (Aᵀ *ᵥ y) ⬝ᵥ z := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- `|Qx|² = xᵀQx` for a symmetric idempotent `Q`. -/
lemma proj_dot (Q : Matrix m m ℝ) (hQ : Qᵀ = Q) (hQ2 : Q * Q = Q) (x : m → ℝ) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
  rw [dot_mulVec_eq, hQ, mulVec_mulVec, hQ2, dotProduct_comm]

/-- `tr((Q+P)S(Q+P)S) - tr(QSQS) = 2|QSe|² + (eᵀSe)²` for `P = eeᵀ`, `Q` a symmetric idempotent, `S` symmetric. -/
theorem trace_rankOne_increment (Q S : Matrix m m ℝ) (e : m → ℝ) (hQ : Qᵀ = Q) (hQ2 : Q * Q = Q)
    (hS : Sᵀ = S) :
    trace ((Q + vecMulVec e e) * S * (Q + vecMulVec e e) * S) - trace (Q * S * Q * S) =
      2 * ((Q *ᵥ (S *ᵥ e)) ⬝ᵥ (Q *ᵥ (S *ᵥ e))) + (e ⬝ᵥ (S *ᵥ e)) ^ 2 := by
  set P := vecMulVec e e
  have h1 : trace (Q * S * P * S) = e ⬝ᵥ ((S * Q * S) *ᵥ e) := by
    rw [trace_mul_comm, ← trace_mul_vecMulVec_self]; simp only [P, Matrix.mul_assoc]
  have h2 : trace (P * S * Q * S) = e ⬝ᵥ ((S * Q * S) *ᵥ e) := by
    rw [← trace_mul_vecMulVec_self, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
    simp only [P, Matrix.mul_assoc]
  have h3 : trace (P * S * P * S) = e ⬝ᵥ ((S * P * S) *ᵥ e) := by
    rw [← trace_mul_vecMulVec_self, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
    simp only [P, Matrix.mul_assoc]
  have hq : e ⬝ᵥ ((S * Q * S) *ᵥ e) = (Q *ᵥ (S *ᵥ e)) ⬝ᵥ (Q *ᵥ (S *ᵥ e)) := by
    rw [proj_dot Q hQ hQ2, ← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_eq, hS, dotProduct_comm]
  have hp : e ⬝ᵥ ((S * P * S) *ᵥ e) = (e ⬝ᵥ (S *ᵥ e)) ^ 2 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    simp only [P, vecMulVec_mulVec]
    rw [mulVec_smul, dotProduct_smul, op_smul_eq_mul, sq]
  have hexp : (Q + P) * S * (Q + P) * S = Q * S * Q * S + Q * S * P * S + P * S * Q * S + P * S * P * S := by
    simp only [add_mul, mul_add]; abel
  rw [hexp, trace_add, trace_add, trace_add, h1, h2, h3, hq, hp]
  ring

/-- For a unit vector `e`, the increment `2|QSe|² + (eᵀSe)²` lies in `[0, 3|Se|²]`. -/
theorem trace_rankOne_increment_bounds (Q S : Matrix m m ℝ) (e : m → ℝ) (hQ : Qᵀ = Q) (hQ2 : Q * Q = Q)
    (he : e ⬝ᵥ e = 1) :
    0 ≤ 2 * ((Q *ᵥ (S *ᵥ e)) ⬝ᵥ (Q *ᵥ (S *ᵥ e))) + (e ⬝ᵥ (S *ᵥ e)) ^ 2 ∧
      2 * ((Q *ᵥ (S *ᵥ e)) ⬝ᵥ (Q *ᵥ (S *ᵥ e))) + (e ⬝ᵥ (S *ᵥ e)) ^ 2 ≤ 3 * ((S *ᵥ e) ⬝ᵥ (S *ᵥ e)) := by
  set x := S *ᵥ e
  have hsq : ∀ y : m → ℝ, 0 ≤ y ⬝ᵥ y := fun y => by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  -- `|Qx|² ≤ |x|²`: `|x|² = |Qx|² + |(1-Q)x|²`
  have hproj : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) ≤ x ⬝ᵥ x := by
    have hc : (Q *ᵥ x) ⬝ᵥ ((1 - Q) *ᵥ x) = 0 := by
      rw [sub_mulVec, one_mulVec, dotProduct_sub, proj_dot Q hQ hQ2, dotProduct_comm]; ring
    have hx : x = Q *ᵥ x + (1 - Q) *ᵥ x := by rw [sub_mulVec, one_mulVec]; abel
    have := hsq ((1 - Q) *ᵥ x)
    have hxx : x ⬝ᵥ x = (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) + 2 * ((Q *ᵥ x) ⬝ᵥ ((1 - Q) *ᵥ x)) +
        ((1 - Q) *ᵥ x) ⬝ᵥ ((1 - Q) *ᵥ x) := by
      conv_lhs => rw [hx]
      simp only [add_dotProduct, dotProduct_add, dotProduct_comm ((1 - Q) *ᵥ x) (Q *ᵥ x)]; ring
    rw [hc] at hxx; linarith
  -- Cauchy–Schwarz: `(eᵀx)² ≤ |e|²|x|² = |x|²`
  have hcs : (e ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e x
    simp only [dotProduct] at he ⊢
    have he' : ∑ i, e i ^ 2 = 1 := by simpa [sq] using he
    calc (∑ i, e i * x i) ^ 2 ≤ (∑ i, e i ^ 2) * ∑ i, x i ^ 2 := this
      _ = ∑ i, x i * x i := by rw [he', one_mul]; simp [sq]
  exact ⟨by have := hsq (Q *ᵥ x); positivity, by linarith⟩

end GaussianLean
