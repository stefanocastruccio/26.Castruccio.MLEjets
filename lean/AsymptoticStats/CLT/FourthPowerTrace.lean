import Mathlib

/-!
# Fourth-power trace bounds for sums of symmetric matrices (paper: Lemma `lem:qf`, multivariate use)

For a symmetric real matrix `A`, `tr(A⁴) = ∑ᵢⱼ (A²)ᵢⱼ²` (`trace_pow_four_eq_frobSq`). The functional
`A ↦ tr(A⁴)` satisfies the quasi-triangle inequality
`tr((A + B)⁴) ≤ 8 (tr(A⁴) + tr(B⁴))` for symmetric `A, B` (`trace_pow_four_add_le`), and is homogeneous of
degree `4`. Consequently, if `tr(A_{N,k}⁴) → 0` for each `k` then `tr((∑ₖ tₖ A_{N,k})⁴) → 0`
(`tendsto_trace_pow_four_sum`). This is the step that transfers the condition `max_i |τ_{N,i}| → 0` of
Lemma `lem:qf` from finitely many quadratic forms to all their linear combinations (Cramér–Wold).
-/

open Matrix Filter
open scoped Topology

namespace AsymptoticStats

variable {n : ℕ}

/-- Squared Frobenius norm `∑ᵢⱼ Xᵢⱼ²`. -/
def frobSq (X : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, X i j ^ 2

lemma frobSq_nonneg (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma trace_mul_of_symm (P Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q) :
    (P * Q).trace = ∑ i, ∑ j, P i j * Q i j := by
  simp only [trace, diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hQ, transpose_apply, hQ]

lemma frobSq_eq_trace (X : Matrix (Fin n) (Fin n) ℝ) : frobSq X = (Xᵀ * X).trace := by
  simp only [frobSq, trace, diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma transpose_mul_self_of_symm (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) : (A * A)ᵀ = A * A := by
  rw [transpose_mul, hA]

/-- `tr(A⁴) = ∑ᵢⱼ (A²)ᵢⱼ²` for symmetric `A`. -/
lemma trace_pow_four_eq_frobSq (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) :
    (A ^ 4).trace = frobSq (A * A) := by
  have h4 : A ^ 4 = (A * A) * (A * A) := by noncomm_ring
  rw [h4, trace_mul_of_symm _ _ (transpose_mul_self_of_symm A hA)]
  simp only [frobSq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobSq_add_four_le (W X Y Z : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (W + X + Y + Z) ≤ 4 * (frobSq W + frobSq X + frobSq Y + frobSq Z) := by
  simp only [frobSq, Matrix.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (W i j - X i j), sq_nonneg (W i j - Y i j), sq_nonneg (W i j - Z i j),
    sq_nonneg (X i j - Y i j), sq_nonneg (X i j - Z i j), sq_nonneg (Y i j - Z i j)]

/-- `‖AB‖_F² = tr(A²B²) ≤ (‖A²‖_F² + ‖B²‖_F²)/2` for symmetric `A, B`. -/
lemma frobSq_mul_le (A B : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B) :
    frobSq (A * B) ≤ (frobSq (A * A) + frobSq (B * B)) / 2 := by
  have e : frobSq (A * B) = ((A * A) * (B * B)).trace := by
    rw [frobSq_eq_trace, transpose_mul, hA, hB]
    rw [show B * A * (A * B) = B * (A * A * B) by simp only [Matrix.mul_assoc],
      trace_mul_comm, Matrix.mul_assoc]
  rw [e, trace_mul_of_symm _ _ (transpose_mul_self_of_symm B hB)]
  simp only [frobSq, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg ((A * A) i j - (B * B) i j)]

/-- **Quasi-triangle inequality** `tr((A+B)⁴) ≤ 8 (tr A⁴ + tr B⁴)` for symmetric `A, B`. -/
theorem trace_pow_four_add_le (A B : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B) :
    ((A + B) ^ 4).trace ≤ 8 * ((A ^ 4).trace + (B ^ 4).trace) := by
  have hAB : (A + B)ᵀ = A + B := by rw [transpose_add, hA, hB]
  rw [trace_pow_four_eq_frobSq _ hAB, trace_pow_four_eq_frobSq _ hA, trace_pow_four_eq_frobSq _ hB]
  have e : (A + B) * (A + B) = A * A + A * B + B * A + B * B := by noncomm_ring
  rw [e]
  have h1 := frobSq_add_four_le (A * A) (A * B) (B * A) (B * B)
  have h2 := frobSq_mul_le A B hA hB
  have h3 := frobSq_mul_le B A hB hA
  linarith

lemma trace_pow_four_nonneg_of_symm (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) : 0 ≤ (A ^ 4).trace := by
  rw [trace_pow_four_eq_frobSq _ hA]; exact frobSq_nonneg _

lemma trace_pow_four_smul (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ((c • A) ^ 4).trace = c ^ 4 * (A ^ 4).trace := by
  rw [smul_pow, trace_smul, smul_eq_mul]

/-- If `tr(A_{N,k}⁴) → 0` for every `k` (symmetric `A_{N,k}`), then `tr((∑ₖ tₖ A_{N,k})⁴) → 0`. -/
theorem tendsto_trace_pow_four_sum {ι : Type*} (s : Finset ι) (d : ℕ → ℕ)
    (A : (N : ℕ) → ι → Matrix (Fin (d N)) (Fin (d N)) ℝ) (hA : ∀ N k, (A N k)ᵀ = A N k) (t : ι → ℝ)
    (h4 : ∀ k ∈ s, Tendsto (fun N => ((A N k) ^ 4).trace) atTop (𝓝 0)) :
    Tendsto (fun N => ((∑ k ∈ s, t k • A N k) ^ 4).trace) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ih' := ih fun k hk => h4 k (Finset.mem_insert_of_mem hk)
    have hj4 := (h4 j (Finset.mem_insert_self j s)).const_mul (t j ^ 4)
    rw [mul_zero] at hj4
    have hup := ((hj4.add ih').const_mul 8)
    rw [add_zero, mul_zero] at hup
    refine squeeze_zero (fun N => ?_) (fun N => ?_) hup
    · refine trace_pow_four_nonneg_of_symm _ ?_
      rw [transpose_sum]; exact Finset.sum_congr rfl fun k _ => by rw [transpose_smul, hA]
    · simp only [Finset.sum_insert hj]
      have hs : (∑ k ∈ s, t k • A N k)ᵀ = ∑ k ∈ s, t k • A N k := by
        rw [transpose_sum]; exact Finset.sum_congr rfl fun k _ => by rw [transpose_smul, hA]
      have hj' : (t j • A N j)ᵀ = t j • A N j := by rw [transpose_smul, hA]
      have := trace_pow_four_add_le _ _ hj' hs
      rwa [trace_pow_four_smul] at this

end AsymptoticStats

/-! Old names: these results lived in namespace `GaussianLean` (modules `GaussianLean.Asymptotics.*`,
`GaussianLean.CLT.*`) until the December 2026 consolidation; the aliases below keep `open GaussianLean` callers
working (see `DEPRECATED.md`). -/
namespace GaussianLean
export AsymptoticStats (
  frobSq frobSq_nonneg trace_mul_of_symm frobSq_eq_trace transpose_mul_self_of_symm trace_pow_four_eq_frobSq
  frobSq_add_four_le frobSq_mul_le trace_pow_four_add_le trace_pow_four_smul tendsto_trace_pow_four_sum)
/-- Old name of `AsymptoticStats.trace_pow_four_nonneg_of_symm` (deprecated). -/
alias trace_pow_four_nonneg := AsymptoticStats.trace_pow_four_nonneg_of_symm
end GaussianLean
