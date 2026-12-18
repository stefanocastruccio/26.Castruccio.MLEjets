import AsymptoticStats.GaussianCoordinates

/-!
# Frobenius Cauchy–Schwarz for traces and convergence of trace products

General lemmas (split from the MLE-jets file `MLEJets.GaussianPartCEigen`).

* `abs_trace_mul_le_sqrt_trace_transpose_mul`: `|tr(XY)| ≤ √tr(XᵀX) √tr(YᵀY)` (Frobenius Cauchy–Schwarz, no symmetry);
* `tendsto_trace_mul_sub_of_frobenius`: `tr((Aₐ - Dₐ)ᵀ(Aₐ - Dₐ)) → 0` and `tr(DₐᵀDₐ) ≤ C` give
  `tr(AₐAᵦ) - tr(DₐDᵦ) → 0` (for non-symmetric `Aₐ`).
-/

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean
open scoped Matrix.Norms.L2Operator

namespace AsymptoticStats

/-! ### Frobenius Cauchy–Schwarz for traces -/

section Frobenius

variable {k : ℕ}

/-- `tr(XY) = ∑ᵢ ∑ⱼ Xᵢⱼ Yⱼᵢ`. -/
lemma trace_mul_eq_sum_sum (X Y : Matrix (Fin k) (Fin k) ℝ) :
    (X * Y).trace = ∑ i, ∑ j, X i j * Y j i := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- `tr(XᵀX) = ∑ᵢ ∑ⱼ Xᵢⱼ²`. -/
lemma trace_transpose_mul_self_eq_sum_sum (X : Matrix (Fin k) (Fin k) ℝ) :
    (Xᵀ * X).trace = ∑ i, ∑ j, X i j ^ 2 := by
  rw [trace_mul_eq_sum_sum, Finset.sum_comm]
  simp [sq]

/-- `tr(XᵀX) ≥ 0`. -/
lemma trace_transpose_mul_self_nonneg' (X : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ (Xᵀ * X).trace := by
  rw [trace_transpose_mul_self_eq_sum_sum]
  positivity

/-- **Frobenius Cauchy–Schwarz**: `|tr(XY)| ≤ √tr(XᵀX) √tr(YᵀY)` for arbitrary real square matrices. -/
theorem abs_trace_mul_le_sqrt_trace_transpose_mul (X Y : Matrix (Fin k) (Fin k) ℝ) :
    |(X * Y).trace| ≤ √(Xᵀ * X).trace * √(Yᵀ * Y).trace := by
  rw [← Real.sqrt_mul (trace_transpose_mul_self_nonneg' X)]
  refine Real.abs_le_sqrt ?_
  have hX : (Xᵀ * X).trace = ∑ p : Fin k × Fin k, X p.1 p.2 ^ 2 := by
    rw [trace_transpose_mul_self_eq_sum_sum, Fintype.sum_prod_type]
  have hY : (Yᵀ * Y).trace = ∑ p : Fin k × Fin k, Y p.2 p.1 ^ 2 := by
    rw [trace_transpose_mul_self_eq_sum_sum, Finset.sum_comm, Fintype.sum_prod_type]
  have hXY : (X * Y).trace = ∑ p : Fin k × Fin k, X p.1 p.2 * Y p.2 p.1 := by
    rw [trace_mul_eq_sum_sum, Fintype.sum_prod_type]
  rw [hX, hY, hXY]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

variable {m : ℕ → ℕ} {q : ℕ}

/-- **Convergence of trace products for non-symmetric matrices.** If `tr((Aₐ - Dₐ)ᵀ(Aₐ - Dₐ)) → 0` for every `a` and
`tr(DₐᵀDₐ) ≤ C`, then `tr(AₐAᵦ) - tr(DₐDᵦ) → 0` (write `A = D + Δ`; Frobenius Cauchy–Schwarz on the three cross
terms). -/
theorem tendsto_trace_mul_sub_of_frobenius {A D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hΔ : ∀ a, Tendsto (fun n => ((A n a - D n a)ᵀ * (A n a - D n a)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, ((D n a)ᵀ * D n a).trace ≤ C) (a b : Fin q) :
    Tendsto (fun n => (A n a * A n b).trace - (D n a * D n b).trace) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hC
  set Δ : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n a => A n a - D n a with hΔdef
  have hsq : ∀ a, Tendsto (fun n => √((Δ n a)ᵀ * (Δ n a)).trace) atTop (𝓝 0) := fun a => by
    have h := (hΔ a).sqrt
    rw [Real.sqrt_zero] at h
    exact h
  have hb : Tendsto (fun n => √C * √((Δ n b)ᵀ * Δ n b).trace + √((Δ n a)ᵀ * Δ n a).trace * √C +
      √((Δ n a)ᵀ * Δ n a).trace * √((Δ n b)ᵀ * Δ n b).trace) atTop (𝓝 0) := by
    have := (((hsq b).const_mul √C).add ((hsq a).mul_const √C)).add ((hsq a).mul (hsq b))
    simpa using this
  refine squeeze_zero_norm (fun n => ?_) hb
  have hexp : (A n a * A n b).trace - (D n a * D n b).trace =
      (D n a * Δ n b).trace + (Δ n a * D n b).trace + (Δ n a * Δ n b).trace := by
    have h1 : A n a = D n a + Δ n a := by simp [hΔdef]
    have h2 : A n b = D n b + Δ n b := by simp [hΔdef]
    rw [h1, h2]
    simp only [add_mul, mul_add, trace_add]
    ring
  have hsa : √((D n a)ᵀ * D n a).trace ≤ √C := Real.sqrt_le_sqrt (hC n a)
  have hsb : √((D n b)ᵀ * D n b).trace ≤ √C := Real.sqrt_le_sqrt (hC n b)
  have e1 := abs_trace_mul_le_sqrt_trace_transpose_mul (D n a) (Δ n b)
  have e2 := abs_trace_mul_le_sqrt_trace_transpose_mul (Δ n a) (D n b)
  have e3 := abs_trace_mul_le_sqrt_trace_transpose_mul (Δ n a) (Δ n b)
  have p1 : √((D n a)ᵀ * D n a).trace * √((Δ n b)ᵀ * Δ n b).trace ≤ √C * √((Δ n b)ᵀ * Δ n b).trace := by
    gcongr
  have p2 : √((Δ n a)ᵀ * Δ n a).trace * √((D n b)ᵀ * D n b).trace ≤ √((Δ n a)ᵀ * Δ n a).trace * √C := by
    gcongr
  rw [hexp, Real.norm_eq_abs]
  calc |(D n a * Δ n b).trace + (Δ n a * D n b).trace + (Δ n a * Δ n b).trace|
      ≤ |(D n a * Δ n b).trace| + |(Δ n a * D n b).trace| + |(Δ n a * Δ n b).trace| := abs_add_three _ _ _
    _ ≤ _ := by linarith

end Frobenius

end AsymptoticStats
