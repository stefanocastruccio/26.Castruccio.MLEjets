import Mathlib

/-!
# Jacobi's formula

For a matrix-valued curve `A(t)` (real entries, finite index type):

* `det_updateCol_eq_sum`: `det (A with column k replaced by c) = ∑_σ ε(σ) (∏_{j ≠ k} A_{σ j, j}) c_{σ k}`;
* `hasDerivAt_det`: **Jacobi's formula** `d/dt det A(t) = tr(adj A(t) A'(t))`, entrywise differentiability;
* `hasDerivAt_log_det`: `d/dt log det A(t) = tr(A(t)⁻¹ A'(t))` when `det A(t) > 0`;
* `hasDerivAt_det_of_hasDerivAt`, `hasDerivAt_log_det_of_hasDerivAt`: the same for a curve differentiable in the
  `L²` operator norm (the convention of `GaussianLean.L1FiniteLik`).

Mathlib (at the pinned version) has no derivative of the determinant.
-/

namespace GaussianLean.Density

open Matrix Equiv Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Leibniz expansion of the determinant with one column replaced. -/
lemma det_updateCol_eq_sum (M : Matrix ι ι ℝ) (k : ι) (c : ι → ℝ) :
    (M.updateCol k c).det = ∑ σ : Perm ι, ((Perm.sign σ : ℤ) : ℝ) * ((∏ j ∈ univ.erase k, M (σ j) j) * c (σ k)) := by
  rw [det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.prod_erase_mul _ _ (mem_univ k)]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [ne_of_mem_erase hj]
  · simp

/-- `∑_k det(A with column k replaced by column k of A') = tr(adj A · A')`. -/
lemma sum_det_updateCol_eq_trace (A A' : Matrix ι ι ℝ) :
    ∑ k, (A.updateCol k (fun i => A' i k)).det = (adjugate A * A').trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  simp [mulVec, dotProduct]

/-- **Jacobi's formula.** If every entry of `A(t)` has a derivative `A'ᵢⱼ` at `t`, then
`d/dt det A(t) = tr(adj A(t) · A')`. -/
theorem hasDerivAt_det (A : ℝ → Matrix ι ι ℝ) (A' : Matrix ι ι ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) :
    HasDerivAt (fun s => (A s).det) ((adjugate (A t) * A').trace) t := by
  have hfun : (fun s => (A s).det) = fun s => ∑ σ : Perm ι, ((Perm.sign σ : ℤ) : ℝ) * ∏ i, A s (σ i) i := by
    funext s; rw [det_apply']
  rw [hfun, ← sum_det_updateCol_eq_trace]
  simp_rw [det_updateCol_eq_sum]
  rw [Finset.sum_comm]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  rw [← Finset.mul_sum]
  refine HasDerivAt.const_mul _ ?_
  have := HasDerivAt.fun_finsetProd (u := univ) (f := fun i s => A s (σ i) i) (f' := fun i => A' (σ i) i)
    (x := t) (fun i _ => h (σ i) i)
  simpa [smul_eq_mul] using this

/-- **Jacobi's formula for `log det`.** If `det A(t) > 0`, `d/dt log det A(t) = tr(A(t)⁻¹ A')`. -/
theorem hasDerivAt_log_det (A : ℝ → Matrix ι ι ℝ) (A' : Matrix ι ι ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) (hpos : 0 < (A t).det) :
    HasDerivAt (fun s => Real.log (A s).det) (((A t)⁻¹ * A').trace) t := by
  have := (hasDerivAt_det A A' t h).log hpos.ne'
  convert this using 1
  rw [Matrix.inv_def, Matrix.smul_mul, trace_smul, smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul]

open scoped Matrix.Norms.L2Operator in
/-- A curve differentiable in the `L²` operator norm is differentiable entrywise. -/
lemma hasDerivAt_entry_of_hasDerivAt {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t : ℝ}
    (h : HasDerivAt A A' t) (i j : ι) : HasDerivAt (fun s => A s i j) (A' i j) t := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t h

open scoped Matrix.Norms.L2Operator in
/-- Jacobi's formula for a curve differentiable in the `L²` operator norm. -/
theorem hasDerivAt_det_of_hasDerivAt {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t : ℝ}
    (h : HasDerivAt A A' t) : HasDerivAt (fun s => (A s).det) ((adjugate (A t) * A').trace) t :=
  hasDerivAt_det A A' t (hasDerivAt_entry_of_hasDerivAt h)

open scoped Matrix.Norms.L2Operator in
/-- Jacobi's formula for `log det`, for a curve differentiable in the `L²` operator norm. -/
theorem hasDerivAt_log_det_of_hasDerivAt {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t : ℝ}
    (h : HasDerivAt A A' t) (hpos : 0 < (A t).det) :
    HasDerivAt (fun s => Real.log (A s).det) (((A t)⁻¹ * A').trace) t :=
  hasDerivAt_log_det A A' t (hasDerivAt_entry_of_hasDerivAt h) hpos

end GaussianLean.Density
