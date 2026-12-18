import GaussianLean.Lattice.Folding

/-!
# Folded densities: reduction to the fundamental cell

Moved from `MLEJets.FarBrackets` (general part):
* `exists_rep_cell`: every `ω ∈ ℝ^d` is `ω' + (2π/h) q` with `|ω'|_∞ ≤ π/h`;
* `foldSum_le_of_cell`: a bound `F_h ≤ K G_h` between folded sums on the cell holds on all of `ℝ^d` (periodicity);
* `le_foldMajorant_all`: the majorant `foldMajorant` of `Lattice/Folding.lean` bounds `N(ω + (2π/h)q)` for every `q`,
  including `q = 0`, when `N ≤ C(1+|η|_∞)^{-s}`;
* `sup_sq_le_sum_sq`: `‖x‖_∞² ≤ ∑ xᵢ²`.
-/

namespace GaussianLean

open Real Finset

variable {d : ℕ}

/-- Every frequency has a representative in the cell: `ω = ω' + (2π/h) q` with `|ω'|_∞ ≤ π/h`. -/
theorem exists_rep_cell {h : ℝ} (hh : 0 < h) (ω : Fin d → ℝ) :
    ∃ q : Fin d → ℤ, ‖ω - (2 * π / h) • intVec q‖ ≤ π / h := by
  refine ⟨fun i => round (ω i * h / (2 * π)), ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intVec, Real.norm_eq_abs]
  set x := ω i * h / (2 * π)
  have hr := abs_sub_round x
  have hc : 0 < 2 * π / h := by positivity
  have e : ω i - 2 * π / h * (round x : ℝ) = 2 * π / h * (x - round x) := by
    simp only [x]; field_simp
  rw [e, abs_mul, abs_of_pos hc]
  calc 2 * π / h * |x - round x| ≤ 2 * π / h * (1 / 2) := by gcongr
    _ = π / h := by ring

/-- A bound `F_h ≤ K G_h` on the cell `C_h` holds on all of `ℝ^d` (periodicity). -/
theorem foldSum_le_of_cell {h K : ℝ} (hh : 0 < h) {F G : (Fin d → ℝ) → ℝ}
    (hcell : ∀ ω : Fin d → ℝ, ‖ω‖ ≤ π / h → foldSum h F ω ≤ K * foldSum h G ω) (ω : Fin d → ℝ) :
    foldSum h F ω ≤ K * foldSum h G ω := by
  obtain ⟨q, hq⟩ := exists_rep_cell hh ω
  have e : ω = (ω - (2 * π / h) • intVec q) + (2 * π / h) • intVec q := by abel
  rw [e, foldSum_periodic, foldSum_periodic]
  exact hcell _ hq

/-- Majorant without excluding the origin. -/
lemma le_foldMajorant_all {C s h : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hh : 0 < h) {N : (Fin d → ℝ) → ℝ}
    (hN : ∀ η, N η ≤ C * (1 + ‖η‖) ^ (-s)) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h) (q : Fin d → ℤ) :
    N (ω + (2 * π / h) • intVec q) ≤ foldMajorant C s h q := by
  unfold foldMajorant
  have hω' : ‖ω‖ ≤ 3 * π / (2 * h) := by
    have : π / h ≤ 3 * π / (2 * h) := by
      rw [div_le_div_iff₀ hh (by positivity)]; nlinarith [pi_pos]
    linarith
  by_cases hq : q = 0
  · subst hq
    simp only [intVec_zero, smul_zero, add_zero, ite_true, norm_zero]
    rw [zero_rpow (by linarith), mul_zero, zero_add]
    calc N ω ≤ C * (1 + ‖ω‖) ^ (-s) := hN ω
      _ ≤ C * 1 := by
          gcongr; exact rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
      _ = C := mul_one C
  · simp only [hq, ite_false, add_zero]
    have hal := alias_norm_ge_half hh hω' hq
    have hq1 := one_le_norm_intVec hq
    have hpos : 0 < ‖intVec q‖ * (π / (2 * h)) := by positivity
    calc N (ω + (2 * π / h) • intVec q) ≤ C * (1 + ‖ω + (2 * π / h) • intVec q‖) ^ (-s) := hN _
      _ ≤ C * (‖intVec q‖ * (π / (2 * h))) ^ (-s) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          exact rpow_le_rpow_of_nonpos hpos (by linarith [norm_nonneg (ω + (2 * π / h) • intVec q)])
            (by linarith)
      _ = C * (π / (2 * h)) ^ (-s) * ‖intVec q‖ ^ (-s) := by
          rw [mul_rpow (by positivity) (by positivity)]; ring


/-- The sup norm and the Euclidean sum of squares on `Fin d → ℝ`: `‖x‖² ≤ ∑ xᵢ²`. -/
lemma sup_sq_le_sum_sq (x : Fin d → ℝ) : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  have h : ‖x‖ ≤ Real.sqrt (∑ i, x i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i))
  calc ‖x‖ ^ 2 ≤ Real.sqrt (∑ i, x i ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ∑ i, x i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)


end GaussianLean
