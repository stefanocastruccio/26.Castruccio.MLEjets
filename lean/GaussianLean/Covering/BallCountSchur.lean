import Mathlib

/-!
# Counting points in balls, radial row sums, and a real Schur test

Let `t : ι → E` be a finite family of points (repetitions allowed) in a normed space with an additive Haar
measure `μ`, and let `N_y = #{k : |t_k - y| ≤ r}` be the number of points in the closed ball `B(y,r)`. If
`N_y ≤ S` for every `y`, then:

* `radial_sum_mul_ball_le`: for every antitone `κ : ℝ → ℝ≥0∞` and every centre `x`,
  `(∑_k κ(|x - t_k|)) · μ(B(0,r)) ≤ S · ∫⁻ κ((|y - x| - r)₊) dμ(y)`.
  Proof: for `y ∈ B(t_k,r)`, `(|y-x|-r)₊ ≤ |x-t_k|`, so `κ(|x-t_k|)μ(B(t_k,r)) ≤ ∫_{B(t_k,r)} κ((|y-x|-r)₊)`;
  summing over `k` gives `∫ N_y κ((|y-x|-r)₊) dy`. This replaces the integration by parts in `r` of the
  Schur step of `prop:density`(a) (`supp/part2.tex`), and needs no regularity of `κ`.
* `count_ball_mul_le` (`eq:pd-balls`): `#{k : |t_k - x| ≤ ϱ} · μ(B(0,r)) ≤ S · μ(B(x,ϱ+r))`, the case
  `κ = 1_{[0,ϱ]}`.
* `posSemidef_smul_one_sub_of_rowsum`: a real symmetric matrix with nonnegative entries and row sums `≤ R`
  satisfies `A ⪯ R·I` (Schur's test in the Loewner order).
-/

namespace GaussianLean

open MeasureTheory Metric Matrix
open scoped ENNReal

section Count

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*}

/-- **Radial row sums from ball counts.** If every closed ball of radius `r` contains at most `S` of the
points `t_k` (`k ∈ s`, with multiplicity), then for every antitone `κ ≥ 0` and every `x`,
`(∑_k κ(|x - t_k|))·μ(B(0,r)) ≤ S·∫⁻ κ((|y - x| - r)₊) dμ(y)`. -/
theorem radial_sum_mul_ball_le (μ : Measure E) [μ.IsAddHaarMeasure] (s : Finset ι) (t : ι → E)
    (κ : ℝ → ℝ≥0∞) (hκ : Antitone κ) (r : ℝ) (S : ℝ≥0∞)
    (hS : ∀ y : E, (((s.filter fun k => dist (t k) y ≤ r).card : ℕ) : ℝ≥0∞) ≤ S) (x : E) :
    (∑ k ∈ s, κ (dist x (t k))) * μ (closedBall 0 r) ≤
      S * ∫⁻ y, κ (max (dist y x - r) 0) ∂μ := by
  classical
  set F : E → ℝ≥0∞ := fun y => κ (max (dist y x - r) 0) with hFdef
  have hFm : Measurable F :=
    hκ.measurable.comp (((continuous_id.dist continuous_const).sub continuous_const).max
      continuous_const).measurable
  -- step 1: each term is bounded by the integral of `F` over `B(t_k, r)`
  have h1 : ∀ k ∈ s, κ (dist x (t k)) * μ (closedBall 0 r) ≤
      ∫⁻ y, (closedBall (t k) r).indicator F y ∂μ := by
    intro k _
    rw [lintegral_indicator measurableSet_closedBall, ← Measure.addHaar_closedBall_center μ (t k) r,
      ← setLIntegral_const]
    refine setLIntegral_mono hFm fun y hy => ?_
    refine hκ ?_
    rw [mem_closedBall] at hy
    refine max_le ?_ dist_nonneg
    have := dist_triangle y (t k) x
    rw [dist_comm (t k) x] at this
    linarith
  -- step 2: sum and exchange
  have h2 : ∑ k ∈ s, ∫⁻ y, (closedBall (t k) r).indicator F y ∂μ =
      ∫⁻ y, (((s.filter fun k => dist (t k) y ≤ r).card : ℕ) : ℝ≥0∞) * F y ∂μ := by
    rw [← lintegral_finsetSum _ fun k _ => hFm.indicator measurableSet_closedBall]
    refine lintegral_congr fun y => ?_
    simp only [Set.indicator, mem_closedBall, dist_comm y]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  calc (∑ k ∈ s, κ (dist x (t k))) * μ (closedBall 0 r)
      = ∑ k ∈ s, κ (dist x (t k)) * μ (closedBall 0 r) := Finset.sum_mul _ _ _
    _ ≤ ∑ k ∈ s, ∫⁻ y, (closedBall (t k) r).indicator F y ∂μ := Finset.sum_le_sum h1
    _ = ∫⁻ y, (((s.filter fun k => dist (t k) y ≤ r).card : ℕ) : ℝ≥0∞) * F y ∂μ := h2
    _ ≤ ∫⁻ y, S * F y ∂μ := lintegral_mono fun y => by gcongr; exact hS y
    _ = S * ∫⁻ y, F y ∂μ := lintegral_const_mul S hFm

/-- **`eq:pd-balls`.** If every closed ball of radius `r` contains at most `S` points (with multiplicity), then
every closed ball of radius `ϱ ≥ 0` contains at most `S·μ(B(x,ϱ+r))/μ(B(0,r))` points:
`#{k : |t_k - x| ≤ ϱ}·μ(B(0,r)) ≤ S·μ(B(x,ϱ+r))`. -/
theorem count_ball_mul_le (μ : Measure E) [μ.IsAddHaarMeasure] (s : Finset ι) (t : ι → E)
    (r : ℝ) (S : ℝ≥0∞)
    (hS : ∀ y : E, (((s.filter fun k => dist (t k) y ≤ r).card : ℕ) : ℝ≥0∞) ≤ S) (x : E)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    (((s.filter fun k => dist (t k) x ≤ ϱ).card : ℕ) : ℝ≥0∞) * μ (closedBall 0 r) ≤
      S * μ (closedBall x (ϱ + r)) := by
  classical
  set κ : ℝ → ℝ≥0∞ := fun u => if u ≤ ϱ then 1 else 0 with hκdef
  have hκ : Antitone κ := by
    intro a b hab
    by_cases hb : b ≤ ϱ
    · simp [hκdef, hb, hab.trans hb]
    · simp [hκdef, hb]
  have h := radial_sum_mul_ball_le μ s t κ hκ r S hS x
  have hsum : ∑ k ∈ s, κ (dist x (t k)) =
      (((s.filter fun k => dist (t k) x ≤ ϱ).card : ℕ) : ℝ≥0∞) := by
    simp only [hκdef, dist_comm x]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hint : ∫⁻ y, κ (max (dist y x - r) 0) ∂μ = μ (closedBall x (ϱ + r)) := by
    have : (fun y => κ (max (dist y x - r) 0)) = (closedBall x (ϱ + r)).indicator 1 := by
      funext y
      simp only [hκdef, Set.indicator, mem_closedBall, Pi.one_apply]
      by_cases hy : dist y x ≤ ϱ + r
      · have h' : max (dist y x - r) 0 ≤ ϱ := max_le (by linarith) hϱ
        simp only [h', hy, ite_true]
      · have h' : ¬ max (dist y x - r) 0 ≤ ϱ := fun h => hy (by linarith [le_max_left (dist y x - r) 0])
        simp only [h', hy, ite_false]
    rw [this, lintegral_indicator_one measurableSet_closedBall]
  rw [hsum, hint] at h
  exact h

end Count

section Schur

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- **Schur's test in the Loewner order.** A real symmetric matrix with nonnegative entries and all row sums
`≤ R` satisfies `R·I - A ⪰ 0`. -/
theorem posSemidef_smul_one_sub_of_rowsum (A : Matrix K K ℝ) (hsym : Aᵀ = A)
    (hnn : ∀ j k, 0 ≤ A j k) {R : ℝ} (hrow : ∀ j, ∑ k, A j k ≤ R) :
    (R • (1 : Matrix K K ℝ) - A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.sub ?_ ?_
    · simp [IsHermitian]
    · simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hsym
  · simp only [star_trivial]
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      sub_nonneg]
    have hA : ∀ j k, A j k = A k j := fun j k => by
      have := congrFun (congrFun hsym k) j; simpa [transpose_apply] using this
    -- `xᵀAx ≤ ∑_{jk} A_{jk}(x_j²+x_k²)/2 = ∑_j x_j² (∑_k A_{jk}) ≤ R|x|²`
    have h1 : x ⬝ᵥ (A *ᵥ x) ≤ ∑ j, ∑ k, A j k * ((x j ^ 2 + x k ^ 2) / 2) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      have := hnn j k
      nlinarith [sq_nonneg (x j - x k), mul_nonneg this (sq_nonneg (x j - x k))]
    have h2 : ∑ j, ∑ k, A j k * ((x j ^ 2 + x k ^ 2) / 2) = ∑ j, x j ^ 2 * ∑ k, A j k := by
      have e : ∀ j k, A j k * ((x j ^ 2 + x k ^ 2) / 2) =
          A j k * x j ^ 2 / 2 + A j k * x k ^ 2 / 2 := fun j k => by ring
      simp only [e, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun j k => A j k * x k ^ 2 / 2)]
      have e2 : ∀ k j, A j k * x k ^ 2 / 2 = A k j * x k ^ 2 / 2 := fun k j => by rw [hA]
      simp only [e2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have h3 : ∑ j, x j ^ 2 * ∑ k, A j k ≤ R * (x ⬝ᵥ x) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_left (hrow j) (sq_nonneg (x j))
      rw [Finset.mul_sum] at this
      nlinarith [this]
    linarith

end Schur

end GaussianLean
