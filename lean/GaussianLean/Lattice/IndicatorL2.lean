import Mathlib.MeasureTheory.Function.L2Space

/-!
# Cut-off functions as `L²` elements

For a measurable set `S` of finite measure and a function `f` bounded on `S`, the cut-off `1_S f` is an element of
`L²(μ)`, and norms and inner products of finite linear combinations of such elements are set integrals over `S`.

* `memLp_two_indicator_of_bound`: `1_S f ∈ L²` for `f` a.e.-strongly measurable, `|f| ≤ C` on `S`, `μ S < ∞`;
* `Lp_coeFn_finset_sum`: the a.e. representative of a finite sum in `Lp` is the sum of the representatives;
* `norm_sq_Lp_eq_setIntegral`: `‖G‖² = ∫_S g²` whenever `G =ᵐ 1_S g`;
* `inner_Lp_eq_setIntegral`: `⟪G, G'⟫ = ∫_S g g'` whenever `G =ᵐ 1_S g`, `G' =ᵐ 1_S g'`.
-/

noncomputable section

namespace GaussianLean

open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `1_S f ∈ L²(μ)` for `f` a.e.-strongly measurable, bounded on the measurable set `S` of finite measure. -/
theorem memLp_two_indicator_of_bound {S : Set α} (hS : MeasurableSet S) (hμS : μ S ≠ ∞) {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : ∀ x ∈ S, |f x| ≤ C) : MemLp (S.indicator f) 2 μ := by
  rw [memLp_indicator_iff_restrict hS.nullMeasurableSet]
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hμS
  exact MemLp.of_bound hf.restrict C ((ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => by
    rw [Real.norm_eq_abs]; exact hC x hx))

/-- The a.e. representative of a finite sum of `Lp` elements is the sum of the representatives. -/
theorem Lp_coeFn_finset_sum {ι : Type*} (s : Finset ι) (F : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, F i) =ᵐ[μ] ∑ i ∈ s, ⇑(F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℝ 2 μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]; simp [Finset.sum_apply]

/-- `⟪G, G'⟫ = ∫_S g g'` whenever `G =ᵐ 1_S g` and `G' =ᵐ 1_S g'`. -/
theorem inner_Lp_eq_setIntegral {S : Set α} (hS : MeasurableSet S) {g g' : α → ℝ} {G G' : Lp ℝ 2 μ}
    (hG : G =ᵐ[μ] S.indicator g) (hG' : G' =ᵐ[μ] S.indicator g') :
    ⟪G, G'⟫_ℝ = ∫ x in S, g x * g' x ∂μ := by
  rw [L2.inner_def, ← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [hG, hG'] with x h1 h2
  rw [h1, h2]
  by_cases hx : x ∈ S
  · simp [indicator_of_mem hx, mul_comm]
  · simp [indicator_of_notMem hx]

/-- `‖G‖² = ∫_S g²` whenever `G =ᵐ 1_S g`. -/
theorem norm_sq_Lp_eq_setIntegral {S : Set α} (hS : MeasurableSet S) {g : α → ℝ} {G : Lp ℝ 2 μ}
    (hG : G =ᵐ[μ] S.indicator g) : ‖G‖ ^ 2 = ∫ x in S, g x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_Lp_eq_setIntegral hS hG hG]
  simp_rw [sq]

end GaussianLean
