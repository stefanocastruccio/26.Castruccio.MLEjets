import Mathlib
import GaussianLean.Densities.LoewnerBrackets

/-!
# Riemann sums

* `riemann_cell_bound`: on a convex cell `Q_k ∋ k` of diameter `≤ r` where `x` is differentiable with `|∇x| ≤ G`,
  `|min{x(ω)²,1} - min{x(k)²,1}| ≤ 2Gr` (mean value theorem and `|min{a²,1} - min{b²,1}| ≤ 2|a-b|`).
* `riemann_sum_lower`: for pairwise disjoint cells of measure `v` covering a set `S` up to a remainder of measure `≤ r₀`,
  `v ∑_k φ(k) ≥ ∫_S φ - r₀ - v ε #𝒦` whenever `0 ≤ φ ≤ 1` and `|φ - φ(k)| ≤ ε` on `Q_k` (the sum is a Riemann sum).
-/

namespace GaussianLean

open MeasureTheory Real Finset

/-- **One cell**: if `x` is differentiable on the convex set `Q ∋ k` with `‖x'‖ ≤ G` and `‖ω - k‖ ≤ r` on `Q`, then
`|min{x(ω)²,1} - min{x(k)²,1}| ≤ 2Gr` on `Q`. -/
theorem riemann_cell_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E → ℝ}
    {x' : E → E →L[ℝ] ℝ} {Q : Set E} (hQ : Convex ℝ Q) (hx : ∀ ω ∈ Q, HasFDerivWithinAt x (x' ω) Q ω)
    {G r : ℝ} (hG : ∀ ω ∈ Q, ‖x' ω‖ ≤ G) {k : E} (hk : k ∈ Q) (hr : ∀ ω ∈ Q, ‖ω - k‖ ≤ r) {ω : E}
    (hω : ω ∈ Q) : |min (x ω ^ 2) 1 - min (x k ^ 2) 1| ≤ 2 * (G * r) := by
  have h1 := abs_min_sq_one_sub_le (x ω) (x k)
  have h2 := hQ.norm_image_sub_le_of_norm_hasFDerivWithin_le hx hG hk hω
  rw [Real.norm_eq_abs] at h2
  have hG0 : 0 ≤ G := le_trans (norm_nonneg _) (hG k hk)
  calc _ ≤ 2 * |x ω - x k| := h1
    _ ≤ 2 * (G * ‖ω - k‖) := by gcongr
    _ ≤ 2 * (G * r) := by gcongr; exact hr ω hω

/-- **Riemann-sum lower bound**: let `Q : 𝒦 → Set E` be pairwise disjoint measurable cells of measure `v`, `S`
arbitrary with `S ⊆ ⋃ Q_k ∪ R`, `R` measurable, `μ(R) ≤ r₀`, and `0 ≤ φ ≤ 1` measurable with `|φ(ω) - φ(k)| ≤ ε` on `Q_k` (`φ` read
at the center `c k`). Then `∫_S φ ≤ v ∑_k φ(c k) + v ε #𝒦 + r₀`. -/
theorem riemann_sum_lower {E ι : Type*} [MeasurableSpace E] (μ : Measure E) (K : Finset ι)
    (Q : ι → Set E) (hQm : ∀ k ∈ K, MeasurableSet (Q k)) (hdisj : Set.PairwiseDisjoint (↑K) Q)
    {v : ℝ} (hv : ∀ k ∈ K, μ.real (Q k) = v) (hfin : ∀ k ∈ K, μ (Q k) < ⊤)
    {S R : Set E} (hRm : MeasurableSet R) (hcov : S ⊆ (⋃ k ∈ K, Q k) ∪ R) {r₀ : ℝ} (hR : μ.real R ≤ r₀)
    (hRfin : μ R < ⊤)
    {φ : E → ℝ} (hφm : Measurable φ) (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ1 : ∀ ω, φ ω ≤ 1) (c : ι → E) {ε : ℝ}
    (hε : ∀ k ∈ K, ∀ ω ∈ Q k, φ ω ≤ φ (c k) + ε) :
    ∫ ω in S, φ ω ∂μ ≤ v * ∑ k ∈ K, φ (c k) + v * ε * K.card + r₀ := by
  have hUm : MeasurableSet (⋃ k ∈ K, Q k) := Finset.measurableSet_biUnion K hQm
  have hint : ∀ T : Set E, μ T < ⊤ → IntegrableOn φ T μ := fun T hT =>
    Measure.integrableOn_of_bounded (M := 1) hT.ne hφm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 ω)]; exact hφ1 ω)
  have hUfin : μ (⋃ k ∈ K, Q k) < ⊤ := by
    refine lt_of_le_of_lt (measure_biUnion_finset_le K Q) ?_
    exact ENNReal.sum_lt_top.2 fun k hk => hfin k hk
  -- `∫_S φ ≤ ∫_{⋃Q} φ + ∫_R φ`
  have h1 : ∫ ω in S, φ ω ∂μ ≤ ∫ ω in (⋃ k ∈ K, Q k) ∪ R, φ ω ∂μ := by
    refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun ω => hφ0 ω) (Filter.Eventually.of_forall hcov)
    exact hint _ (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.2 ⟨hUfin, hRfin⟩))
  have h2 : ∫ ω in (⋃ k ∈ K, Q k) ∪ R, φ ω ∂μ ≤ ∫ ω in (⋃ k ∈ K, Q k), φ ω ∂μ + ∫ ω in R, φ ω ∂μ := by
    have hRd : MeasurableSet (R \ ⋃ k ∈ K, Q k) := hRm.diff hUm
    rw [← Set.union_sdiff_self, setIntegral_union Set.disjoint_sdiff_right hRd (hint _ hUfin)
      (hint _ (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hRfin))]
    have := setIntegral_mono_set (μ := μ) (s := R \ ⋃ k ∈ K, Q k) (t := R) (f := φ) (hint _ hRfin)
      (Filter.Eventually.of_forall fun ω => hφ0 ω) (Filter.Eventually.of_forall Set.sdiff_subset)
    linarith
  have h3 : ∫ ω in R, φ ω ∂μ ≤ r₀ := by
    calc ∫ ω in R, φ ω ∂μ ≤ ∫ _ω in R, (1 : ℝ) ∂μ :=
          setIntegral_mono_on (hint _ hRfin) (integrableOn_const hRfin.ne) hRm fun ω _ => hφ1 ω
      _ = μ.real R := by simp
      _ ≤ r₀ := hR
  have h4 : ∫ ω in (⋃ k ∈ K, Q k), φ ω ∂μ = ∑ k ∈ K, ∫ ω in Q k, φ ω ∂μ :=
    integral_biUnion_finset K hQm hdisj fun k hk => hint _ (hfin k hk)
  have h5 : ∀ k ∈ K, ∫ ω in Q k, φ ω ∂μ ≤ v * (φ (c k) + ε) := by
    intro k hk
    calc ∫ ω in Q k, φ ω ∂μ ≤ ∫ _ω in Q k, (φ (c k) + ε) ∂μ :=
          setIntegral_mono_on (hint _ (hfin k hk)) (integrableOn_const (hfin k hk).ne) (hQm k hk)
            fun ω hω => hε k hk ω hω
      _ = v * (φ (c k) + ε) := by rw [setIntegral_const, smul_eq_mul, hv k hk]
  have h6 : ∑ k ∈ K, ∫ ω in Q k, φ ω ∂μ ≤ v * ∑ k ∈ K, φ (c k) + v * ε * K.card := by
    calc ∑ k ∈ K, ∫ ω in Q k, φ ω ∂μ ≤ ∑ k ∈ K, v * (φ (c k) + ε) := Finset.sum_le_sum h5
      _ = v * ∑ k ∈ K, φ (c k) + v * ε * K.card := by
          rw [Finset.sum_congr rfl fun k _ => mul_add v (φ (c k)) ε, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]; ring
  linarith [h4 ▸ h6]

end GaussianLean
