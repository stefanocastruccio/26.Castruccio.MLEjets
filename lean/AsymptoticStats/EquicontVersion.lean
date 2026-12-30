import AsymptoticStats.ArgmaxSet

/-!
# Limits of asymptotically equicontinuous fields: equicontinuity on countable sets

Step towards a version with continuous paths of the pointwise limit of an asymptotically equicontinuous (in
probability) sequence of random fields (`thm:lk-field`(iv): the field log-likelihood `L(η)` as the limit of
`Lₙ(0,η)`). If `Xₙ(η) → L(η)` in probability for every `η ∈ H` and `Xₙ` is asymptotically equicontinuous in
probability on `H`, then

* `AsymEquicontInProb.limit_finset`: `L` is equicontinuous in probability on finite subsets of `H`, with the modulus
  `δ(ε/3, γ)` of `X` (uniformly in the finite set);
* `AsymEquicontInProb.limit_countable`: the same on every countable `D ⊆ H` (continuity of measures from below);
* `AsymEquicontInProb.ae_uniformContinuousOn_limit`: almost every path `η ↦ L(η)(ω)` is uniformly continuous on
  every countable `D ⊆ H`.

The remaining step to a version (extension from a countable dense `D` and the identification `L̃(η) = L(η)` a.s.)
is not in this file.

All class 1 (no `sorry`, no `axiom`).
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace AsymptoticStats

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*} [PseudoMetricSpace E]
  {X : ℕ → E → Ω → ℝ} {Lf : E → Ω → ℝ} {H : Set E}

/-- **The limit is equicontinuous in probability on finite sets**: with `δ` the modulus of `X` at `(ε/3, γ)`,
`μ(∃ η, η' ∈ F, dist(η,η') < δ, ε ≤ |L(η) - L(η')|) ≤ γ` for every finite `F ⊆ H`. -/
theorem AsymEquicontInProb.limit_finset (hEq : AsymEquicontInProb (Ω := fun _ => Ω) (fun _ => μ) X H)
    (hpt : ∀ η ∈ H, TendstoInMeasure μ (fun n => X n η) atTop (Lf η)) {ε : ℝ} (hε : 0 < ε) {γ : ℝ≥0∞}
    (hγ : 0 < γ) :
    ∃ δ > (0 : ℝ), ∀ F : Finset E, (F : Set E) ⊆ H →
      μ {ω | ∃ η ∈ F, ∃ η' ∈ F, dist η η' < δ ∧ ε ≤ |Lf η ω - Lf η' ω|} ≤ γ := by
  obtain ⟨δ, hδ, hev⟩ := hEq (ε / 3) (by positivity) γ hγ
  refine ⟨δ, hδ, fun F hF => ?_⟩
  set T : ℕ → E → Set Ω := fun n η => {ω | ε / 3 ≤ dist (X n η ω) (Lf η ω)} with hT
  have ht : Tendsto (fun n => γ + ∑ η ∈ F, μ (T n η)) atTop (𝓝 (γ + 0)) := by
    refine tendsto_const_nhds.add ?_
    have := tendsto_finsetSum F fun η hη =>
      (tendstoInMeasure_iff_dist.1 (hpt η (hF hη))) (ε / 3) (by positivity)
    simpa using this
  rw [add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [hev] with n hn
  have hsub : {ω | ∃ η ∈ F, ∃ η' ∈ F, dist η η' < δ ∧ ε ≤ |Lf η ω - Lf η' ω|} ⊆
      {ω | ∃ η ∈ H, ∃ η' ∈ H, dist η η' < δ ∧ ε / 3 ≤ |X n η ω - X n η' ω|} ∪ ⋃ η ∈ F, T n η := by
    rintro ω ⟨η, hη, η', hη', hd, hle⟩
    by_cases h1 : ω ∈ ⋃ η ∈ F, T n η
    · exact Or.inr h1
    left
    simp only [mem_iUnion, not_exists, hT, mem_ofPred_eq, not_le, Real.dist_eq] at h1
    have a1 := h1 η hη
    have a2 := h1 η' hη'
    refine ⟨η, hF hη, η', hF hη', hd, ?_⟩
    have b1 := abs_sub_le (Lf η ω) (X n η ω) (Lf η' ω)
    have b2 := abs_sub_le (X n η ω) (X n η' ω) (Lf η' ω)
    have b3 := abs_sub_comm (Lf η ω) (X n η ω)
    by_contra hc
    linarith
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ γ + ∑ η ∈ F, μ (T n η) := add_le_add hn (measure_biUnion_finset_le F _)

/-- **The limit is equicontinuous in probability on countable sets** `D ⊆ H`. -/
theorem AsymEquicontInProb.limit_countable (hEq : AsymEquicontInProb (Ω := fun _ => Ω) (fun _ => μ) X H)
    (hpt : ∀ η ∈ H, TendstoInMeasure μ (fun n => X n η) atTop (Lf η)) {D : Set E} (hDH : D ⊆ H)
    (hDc : D.Countable) {ε : ℝ} (hε : 0 < ε) {γ : ℝ≥0∞} (hγ : 0 < γ) :
    ∃ δ > (0 : ℝ), μ {ω | ∃ η ∈ D, ∃ η' ∈ D, dist η η' < δ ∧ ε ≤ |Lf η ω - Lf η' ω|} ≤ γ := by
  classical
  obtain ⟨δ, hδ, hF⟩ := hEq.limit_finset hpt hε hγ
  refine ⟨δ, hδ, ?_⟩
  rcases D.eq_empty_or_nonempty with hD0 | hne
  · simp [hD0]
  obtain ⟨f, rfl⟩ := hDc.exists_eq_range hne
  set Fk : ℕ → Finset E := fun k => (Finset.range k).image f with hFk
  set s : ℕ → Set Ω := fun k => {ω | ∃ η ∈ Fk k, ∃ η' ∈ Fk k, dist η η' < δ ∧ ε ≤ |Lf η ω - Lf η' ω|}
  have hmono : Monotone s := fun k l hkl ω ⟨η, hη, η', hη', h⟩ =>
    ⟨η, Finset.image_subset_image (Finset.range_subset_range.2 hkl) hη, η',
      Finset.image_subset_image (Finset.range_subset_range.2 hkl) hη', h⟩
  have hFH : ∀ k, (Fk k : Set E) ⊆ H := fun k x hx => by
    simp only [hFk, Finset.coe_image, Finset.coe_range, mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact hDH ⟨i, rfl⟩
  calc _ ≤ μ (⋃ k, s k) := measure_mono fun ω hω => by
        obtain ⟨η, hη, η', hη', h⟩ := hω
        obtain ⟨i, rfl⟩ := hη
        obtain ⟨j, rfl⟩ := hη'
        refine mem_iUnion.2 ⟨max i j + 1, f i, ?_, f j, ?_, h⟩ <;>
          exact Finset.mem_image_of_mem f (Finset.mem_range.2 (by omega))
    _ = ⨆ k, μ (s k) := hmono.measure_iUnion
    _ ≤ γ := iSup_le fun k => hF (Fk k) (hFH k)

/-- **Almost every path of the limit is uniformly continuous on a countable `D ⊆ H`.** -/
theorem AsymEquicontInProb.ae_uniformContinuousOn_limit
    (hEq : AsymEquicontInProb (Ω := fun _ => Ω) (fun _ => μ) X H)
    (hpt : ∀ η ∈ H, TendstoInMeasure μ (fun n => X n η) atTop (Lf η)) {D : Set E} (hDH : D ⊆ H)
    (hDc : D.Countable) : ∀ᵐ ω ∂μ, UniformContinuousOn (fun η => Lf η ω) D := by
  set A : ℝ → ℝ → Set Ω := fun ε δ => {ω | ∃ η ∈ D, ∃ η' ∈ D, dist η η' < δ ∧ ε ≤ |Lf η ω - Lf η' ω|} with hA
  set B : ℕ → Set Ω := fun k => ⋂ l : ℕ, A (1 / ((k : ℝ) + 1)) (1 / ((l : ℝ) + 1)) with hB
  have hB0 : ∀ k, μ (B k) = 0 := by
    intro k
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun γ hγ _ => ?_) zero_le
    obtain ⟨δ, hδ, hle⟩ := hEq.limit_countable hpt hDH hDc (ε := 1 / ((k : ℝ) + 1)) (by positivity)
      (γ := (γ : ℝ≥0∞)) (by exact_mod_cast hγ)
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt hδ
    rw [zero_add]
    refine le_trans (measure_mono fun ω hω => ?_) hle
    obtain ⟨η, hη, η', hη', hd, h⟩ := mem_iInter.1 hω l
    exact ⟨η, hη, η', hη', hd.trans hl, h⟩
  have hsub : {ω | ¬ UniformContinuousOn (fun η => Lf η ω) D} ⊆ ⋃ k, B k := by
    intro ω hω
    rw [mem_ofPred_eq, Metric.uniformContinuousOn_iff] at hω
    push Not at hω
    obtain ⟨ε, hε, h⟩ := hω
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.2 ⟨k, mem_iInter.2 fun l => ?_⟩
    obtain ⟨η, hη, η', hη', hd, hle⟩ := h (1 / ((l : ℝ) + 1)) (by positivity)
    rw [Real.dist_eq] at hle
    exact ⟨η, hη, η', hη', hd, hk.le.trans hle⟩
  exact measure_mono_null hsub (measure_iUnion_null hB0)

end AsymptoticStats
