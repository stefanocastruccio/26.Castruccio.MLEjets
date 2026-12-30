import AsymptoticStats.MorreyHolder

/-!
# Near-maximality of the limit criterion at the estimator, and the argmax set

Complements `AsymptoticStats.unifConv_and_argmax_of_expansion_equicont` (`MorreyHolder.lean`) with the remaining
conclusions of `thm:lk-field`(iv) / `thm:jointmle`(b):

* `unifConv_nearMax_argmax_of_expansion_equicont`: in addition to uniform convergence and `dist(η̂, M) → 0`, the
  limit criterion is near-maximal at `η̂`: `P(η̂ ∉ H₁ ∨ ∃ η ∈ H₁, L(η̂) + δ ≤ L(η)) → 0`;
* `nearMaxSup_of_nearMax`: the same in the form `L(η̂) ≥ sup_{H₁} L - o_P(1)`;
* `argmaxSet_nonempty`, `isCompact_argmaxSet`: for paths continuous on a compact `H₁`, the argmax set is nonempty and
  compact;
* `tendstoInMeasure_of_argmaxSet_eq_singleton`: an almost surely unique maximiser `η̂_∞` gives `η̂ → η̂_∞` in
  probability.

All class 1 (no `sorry`, no `axiom`).
-/

namespace AsymptoticStats

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal

section ArgmaxSup

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {E : Type*} [PseudoMetricSpace E]

/-- `unifConv_and_argmax_of_expansion_equicont` with the near-maximality of the limit criterion at `η̂` also
exported. -/
theorem unifConv_nearMax_argmax_of_expansion_equicont {V : Type*} [NormedAddCommGroup V] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {Ln : ℕ → V → E → Ω₀ → ℝ} {Q : ℕ → V → Ω₀ → ℝ} {Lf : E → Ω₀ → ℝ}
    {H H₁ : Set E} {U : ℕ → Set V} (hH : IsCompact H) (hH₁c : IsClosed H₁) (hH₁H : H₁ ⊆ H)
    (hpt : ∀ η ∈ H, ConvP (Ω := fun _ => Ω₀) (fun _ => μ) (fun n ω => Ln n 0 η ω - Lf η ω))
    (hEq : AsymEquicontInProb (Ω := fun _ => Ω₀) (fun _ => μ) (fun n η ω => Ln n 0 η ω) H)
    (hmeas : ∀ η ∈ H, Measurable (Lf η)) (hcont : ∀ ω, ContinuousOn (fun η => Lf η ω) H)
    (hd3 : ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ u : V, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |Ln n u η ω - Ln n 0 η ω - Q n u ω|}) atTop (𝓝 0))
    {uh : ℕ → Ω₀ → V} {eh : ℕ → Ω₀ → E}
    (htight : BddP (Ω := fun _ => Ω₀) (fun _ => μ) (fun n ω => ‖uh n ω‖))
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, Ln n u η ω ≤ Ln n (uh n ω) (eh n ω) ω)}) atTop (𝓝 0)) :
    (∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ∃ η ∈ H, ε ≤ |Ln n 0 η ω - Lf η ω|}) atTop (𝓝 0)) ∧
    (∀ δ > (0 : ℝ), Tendsto (fun n => μ {ω | eh n ω ∉ H₁ ∨ ∃ η ∈ H₁, Lf (eh n ω) ω + δ ≤ Lf η ω})
      atTop (𝓝 0)) ∧
    (∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ε ≤ infDist (eh n ω) (argmaxSet Lf H₁ ω)}) atTop
      (𝓝 0)) := by
  obtain ⟨h1, h2⟩ := unifConv_and_argmax_of_expansion_equicont hH hH₁c hH₁H hpt hEq hmeas hcont hd3 htight hmax
  refine ⟨h1, ?_, h2⟩
  have hunif₁ : ∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ∃ η ∈ H₁, ε ≤ |Ln n 0 η ω - Lf η ω|}) atTop
      (𝓝 0) := fun ε hε =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 ε hε) (fun _ => bot_le)
      fun n => measure_mono fun ω ⟨η, hη, h⟩ => ⟨η, hH₁H hη, h⟩
  exact nearMax_of_unifConv hunif₁ (nearMax_profile_of_expansion hd3 htight hmax)

/-- **Near-maximality in sup form**: `L(η̂) ≥ sup_{H₁} L - o_P(1)`, for paths continuous on a compact `H₁`. -/
theorem nearMaxSup_of_nearMax {μ : Measure Ω₀} {L : E → Ω₀ → ℝ} {H₁ : Set E} (hK : IsCompact H₁)
    (hcont : ∀ ω, ContinuousOn (fun η => L η ω) H₁) {eh : ℕ → Ω₀ → E}
    (h : ∀ δ > (0 : ℝ), Tendsto (fun n => μ {ω | eh n ω ∉ H₁ ∨ ∃ η ∈ H₁, L (eh n ω) ω + δ ≤ L η ω})
      atTop (𝓝 0)) :
    ∀ δ > (0 : ℝ), Tendsto (fun n => μ {ω | L (eh n ω) ω + δ ≤ sSup ((fun η => L η ω) '' H₁)})
      atTop (𝓝 0) := by
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ) (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  have hω' : L (eh n ω) ω + δ ≤ sSup ((fun η => L η ω) '' H₁) := hω
  show eh n ω ∉ H₁ ∨ ∃ η ∈ H₁, L (eh n ω) ω + δ ≤ L η ω
  by_cases he : eh n ω ∈ H₁
  · obtain ⟨x, hx, hmx⟩ := hK.exists_isMaxOn ⟨_, he⟩ (hcont ω)
    have hs : sSup ((fun η => L η ω) '' H₁) = L x ω :=
      IsGreatest.csSup_eq ⟨mem_image_of_mem _ hx, by
        rintro _ ⟨y, hy, rfl⟩; exact isMaxOn_iff.1 hmx y hy⟩
    rw [hs] at hω'
    exact Or.inr ⟨x, hx, hω'⟩
  · exact Or.inl he

/-- For a path continuous on a compact nonempty `H₁`, the argmax set is nonempty. -/
theorem argmaxSet_nonempty {L : E → Ω₀ → ℝ} {H₁ : Set E} {ω : Ω₀} (hK : IsCompact H₁) (hne : H₁.Nonempty)
    (hc : ContinuousOn (fun η => L η ω) H₁) : (argmaxSet L H₁ ω).Nonempty := by
  obtain ⟨x, hx, hmx⟩ := hK.exists_isMaxOn hne hc
  exact ⟨x, hx, fun η hη => isMaxOn_iff.1 hmx η hη⟩

/-- For a path continuous on a compact closed `H₁`, the argmax set is compact. -/
theorem isCompact_argmaxSet {L : E → Ω₀ → ℝ} {H₁ : Set E} {ω : Ω₀} (hK : IsCompact H₁) (hKc : IsClosed H₁)
    (hc : ContinuousOn (fun η => L η ω) H₁) : IsCompact (argmaxSet L H₁ ω) := by
  rcases H₁.eq_empty_or_nonempty with h | hne
  · have : argmaxSet L H₁ ω = ∅ := by ext η; simp [argmaxSet, h]
    rw [this]; exact isCompact_empty
  obtain ⟨x, hx, hmx⟩ := hK.exists_isMaxOn hne hc
  have heq : argmaxSet L H₁ ω = H₁ ∩ (fun η => L η ω) ⁻¹' Ici (L x ω) := by
    ext η
    simp only [argmaxSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici]
    constructor
    · rintro ⟨hη, h⟩; exact ⟨hη, h x hx⟩
    · rintro ⟨hη, h⟩; exact ⟨hη, fun η' hη' => (isMaxOn_iff.1 hmx η' hη').trans h⟩
  rw [heq]
  exact hK.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hKc isClosed_Ici) inter_subset_left

/-- **Unique maximiser**: if the argmax set is almost surely the singleton `{η̂_∞}`, consistency for the argmax set
gives `η̂ → η̂_∞` in probability. -/
theorem tendstoInMeasure_of_argmaxSet_eq_singleton {μ : Measure Ω₀} {L : E → Ω₀ → ℝ} {H₁ : Set E}
    {eh : ℕ → Ω₀ → E} {einf : Ω₀ → E} (huniq : ∀ᵐ ω ∂μ, argmaxSet L H₁ ω = {einf ω})
    (h : ∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ε ≤ infDist (eh n ω) (argmaxSet L H₁ ω)}) atTop (𝓝 0)) :
    TendstoInMeasure μ eh atTop einf := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine (h ε hε).congr fun n => measure_congr ?_
  filter_upwards [huniq] with ω hω
  simp only [hω, infDist_singleton]

end ArgmaxSup

end AsymptoticStats
