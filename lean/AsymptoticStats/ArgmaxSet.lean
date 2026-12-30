import AsymptoticStats.Basic

/-!
# Uniform convergence in probability on compacts, and consistency for argmax sets

Two general tools of asymptotic statistics, on a **sequence of probability spaces** `(Ω n, Pₙ)` with outer
probabilities (as `ConvP`, `BddP` in `AsymptoticStats.Basic`), used for `thm:lk-field`(iv) of the MLE-jets paper.

## Uniform convergence from pointwise convergence and equicontinuity

* `LipInProb P X H`: `η ↦ Xₙ(η)` is Lipschitz on `H` with an `O_P(1)` constant:
  for every `γ > 0` there is `K` with `Pₙ(∃ η, η' ∈ H, K·dist(η,η') < |Xₙ(η) - Xₙ(η')|) ≤ γ` for large `n`.
* `AsymEquicontInProb P X H`: asymptotic equicontinuity in probability (for every `ε, γ > 0` there is `δ > 0` with
  `Pₙ(∃ η, η' ∈ H, dist(η,η') < δ, |Xₙ(η) - Xₙ(η')| ≥ ε) ≤ γ` for large `n`).
* `LipInProb.asymEquicontInProb`: Lipschitz in probability ⇒ asymptotically equicontinuous.
* `asymEquicontInProb_const`: a fixed process on a fixed finite measure space with measurable marginals and
  continuous paths on a compact `H` is asymptotically equicontinuous (the bad events are contained in measurable
  events over a countable dense subset, which decrease to `∅`).
* `unifConvP_of_pointwise`: **`H` compact, `Xₙ(η) - Yₙ(η) → 0` in probability for each `η ∈ H`, both asymptotically
  equicontinuous ⇒ `sup_H |Xₙ - Yₙ| → 0` in (outer) probability** (finite `δ`-net).

## Argmax sets

For a random function `L(η, ω)` with continuous paths on a compact `H₁` and measurable marginals, under a finite
measure `μ`, let `M(ω) = argmaxSet L H₁ ω` be its set of maximizers on `H₁`.

* `tendsto_infDist_argmaxSet`: if `η̂ₙ` is a near maximizer in probability (`P*(η̂ₙ ∉ H₁ or
  L(η̂ₙ) + δ ≤ L(η) for some η ∈ H₁) → 0` for every `δ > 0`, i.e. `sup_{H₁} L - L(η̂ₙ) ≤ o_P(1)`), then
  `infDist(η̂ₙ, M) → 0` in outer probability. This is the `G_ε` argument of the paper; the measurability of `G_ε`
  is avoided: the bad event is covered by finitely many measurable events `{S ≤ T_c + δ, T_c < S}` built from the
  suprema `S`, `T_c` of `L` over countable dense subsets of `H₁` and of the (deterministic) pieces
  `H₁ ∩ closedBall c (ε/2)` of a finite cover, which decrease to `∅` as `δ ↓ 0`.
* `tendsto_dist_of_argmaxSet_singleton`: if moreover `M(ω) = {θ(ω)}` almost surely, `η̂ₙ → θ` in outer probability.
* `nearMax_of_unifConv`: near maximizers of `Lₙ` are near maximizers of `L` when `sup_{H₁}|Lₙ - L| → 0`.

New relative to Mathlib. No `sorry`, no `axiom`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace AsymptoticStats

section Uniform

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {E : Type*} [PseudoMetricSpace E]

/-- `η ↦ Xₙ(η)` is **Lipschitz on `H` with an `O_P(1)` constant** (outer probability): for every `γ > 0` there is
`K` such that `Pₙ(∃ η, η' ∈ H, K·dist(η,η') < |Xₙ(η) - Xₙ(η')|) ≤ γ` for all large `n`. -/
def LipInProb (P : ∀ n, Measure (Ω n)) (X : ∀ n, E → Ω n → ℝ) (H : Set E) : Prop :=
  ∀ γ > (0 : ℝ≥0∞), ∃ K : ℝ, ∀ᶠ n in atTop,
    P n {ω | ∃ η ∈ H, ∃ η' ∈ H, K * dist η η' < |X n η ω - X n η' ω|} ≤ γ

/-- **Asymptotic equicontinuity in probability** on `H` (outer probability). -/
def AsymEquicontInProb (P : ∀ n, Measure (Ω n)) (X : ∀ n, E → Ω n → ℝ) (H : Set E) : Prop :=
  ∀ ε > (0 : ℝ), ∀ γ > (0 : ℝ≥0∞), ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
    P n {ω | ∃ η ∈ H, ∃ η' ∈ H, dist η η' < δ ∧ ε ≤ |X n η ω - X n η' ω|} ≤ γ

/-- Lipschitz with an `O_P(1)` constant ⇒ asymptotically equicontinuous in probability. -/
theorem LipInProb.asymEquicontInProb {P : ∀ n, Measure (Ω n)} {X : ∀ n, E → Ω n → ℝ} {H : Set E}
    (h : LipInProb P X H) : AsymEquicontInProb P X H := by
  intro ε hε γ hγ
  obtain ⟨K, hK⟩ := h γ hγ
  have hK1 : 0 < |K| + 1 := by positivity
  refine ⟨ε / (|K| + 1), div_pos hε hK1, hK.mono fun n hn => le_trans (measure_mono ?_) hn⟩
  rintro ω ⟨η, hη, η', hη', hd, hle⟩
  refine ⟨η, hη, η', hη', ?_⟩
  have h0 : 0 ≤ dist η η' := dist_nonneg
  have h1 : K * dist η η' ≤ |K| * dist η η' := mul_le_mul_of_nonneg_right (le_abs_self K) h0
  have h2 : |K| * dist η η' ≤ |K| * (ε / (|K| + 1)) := mul_le_mul_of_nonneg_left hd.le (abs_nonneg K)
  have h3 : |K| * (ε / (|K| + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hK1]; nlinarith [abs_nonneg K]
  linarith

/-- **Uniform convergence in probability on a compact set** from pointwise convergence in probability and
asymptotic equicontinuity of both processes (finite `δ`-net argument):
`sup_{η ∈ H}|Xₙ(η) - Yₙ(η)| → 0` in outer probability. -/
theorem unifConvP_of_pointwise {P : ∀ n, Measure (Ω n)} {X Y : ∀ n, E → Ω n → ℝ} {H : Set E}
    (hH : IsCompact H) (hpt : ∀ η ∈ H, ConvP P (fun n ω => X n η ω - Y n η ω))
    (hX : AsymEquicontInProb P X H) (hY : AsymEquicontInProb P Y H) :
    ∀ ε > (0 : ℝ), Tendsto (fun n => P n {ω | ∃ η ∈ H, ε ≤ |X n η ω - Y n η ω|}) atTop (𝓝 0) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro γ hγ
  have hγ3 : 0 < γ / 3 := ENNReal.div_pos hγ.ne' (by norm_num)
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δX, hδX, hX'⟩ := hX (ε / 3) hε3 (γ / 3) hγ3
  obtain ⟨δY, hδY, hY'⟩ := hY (ε / 3) hε3 (γ / 3) hγ3
  obtain ⟨t, htH, htf, hcov⟩ := hH.finite_cover_balls (lt_min hδX hδY)
  have hsum : Tendsto (fun n => ∑ x ∈ htf.toFinset, P n {ω | ε / 3 ≤ |X n x ω - Y n x ω|}) atTop
      (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := htf.toFinset)]
    exact tendsto_finsetSum _ fun x hx => hpt x (htH (htf.mem_toFinset.1 hx)) _ hε3
  filter_upwards [hX', hY', ENNReal.tendsto_nhds_zero.1 hsum _ hγ3] with n h1 h2 h3
  calc P n {ω | ∃ η ∈ H, ε ≤ |X n η ω - Y n η ω|}
      ≤ P n ({ω | ∃ η ∈ H, ∃ η' ∈ H, dist η η' < δX ∧ ε / 3 ≤ |X n η ω - X n η' ω|} ∪
          {ω | ∃ η ∈ H, ∃ η' ∈ H, dist η η' < δY ∧ ε / 3 ≤ |Y n η ω - Y n η' ω|} ∪
          ⋃ x ∈ htf.toFinset, {ω | ε / 3 ≤ |X n x ω - Y n x ω|}) := by
        apply measure_mono
        rintro ω ⟨η, hη, hle⟩
        obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (hcov hη)
        have hxH := htH hxt
        have hd : dist η x < min δX δY := hx
        by_contra hc
        simp only [mem_union, mem_ofPred_eq, mem_iUnion, Set.Finite.mem_toFinset, not_or,
          not_exists, not_and, not_le] at hc
        have a1 := hc.1.1 η hη x hxH (lt_of_lt_of_le hd (min_le_left _ _))
        have a2 := hc.1.2 η hη x hxH (lt_of_lt_of_le hd (min_le_right _ _))
        have a3 := hc.2 x hxt
        have : |X n η ω - Y n η ω| ≤ |X n η ω - X n x ω| + |X n x ω - Y n x ω| + |Y n η ω - Y n x ω| := by
          calc |X n η ω - Y n η ω| = |(X n η ω - X n x ω) + (X n x ω - Y n x ω) - (Y n η ω - Y n x ω)| := by
                ring_nf
            _ ≤ _ := by
                refine (abs_sub _ _).trans ?_
                gcongr
                exact abs_add_le _ _
        linarith
    _ ≤ P n {ω | ∃ η ∈ H, ∃ η' ∈ H, dist η η' < δX ∧ ε / 3 ≤ |X n η ω - X n η' ω|} +
          P n {ω | ∃ η ∈ H, ∃ η' ∈ H, dist η η' < δY ∧ ε / 3 ≤ |Y n η ω - Y n η' ω|} +
          ∑ x ∈ htf.toFinset, P n {ω | ε / 3 ≤ |X n x ω - Y n x ω|} := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        · exact measure_union_le _ _
        · exact measure_biUnion_finset_le _ _
    _ ≤ γ / 3 + γ / 3 + γ / 3 := by gcongr
    _ = γ := ENNReal.add_thirds γ

/-- A point of a set `H` contained in the closure of `D ⊆ H` is approximated, together with the value of a function
continuous on `H`, by points of `D`. -/
lemma exists_mem_dense_near_of_continuousOn {f : E → ℝ} {H D : Set E} (hDH : D ⊆ H) (hD : H ⊆ closure D)
    (hf : ContinuousOn f H) {η : E} (hη : η ∈ H) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∃ d ∈ D, dist d η < ρ ∧ |f d - f η| < σ := by
  obtain ⟨ρ', hρ', hc⟩ := Metric.continuousWithinAt_iff.1 (hf η hη) σ hσ
  have hcl := hD hη
  obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.1 hcl (min ρ ρ') (lt_min hρ hρ')
  rw [dist_comm] at hd
  refine ⟨d, hdD, lt_of_lt_of_le hd (min_le_left _ _), ?_⟩
  have := hc (hDH hdD) (lt_of_lt_of_le hd (min_le_right _ _))
  rwa [Real.dist_eq] at this

/-- `|a - b| ≤ |a - c| + |c - e| + |e - b|`. -/
lemma abs_sub_le_three_argmaxSet (a b c e : ℝ) : |a - b| ≤ |a - c| + |c - e| + |e - b| := by
  have := abs_sub_le a c e
  have := abs_sub_le a e b
  linarith

/-- **A fixed process with continuous paths is asymptotically equicontinuous**: on a fixed finite measure space,
a process `Y(η, ω)` with measurable marginals `Y(η)`, `η ∈ H`, and continuous paths on a compact `H` satisfies
`AsymEquicontInProb` for the constant sequence. (The bad events are contained in measurable events over a countable
dense subset of `H`, which decrease to `∅` by uniform continuity of each path.) -/
theorem asymEquicontInProb_const {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsFiniteMeasure μ]
    {Y : E → Ω₀ → ℝ} {H : Set E} (hH : IsCompact H) (hmeas : ∀ η ∈ H, Measurable (Y η))
    (hcont : ∀ ω, ContinuousOn (fun η => Y η ω) H) :
    AsymEquicontInProb (Ω := fun _ => Ω₀) (fun _ => μ) (fun _ => Y) H := by
  intro ε hε γ hγ
  obtain ⟨D, hDH, hDc, hHD⟩ := hH.isSeparable.exists_countable_dense_subset
  let C : ℕ → Set Ω₀ := fun k =>
    ⋃ d ∈ D, ⋃ d' ∈ D, ({_ω | dist d d' < 1 / ((k : ℝ) + 1)} ∩ {ω | ε / 2 < |Y d ω - Y d' ω|})
  have hCm : ∀ k, MeasurableSet (C k) := fun k =>
    MeasurableSet.biUnion hDc fun d hd => MeasurableSet.biUnion hDc fun d' hd' =>
      (MeasurableSet.const _).inter
        (measurableSet_lt measurable_const ((hmeas d (hDH hd)).sub (hmeas d' (hDH hd'))).abs)
  have hanti : Antitone C := by
    intro k k' hkk' ω hω
    simp only [C, mem_iUnion, mem_inter_iff, mem_ofPred_eq] at hω ⊢
    obtain ⟨d, hd, d', hd', hdd, hlt⟩ := hω
    refine ⟨d, hd, d', hd', lt_of_lt_of_le hdd ?_, hlt⟩
    gcongr
  have hempty : ⋂ k, C k = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
      (hH.uniformContinuousOn_of_continuous (hcont ω)) (ε / 2) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun hω => ?_⟩
    simp only [C, mem_iUnion, mem_inter_iff, mem_ofPred_eq] at hω
    obtain ⟨d, hd, d', hd', hdd, hlt⟩ := hω
    have := hu d (hDH hd) d' (hDH hd') (lt_trans hdd hk)
    rw [Real.dist_eq] at this
    linarith
  have hlim : Tendsto (fun k => μ (C k)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := μ) (fun k => (hCm k).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rwa [hempty, measure_empty] at this
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 hlim γ hγ).exists
  refine ⟨1 / ((k : ℝ) + 1), by positivity, Eventually.of_forall fun n => le_trans (measure_mono ?_) hk⟩
  rintro ω ⟨η, hη, η', hη', hd, hle⟩
  have hρ : 0 < (1 / ((k : ℝ) + 1) - dist η η') / 2 := by linarith
  obtain ⟨d, hdD, hdη, hfd⟩ :=
    exists_mem_dense_near_of_continuousOn hDH hHD (hcont ω) hη hρ (show 0 < ε / 8 by positivity)
  obtain ⟨d', hdD', hdη', hfd'⟩ :=
    exists_mem_dense_near_of_continuousOn hDH hHD (hcont ω) hη' hρ (show 0 < ε / 8 by positivity)
  simp only [C, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  refine ⟨d, hdD, d', hdD', ?_, ?_⟩
  · have h4 := dist_triangle4 d η η' d'
    rw [dist_comm η' d'] at h4
    linarith
  · have h5 := abs_sub_le_three_argmaxSet (Y η ω) (Y η' ω) (Y d ω) (Y d' ω)
    rw [abs_sub_comm (Y η ω) (Y d ω)] at h5
    linarith

end Uniform

/-! ### Argmax sets -/

section Argmax

variable {E : Type*} [PseudoMetricSpace E] {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- The (random) set of maximizers of `η ↦ L(η, ω)` on `H₁`. -/
def argmaxSet (L : E → Ω₀ → ℝ) (H₁ : Set E) (ω : Ω₀) : Set E :=
  {η | η ∈ H₁ ∧ ∀ η' ∈ H₁, L η' ω ≤ L η ω}

/-- On a compact `K`, a function continuous on `K` is bounded by its supremum over a dense subset `D ⊆ K`. -/
lemma le_iSup_dense_of_continuousOn {f : E → ℝ} {K D : Set E} (hK : IsCompact K) (hDK : D ⊆ K)
    (hKD : K ⊆ closure D) (hf : ContinuousOn f K) {η : E} (hη : η ∈ K) : f η ≤ ⨆ d : D, f d := by
  have hbdd : BddAbove (range fun d : D => f d) := by
    obtain ⟨B, hB⟩ := hK.bddAbove_image hf
    refine ⟨B, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact hB (mem_image_of_mem f (hDK d.2))
  exact ContinuousWithinAt.closure_le (hKD hη) ((hf η hη).mono hDK) continuousWithinAt_const
    fun y hy => le_ciSup hbdd (⟨y, hy⟩ : D)

/-- **Consistency for the argmax set** (the `G_ε` argument of `thm:lk-field`(iv)). Let `L(η, ω)` have measurable
marginals and continuous paths on a compact `H₁`, under a finite measure `μ`, and let `η̂ₙ` be a near maximizer in
probability: for every `δ > 0`, `μ*(η̂ₙ ∉ H₁ or L(η̂ₙ) + δ ≤ L(η) for some η ∈ H₁) → 0` (that is,
`sup_{H₁} L - L(η̂ₙ) ≤ o_P(1)`). Then `infDist(η̂ₙ, M) → 0` in outer probability, `M(ω)` the set of maximizers of
`L(·, ω)` on `H₁`. No measurability of `η̂ₙ` is needed. -/
theorem tendsto_infDist_argmaxSet {μ : Measure Ω₀} [IsFiniteMeasure μ] {L : E → Ω₀ → ℝ} {H₁ : Set E}
    (hH₁ : IsCompact H₁) (hmeas : ∀ η ∈ H₁, Measurable (L η))
    (hcont : ∀ ω, ContinuousOn (fun η => L η ω) H₁) {eh : ℕ → Ω₀ → E}
    (hmax : ∀ δ > (0 : ℝ), Tendsto (fun n => μ {ω | eh n ω ∉ H₁ ∨ ∃ η ∈ H₁, L (eh n ω) ω + δ ≤ L η ω})
      atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ε ≤ infDist (eh n ω) (argmaxSet L H₁ ω)}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨t, -, htf, hcov⟩ := hH₁.finite_cover_balls (half_pos hε)
  obtain ⟨D₀, hD₀H, hD₀c, hHD₀⟩ := hH₁.isSeparable.exists_countable_dense_subset
  have hKc : ∀ c, IsCompact (H₁ ∩ closedBall c (ε / 2)) := fun c => hH₁.inter_right isClosed_closedBall
  choose D hDK hDc hKD using fun c => (hKc c).isSeparable.exists_countable_dense_subset
  have : Countable D₀ := hD₀c.to_subtype
  have : ∀ c, Countable (D c) := fun c => (hDc c).to_subtype
  let S : Ω₀ → ℝ := fun ω => ⨆ d : D₀, L d ω
  let T : E → Ω₀ → ℝ := fun c ω => ⨆ d : D c, L d ω
  have hSm : Measurable S := Measurable.iSup fun d => hmeas d (hD₀H d.2)
  have hTm : ∀ c, Measurable (T c) := fun c => Measurable.iSup fun d => hmeas d (hDK c d.2).1
  let B : E → ℕ → Set Ω₀ := fun c k => {ω | S ω ≤ T c ω + 1 / ((k : ℝ) + 1)} ∩ {ω | T c ω < S ω}
  have hBlim : ∀ c, Tendsto (fun k => μ (B c k)) atTop (𝓝 0) := by
    intro c
    have hBm : ∀ k, MeasurableSet (B c k) := fun k =>
      (measurableSet_le hSm ((hTm c).add measurable_const)).inter (measurableSet_lt (hTm c) hSm)
    have hanti : Antitone (B c) := by
      intro k k' hkk' ω hω
      refine ⟨show S ω ≤ T c ω + 1 / ((k : ℝ) + 1) from le_trans hω.1 ?_, hω.2⟩
      gcongr
    have hempty : ⋂ k, B c k = ∅ := by
      ext ω
      simp only [mem_iInter, mem_empty_iff_false, iff_false]
      intro hall
      have hle : S ω ≤ T c ω := by
        refine le_of_forall_pos_lt_add fun e he => ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
        have := (hall k).1
        simp only [mem_ofPred_eq] at this
        linarith
      exact absurd (hall 0).2 (not_lt.2 hle)
    have := tendsto_measure_iInter_atTop (μ := μ) (fun k => (hBm k).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rwa [hempty, measure_empty] at this
  have hsumlim : Tendsto (fun k => ∑ c ∈ htf.toFinset, μ (B c k)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := htf.toFinset)]
    exact tendsto_finsetSum _ fun c _ => hBlim c
  have hincl : ∀ n (k : ℕ), {ω | ε ≤ infDist (eh n ω) (argmaxSet L H₁ ω)} ⊆
      {ω | eh n ω ∉ H₁ ∨ ∃ η ∈ H₁, L (eh n ω) ω + 1 / ((k : ℝ) + 1) ≤ L η ω} ∪
        ⋃ c ∈ htf.toFinset, B c k := by
    intro n k ω hω
    simp only [mem_ofPred_eq] at hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, Set.Finite.mem_toFinset] at hc
    push Not at hc
    obtain ⟨⟨hin, hlt⟩, hB⟩ := hc
    obtain ⟨c, hct, hcb⟩ := mem_iUnion₂.1 (hcov hin)
    have hcb' : dist (eh n ω) c < ε / 2 := hcb
    have hK : eh n ω ∈ H₁ ∩ closedBall c (ε / 2) := ⟨hin, mem_closedBall.2 hcb'.le⟩
    apply hB c hct
    refine ⟨?_, ?_⟩
    · have h1 : S ω ≤ L (eh n ω) ω + 1 / ((k : ℝ) + 1) := by
        have : Nonempty D₀ := (closure_nonempty_iff.1 ⟨_, hHD₀ hin⟩).to_subtype
        exact ciSup_le fun d => (hlt d (hD₀H d.2)).le
      have h2 : L (eh n ω) ω ≤ T c ω :=
        le_iSup_dense_of_continuousOn (hKc c) (hDK c) (hKD c) ((hcont ω).mono inter_subset_left) hK
      show S ω ≤ T c ω + 1 / ((k : ℝ) + 1)
      linarith
    · obtain ⟨ηs, hηs, hmaxη⟩ := (hKc c).exists_isMaxOn ⟨_, hK⟩ ((hcont ω).mono inter_subset_left)
      have hnot : ηs ∉ argmaxSet L H₁ ω := by
        intro hm
        have h1 : infDist (eh n ω) (argmaxSet L H₁ ω) ≤ dist (eh n ω) ηs := infDist_le_dist_of_mem hm
        have h2 : dist (eh n ω) ηs ≤ dist (eh n ω) c + dist c ηs := dist_triangle _ _ _
        have h3 : dist c ηs ≤ ε / 2 := by rw [dist_comm]; exact mem_closedBall.1 hηs.2
        linarith
      simp only [argmaxSet, mem_ofPred_eq, not_and, not_forall, not_le] at hnot
      obtain ⟨η', hη', hlt'⟩ := hnot hηs.1
      have h1 : T c ω ≤ L ηs ω := by
        have : Nonempty (D c) := (closure_nonempty_iff.1 ⟨_, hKD c hK⟩).to_subtype
        exact ciSup_le fun d => isMaxOn_iff.1 hmaxη _ (hDK c d.2)
      have h2 : L η' ω ≤ S ω := le_iSup_dense_of_continuousOn hH₁ hD₀H hHD₀ (hcont ω) hη'
      show T c ω < S ω
      linarith
  rw [ENNReal.tendsto_nhds_zero]
  intro γ hγ
  have hγ2 : 0 < γ / 2 := ENNReal.half_pos hγ.ne'
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 hsumlim _ hγ2).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hmax (1 / ((k : ℝ) + 1)) (by positivity)) _ hγ2] with n hn
  calc μ {ω | ε ≤ infDist (eh n ω) (argmaxSet L H₁ ω)}
      ≤ μ ({ω | eh n ω ∉ H₁ ∨ ∃ η ∈ H₁, L (eh n ω) ω + 1 / ((k : ℝ) + 1) ≤ L η ω} ∪
        ⋃ c ∈ htf.toFinset, B c k) := measure_mono (hincl n k)
    _ ≤ μ {ω | eh n ω ∉ H₁ ∨ ∃ η ∈ H₁, L (eh n ω) ω + 1 / ((k : ℝ) + 1) ≤ L η ω} +
        ∑ c ∈ htf.toFinset, μ (B c k) :=
      (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ γ / 2 + γ / 2 := add_le_add hn hk
    _ = γ := ENNReal.add_halves γ

/-- **Singleton argmax**: if moreover `M(ω) = {θ(ω)}` almost surely, then `η̂ₙ → θ` in outer probability. -/
theorem tendsto_dist_of_argmaxSet_singleton {μ : Measure Ω₀} [IsFiniteMeasure μ] {L : E → Ω₀ → ℝ}
    {H₁ : Set E} (hH₁ : IsCompact H₁) (hmeas : ∀ η ∈ H₁, Measurable (L η))
    (hcont : ∀ ω, ContinuousOn (fun η => L η ω) H₁) {eh : ℕ → Ω₀ → E}
    (hmax : ∀ δ > (0 : ℝ), Tendsto (fun n => μ {ω | eh n ω ∉ H₁ ∨ ∃ η ∈ H₁, L (eh n ω) ω + δ ≤ L η ω})
      atTop (𝓝 0))
    {θ : Ω₀ → E} (hsing : ∀ᵐ ω ∂μ, argmaxSet L H₁ ω = {θ ω}) :
    ∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ε ≤ dist (eh n ω) (θ ω)}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_infDist_argmaxSet hH₁ hmeas hcont hmax ε hε) (fun _ => bot_le) fun n => ?_
  refine measure_mono_ae ?_
  filter_upwards [hsing] with ω hω hmem
  change ε ≤ dist (eh n ω) (θ ω) at hmem
  rwa [hω, infDist_singleton]

omit [PseudoMetricSpace E] in
/-- Near maximizers of `Lₙ` on `H₁` are near maximizers of `L` when `sup_{H₁}|Lₙ - L| → 0` in outer probability. -/
theorem nearMax_of_unifConv {μ : Measure Ω₀} {Ln : ℕ → E → Ω₀ → ℝ} {L : E → Ω₀ → ℝ} {H₁ : Set E}
    {eh : ℕ → Ω₀ → E}
    (hunif : ∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ∃ η ∈ H₁, ε ≤ |Ln n η ω - L η ω|}) atTop (𝓝 0))
    (hmax : ∀ δ > (0 : ℝ), Tendsto (fun n => μ {ω | eh n ω ∉ H₁ ∨ ∃ η ∈ H₁, Ln n (eh n ω) ω + δ ≤ Ln n η ω})
      atTop (𝓝 0)) :
    ∀ δ > (0 : ℝ), Tendsto (fun n => μ {ω | eh n ω ∉ H₁ ∨ ∃ η ∈ H₁, L (eh n ω) ω + δ ≤ L η ω})
      atTop (𝓝 0) := by
  intro δ hδ
  have hs := (hmax (δ / 3) (by positivity)).add (hunif (δ / 3) (by positivity))
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
    fun n => (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra hc
  push Not at hc
  obtain ⟨⟨hin, hlt⟩, hu⟩ := hc
  rcases hω with h | ⟨η, hη, hle⟩
  · exact h hin
  have a := abs_lt.1 (hu _ hin)
  have b := abs_lt.1 (hu η hη)
  have c := hlt η hη
  linarith

omit [PseudoMetricSpace E] in
/-- **Near maximization of the profile from a uniform expansion** (the step `Lₙ(η̂) ≥ sup_{H₁} Lₙ - o_P(1)` of
`thm:lk-field`(iv)). Let `(ûₙ, η̂ₙ)` maximize `Lₙ(u, η)` over `Uₙ × H₁` with outer probability tending to one, let
`ûₙ = O_P(1)`, and let `Lₙ(u, η) - Lₙ(0, η) - Qₙ(u)` tend to zero uniformly over `‖u‖ ≤ T`, `η ∈ H₁`, in outer
probability, for every `T` (any `Qₙ` not depending on `η`; (d3) has `Qₙ(u) = uᵀZₙ - ½uᵀΓₙu`). Then `η̂ₙ` is a near
maximizer of `Lₙ(0, ·)` on `H₁`. -/
theorem nearMax_profile_of_expansion {V : Type*} [NormedAddCommGroup V] {μ : Measure Ω₀}
    {Ln : ℕ → V → E → Ω₀ → ℝ} {Q : ℕ → V → Ω₀ → ℝ} {H₁ : Set E} {U : ℕ → Set V}
    (hd3 : ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ u : V, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |Ln n u η ω - Ln n 0 η ω - Q n u ω|}) atTop (𝓝 0))
    {uh : ℕ → Ω₀ → V} {eh : ℕ → Ω₀ → E}
    (htight : BddP (Ω := fun _ => Ω₀) (fun _ => μ) (fun n ω => ‖uh n ω‖))
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, Ln n u η ω ≤ Ln n (uh n ω) (eh n ω) ω)}) atTop (𝓝 0)) :
    ∀ δ > (0 : ℝ), Tendsto (fun n => μ {ω | eh n ω ∉ H₁ ∨ ∃ η ∈ H₁, Ln n 0 (eh n ω) ω + δ ≤ Ln n 0 η ω})
      atTop (𝓝 0) := by
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro γ hγ
  have hγ3 : 0 < γ / 3 := ENNReal.div_pos hγ.ne' (by norm_num)
  obtain ⟨T, hT⟩ := htight (γ / 3) hγ3
  filter_upwards [hT, ENNReal.tendsto_nhds_zero.1 hmax _ hγ3,
    ENNReal.tendsto_nhds_zero.1 (hd3 T (δ / 2) (by positivity)) _ hγ3] with n h1 h2 h3
  calc μ {ω | eh n ω ∉ H₁ ∨ ∃ η ∈ H₁, Ln n 0 (eh n ω) ω + δ ≤ Ln n 0 η ω}
      ≤ μ ({ω | T < |‖uh n ω‖|} ∪ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
          ∀ u ∈ U n, ∀ η ∈ H₁, Ln n u η ω ≤ Ln n (uh n ω) (eh n ω) ω)} ∪
          {ω | ∃ u : V, ‖u‖ ≤ T ∧ ∃ η ∈ H₁, δ / 2 ≤ |Ln n u η ω - Ln n 0 η ω - Q n u ω|}) := by
        apply measure_mono
        intro ω hω
        by_contra hc
        simp only [mem_union, mem_ofPred_eq] at hc hω
        push Not at hc
        obtain ⟨⟨hT', hU, hH, hM⟩, hR⟩ := hc
        rw [abs_norm] at hT'
        rcases hω with h | ⟨η, hη, hle⟩
        · exact h hH
        have a := abs_lt.1 (hR (uh n ω) hT' η hη)
        have b := abs_lt.1 (hR (uh n ω) hT' (eh n ω) hH)
        have c := hM (uh n ω) hU η hη
        linarith
    _ ≤ μ {ω | T < |‖uh n ω‖|} + μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
          ∀ u ∈ U n, ∀ η ∈ H₁, Ln n u η ω ≤ Ln n (uh n ω) (eh n ω) ω)} +
          μ {ω | ∃ u : V, ‖u‖ ≤ T ∧ ∃ η ∈ H₁, δ / 2 ≤ |Ln n u η ω - Ln n 0 η ω - Q n u ω|} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ γ / 3 + γ / 3 + γ / 3 := by gcongr
    _ = γ := ENNReal.add_thirds γ

/-- **`thm:lk-field`(iv), general form.** On a fixed finite measure space, let `Lₙ(u, η)` be random functions of
`(u, η) ∈ V × E`, `Lf(η)` a random function with measurable marginals and continuous paths on a compact `H`, and
`H₁ ⊆ H` closed. Assume:
* (pointwise, from (i)) `Lₙ(0, η) - Lf(η) → 0` in probability for each `η ∈ H`;
* (the Lipschitz part of (d3)) `η ↦ Lₙ(0, η)` is Lipschitz on `H` with an `O_P(1)` constant;
* (the expansion part of (d3), on `H₁`) `sup_{‖u‖≤T, η∈H₁}|Lₙ(u,η) - Lₙ(0,η) - Qₙ(u)| → 0` for every `T`;
* (from (d1)) `ûₙ = O_P(1)`, and `(ûₙ, η̂ₙ)` maximizes `Lₙ` over `Uₙ × H₁` with outer probability `→ 1`.
Then `sup_H |Lₙ(0, ·) - Lf| → 0` and `infDist(η̂ₙ, argmax_{H₁} Lf) → 0` in outer probability. -/
theorem unifConv_and_argmax_of_expansion {V : Type*} [NormedAddCommGroup V] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {Ln : ℕ → V → E → Ω₀ → ℝ} {Q : ℕ → V → Ω₀ → ℝ} {Lf : E → Ω₀ → ℝ}
    {H H₁ : Set E} {U : ℕ → Set V} (hH : IsCompact H) (hH₁c : IsClosed H₁) (hH₁H : H₁ ⊆ H)
    (hpt : ∀ η ∈ H, ConvP (Ω := fun _ => Ω₀) (fun _ => μ) (fun n ω => Ln n 0 η ω - Lf η ω))
    (hLip : LipInProb (Ω := fun _ => Ω₀) (fun _ => μ) (fun n η ω => Ln n 0 η ω) H)
    (hmeas : ∀ η ∈ H, Measurable (Lf η)) (hcont : ∀ ω, ContinuousOn (fun η => Lf η ω) H)
    (hd3 : ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ u : V, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |Ln n u η ω - Ln n 0 η ω - Q n u ω|}) atTop (𝓝 0))
    {uh : ℕ → Ω₀ → V} {eh : ℕ → Ω₀ → E}
    (htight : BddP (Ω := fun _ => Ω₀) (fun _ => μ) (fun n ω => ‖uh n ω‖))
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, Ln n u η ω ≤ Ln n (uh n ω) (eh n ω) ω)}) atTop (𝓝 0)) :
    (∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ∃ η ∈ H, ε ≤ |Ln n 0 η ω - Lf η ω|}) atTop (𝓝 0)) ∧
    (∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ε ≤ infDist (eh n ω) (argmaxSet Lf H₁ ω)}) atTop
      (𝓝 0)) := by
  have hunif := unifConvP_of_pointwise (Ω := fun _ => Ω₀) (P := fun _ => μ)
    (X := fun n η ω => Ln n 0 η ω) (Y := fun _ => Lf) hH hpt hLip.asymEquicontInProb
    (asymEquicontInProb_const hH hmeas hcont)
  refine ⟨hunif, ?_⟩
  have hH₁ : IsCompact H₁ := hH.of_isClosed_subset hH₁c hH₁H
  have hunif₁ : ∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ∃ η ∈ H₁, ε ≤ |Ln n 0 η ω - Lf η ω|}) atTop
      (𝓝 0) := fun ε hε =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hunif ε hε) (fun _ => bot_le)
      fun n => measure_mono fun ω ⟨η, hη, h⟩ => ⟨η, hH₁H hη, h⟩
  exact tendsto_infDist_argmaxSet hH₁ (fun η hη => hmeas η (hH₁H hη)) (fun ω => (hcont ω).mono hH₁H)
    (nearMax_of_unifConv hunif₁ (nearMax_profile_of_expansion hd3 htight hmax))

end Argmax

end AsymptoticStats
