import MLEJets.GaussianPartC5

/-!
# Transport of experiments along changes of coordinates, and rebasing

Two operations on the skeleton's experiments `Exper` (`MLEJets.Skeleton.Tools`) that do not change any of the
statistical conclusions of `thm:lk-main` that the skeleton states (`LANAt`, `ScoreMoments`, `ScoreCLT`, the `c1`–`c5`
conclusions, `ExpandsUnder`):

* `experMap X g`: the image of the experiment under measurable equivalences `gₙ : Ωₙ ≃ᵐ βₙ` of the sample spaces
  (laws `gₙ(P_{u,η})`, statistics composed with `gₙ⁻¹`). Used with `gₙ(y) = Σₙ(0,η₀)^{-1/2} y`: *whitening*.
* `rebase X`: the same experiment with the log-likelihood ratio taken relative to the base point of each nuisance,
  `L'ₙ(u,η) = Lₙ(u,η) - Lₙ(0,η) = log dP_{u,η}/dP_{0,η}` (the skeleton's convention is `log dP_{u,η}/dP₀`; only the
  difference `Lₙ(u,η) - Lₙ(0,η)` enters `LANAt`). This is needed because the builder's `IsGaussianExperAt X η …`
  requires `Lₙ(0,η) = 0`, i.e. the log-likelihood relative to `P_{ϑ₀,η}`, which is not the skeleton's convention when
  `η ≠ η₀`.

The efficiency conclusions `LamAt`, `AttainsAt` also transfer back from the image experiment
(`lamAt_of_experMap`, `attainsAt_of_experMap`, through `tendstoInDistribution_map_equiv_iff`), and are unchanged by
rebasing (`lamAt_rebase_iff`, `attainsAt_rebase_iff`).

All results are class 1 (no hypotheses beyond the stated ones).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK

variable {Ω β : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (β n)] {q : ℕ} {N : Type*}

/-- The image of an experiment under measurable equivalences `gₙ : Ωₙ ≃ᵐ βₙ`: laws `gₙ(P_{u,η})`, log-likelihood
ratios, scores and score fields composed with `gₙ⁻¹`, same information (and information field) and true nuisance. -/
noncomputable def experMap (X : Exper Ω q N) (g : ∀ n, Ω n ≃ᵐ β n) : Exper β q N where
  P n u η := (X.P n u η).map (g n)
  η₀ := X.η₀
  L n u η y := X.L n u η ((g n).symm y)
  Z n η y := X.Z n η ((g n).symm y)
  Γ := X.Γ
  sc n u η y := X.sc n u η ((g n).symm y)
  I := X.I

/-- The experiment with log-likelihood ratios relative to the base point of each nuisance:
`L'ₙ(u,η) = Lₙ(u,η) - Lₙ(0,η)`. -/
def rebase (X : Exper Ω q N) : Exper Ω q N where
  P := X.P
  η₀ := X.η₀
  L n u η ω := X.L n u η ω - X.L n 0 η ω
  Z := X.Z
  Γ := X.Γ
  sc := X.sc
  I := X.I

/-- Contiguity of image sequences under measurable equivalences gives contiguity of the original sequences. -/
lemma contig_of_contig_map {P Q : ∀ n, Measure (Ω n)} (g : ∀ n, Ω n ≃ᵐ β n)
    (h : Contig (fun n => (P n).map (g n)) (fun n => (Q n).map (g n))) : Contig P Q := by
  intro A hA
  have key : ∀ (μ : ∀ n, Measure (Ω n)) n, (μ n).map (g n) ((g n).symm ⁻¹' A n) = μ n (A n) := by
    intro μ n
    rw [(g n).map_apply]
    congr 1
    ext x
    simp
  have h' := h (fun n => (g n).symm ⁻¹' A n) (by simpa only [key P] using hA)
  simpa only [key Q] using h'

/-- Mutual contiguity of image sequences gives mutual contiguity of the original sequences. -/
lemma mutContig_of_mutContig_map {P Q : ∀ n, Measure (Ω n)} (g : ∀ n, Ω n ≃ᵐ β n)
    (h : MutContig (fun n => (P n).map (g n)) (fun n => (Q n).map (g n))) : MutContig P Q :=
  ⟨contig_of_contig_map g h.1, contig_of_contig_map g h.2⟩

/-- `o_P(1)` along a change of coordinates (arbitrary statistics): restatement of
`AsymptoticStats.convP_map_measurableEquiv_iff` with the skeleton's `ConvP`. -/
lemma convP_map_iff {P : ∀ n, Measure (Ω n)} (g : ∀ n, Ω n ≃ᵐ β n) {F : ∀ n, β n → ℝ} :
    ConvP (fun n => (P n).map (g n)) F ↔ ConvP P (fun n ω => F n (g n ω)) :=
  AsymptoticStats.convP_map_measurableEquiv_iff g

/-- **Convergence in distribution along a change of coordinates**: for measurable equivalences `gᵢ`,
`Fᵢ ⇒ Z` under the image laws `gᵢ(μᵢ)` iff `Fᵢ ∘ gᵢ ⇒ Z` under `μᵢ`. -/
lemma tendstoInDistribution_map_equiv_iff {ι : Type*} {Ω β : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, MeasurableSpace (β i)] {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω' : Type*} [MeasurableSpace Ω'] (g : ∀ i, Ω i ≃ᵐ β i) {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure ((μ i).map (g i))] {F : ∀ i, β i → E}
    {l : Filter ι} {Z : Ω' → E} {μ' : Measure Ω'} [IsProbabilityMeasure μ'] :
    TendstoInDistribution F l Z (fun i => (μ i).map (g i)) μ' ↔
      TendstoInDistribution (fun i ω => F i (g i ω)) l Z μ μ' := by
  have hiff : ∀ i, AEMeasurable (F i) ((μ i).map (g i)) ↔ AEMeasurable (fun ω => F i (g i ω)) (μ i) :=
    fun i => aemeasurable_map_equiv_iff (g i)
  have hmap : ∀ i, AEMeasurable (F i) ((μ i).map (g i)) →
      ((μ i).map (g i)).map (F i) = (μ i).map (fun ω => F i (g i ω)) := fun i hF =>
    AEMeasurable.map_map_of_aemeasurable hF (g i).measurable.aemeasurable
  constructor
  · intro h
    refine ⟨fun i => (hiff i).1 (h.forall_aemeasurable i), h.aemeasurable_limit, ?_⟩
    have e : (fun i => ((μ i).map (fun ω => F i (g i ω))).toProbabilityMeasure) =
        fun i => (((μ i).map (g i)).map (F i)).toProbabilityMeasure := by
      funext i
      congr 1
      exact (hmap i (h.forall_aemeasurable i)).symm
    rw [e]; exact h.tendsto
  · intro h
    have hF : ∀ i, AEMeasurable (F i) ((μ i).map (g i)) := fun i => (hiff i).2 (h.forall_aemeasurable i)
    refine ⟨hF, h.aemeasurable_limit, ?_⟩
    have e : (fun i => (((μ i).map (g i)).map (F i)).toProbabilityMeasure) =
        fun i => ((μ i).map (fun ω => F i (g i ω))).toProbabilityMeasure := by
      funext i
      congr 1
      exact hmap i (hF i)
    rw [e]; exact h.tendsto

section Lemmas

variable (X : Exper Ω q N) (g : ∀ n, Ω n ≃ᵐ β n)

@[simp] lemma experMap_η₀ : (experMap X g).η₀ = X.η₀ := rfl
@[simp] lemma experMap_Γ : (experMap X g).Γ = X.Γ := rfl
@[simp] lemma rebase_η₀ : (rebase X).η₀ = X.η₀ := rfl
@[simp] lemma rebase_Γ : (rebase X).Γ = X.Γ := rfl

lemma pb_experMap (η : N) : Pb (experMap X g) η = fun n => (Pb X η n).map (g n) := rfl

/-- `LANAt` is invariant under a change of coordinates. -/
theorem lanAt_experMap_iff (η : N) : LANAt (experMap X g) η ↔ LANAt X η := by
  unfold LANAt
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  rw [pb_experMap, convP_map_iff]
  simp [experMap]

/-- The score moments are invariant under a change of coordinates. -/
theorem scoreMoments_experMap_iff : ScoreMoments (experMap X g) ↔ ScoreMoments X := by
  unfold ScoreMoments
  refine forall_congr' fun n => forall_congr' fun a => forall_congr' fun b => ?_
  rw [pb_experMap, (g n).measurableEmbedding.integral_map, (g n).measurableEmbedding.integral_map]
  simp [experMap]

/-- The score CLT (characteristic-function form) is invariant under a change of coordinates. -/
theorem scoreCLT_experMap_iff : ScoreCLT (experMap X g) ↔ ScoreCLT X := by
  unfold ScoreCLT
  refine forall_congr' fun t => imp_congr_right fun _ => ?_
  have : ∀ n, ∫ ω, Complex.exp (Complex.I * ((t n ⬝ᵥ (experMap X g).Z n (experMap X g).η₀ ω : ℝ) : ℂ))
      ∂(Pb (experMap X g) (experMap X g).η₀ n) =
      ∫ ω, Complex.exp (Complex.I * ((t n ⬝ᵥ X.Z n X.η₀ ω : ℝ) : ℂ)) ∂(Pb X X.η₀ n) := by
    intro n
    rw [experMap_η₀, pb_experMap, (g n).measurableEmbedding.integral_map]
    simp [experMap]
  simp only [this]
  rfl

/-- `‖Zₙ(η) - Zₙ(η')‖ = o_P(1)` under `P_{ϑ₀,η''}` is invariant under a change of coordinates. -/
theorem convP_score_sub_experMap_iff (η η' η'' : N) :
    ConvP (Pb (experMap X g) η'') (fun n ω => ‖(experMap X g).Z n η ω - (experMap X g).Z n η' ω‖) ↔
      ConvP (Pb X η'') (fun n ω => ‖X.Z n η ω - X.Z n η' ω‖) := by
  rw [pb_experMap, convP_map_iff]
  simp [experMap]

/-- Mutual contiguity of base laws transfers back from the image experiment. -/
theorem mutContig_of_experMap {η η' : N} (h : MutContig (Pb (experMap X g) η) (Pb (experMap X g) η')) :
    MutContig (Pb X η) (Pb X η') :=
  mutContig_of_mutContig_map g h

/-- Efficient expansions are invariant under a change of coordinates (the estimator is composed with `gₙ⁻¹`). -/
theorem expandsUnder_experMap_iff (T : ∀ n, Ω n → Fin q → ℝ) (ηZ ηP : N) :
    ExpandsUnder (experMap X g) (fun n y => T n ((g n).symm y)) ηZ ηP ↔ ExpandsUnder X T ηZ ηP := by
  unfold ExpandsUnder
  rw [pb_experMap, convP_map_iff]
  simp [experMap]

/-- `LANAt` is invariant under rebasing. -/
theorem lanAt_rebase_iff (η : N) : LANAt (rebase X) η ↔ LANAt X η := by
  unfold LANAt
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  have : (fun n ω => ((rebase X).L n (u n) η ω - (rebase X).L n 0 η ω) -
      (u n ⬝ᵥ (rebase X).Z n η ω - quad ((rebase X).Γ n η) (u n) / 2)) =
      fun n ω => (X.L n (u n) η ω - X.L n 0 η ω) - (u n ⬝ᵥ X.Z n η ω - quad (X.Γ n η) (u n) / 2) := by
    funext n ω
    simp only [rebase, sub_self, sub_zero]
  rw [this]
  rfl

lemma pb_rebase (η : N) : Pb (rebase X) η = Pb X η := rfl

theorem scoreMoments_rebase_iff : ScoreMoments (rebase X) ↔ ScoreMoments X := Iff.rfl

theorem scoreCLT_rebase_iff : ScoreCLT (rebase X) ↔ ScoreCLT X := Iff.rfl

theorem expandsUnder_rebase_iff (T : ∀ n, Ω n → Fin q → ℝ) (ηZ ηP : N) :
    ExpandsUnder (rebase X) T ηZ ηP ↔ ExpandsUnder X T ηZ ηP := Iff.rfl

/-- `LamAt` is invariant under rebasing (it does not involve `L`). -/
theorem lamAt_rebase_iff (η : N) : LamAt (rebase X) η ↔ LamAt X η := Iff.rfl

/-- `AttainsAt` is invariant under rebasing (it does not involve `L`). -/
theorem attainsAt_rebase_iff (T : ∀ n, Ω n → Fin q → ℝ) (η : N) :
    AttainsAt (rebase X) T η ↔ AttainsAt X T η := Iff.rfl

/-- **The local minimax / convolution theorem transfers back from the image experiment**: a regular estimator `Tₙ`
of `X` jointly convergent with `Zₙ(η)` gives the regular estimator `Tₙ ∘ gₙ⁻¹` of `experMap X g`, with the same limit
laws. -/
theorem lamAt_of_experMap {η : N} (h : LamAt (experMap X g) η) : LamAt X η := by
  intro hP φ Γ hφ hΓ hΓpd
  have hP' : ∀ n u, IsProbabilityMeasure ((X.P n u η).map (g n)) := fun n u =>
    inferInstance
  have H := h hP' φ Γ hφ hΓ hΓpd
  intro T L _ hT J _ hJ
  refine H (fun k y => T k ((g (φ k)).symm y)) L (fun v => ?_) J ?_
  · exact (tendstoInDistribution_map_equiv_iff (fun k => g (φ k))).2 (by simpa using hT v)
  · exact (tendstoInDistribution_map_equiv_iff (fun k => g (φ k))).2 (by simpa [experMap] using hJ)

/-- **Attainment transfers back from the image experiment**: if `Tₙ ∘ gₙ⁻¹` attains the bound for `experMap X g`,
then `Tₙ` attains it for `X`. -/
theorem attainsAt_of_experMap {T : ∀ n, Ω n → Fin q → ℝ} {η : N}
    (h : AttainsAt (experMap X g) (fun n y => T n ((g n).symm y)) η) : AttainsAt X T η := by
  intro hP hTm φ Γ hφ hΓ hΓpd v
  have hP' : ∀ n u, IsProbabilityMeasure ((X.P n u η).map (g n)) := fun n u =>
    inferInstance
  have hTm' : ∀ n, AEMeasurable (fun y => T n ((g n).symm y)) ((X.P n 0 η).map (g n)) := fun n =>
    (aemeasurable_map_equiv_iff (g n)).2 (by
      have e : ((fun y => T n ((g n).symm y)) ∘ g n) = T n := funext fun x => by simp
      rw [e]; exact hTm n)
  have H := h hP' hTm' φ Γ hφ hΓ hΓpd v
  have := (tendstoInDistribution_map_equiv_iff (fun k => g (φ k))).1 H
  simpa using this

end Lemmas

end MLEJets.Bridge
