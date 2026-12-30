import MLEJets.Bridge.ThmGdmlePaper_53y
import AsymptoticStats.ArgmaxNearMax

/-!
# `thm:gdmle`(b), the conclusions of `thm:jointmle` on the Part 1 model

Paper: `supp/part1.tex` l.313-315 (`thm:gdmle`(b): "the conclusions of Theorem `thm:jointmle` hold for the data
`(Y(t))_{t∈Tₙ}`") and `thm:jointmle` (`part3.tex` l.670-679): (a) the ML expansion and its independence from the field
on `D`; (b) `sup_{η∈H}|Lₙ(η) - L(η)| → 0`, `L(η̂) ≥ sup_{H₁}L - o_P(1)`, `M = argmax_{H₁}L` nonempty and compact,
`dist(η̂, M) → 0`, and `η̂ → η̂_∞` when the maximiser is a.s. unique. The grid version is `P3_thm_jointmle_paper`.

* `p1FieldJoint_at_53y` (general, on any Part 1 model with a `P1FieldLink`): as `p1FieldEtaConv_at`, but through
  `unifConv_nearMax_argmax_of_expansion_equicont`: the sup convergence, near-maximality (in both forms),
  `dist(η̂, M) → 0`, `M` nonempty compact, and the a.s.-unique case.
* `fieldJoint_model_53y`: the same on the model `P.model … (fieldOc … Lc)`, with `Lc` the continuous version
  (as `fieldIv_model`).
* **`thm_gdmle_b1_paper_53y`**: on the model of `cor_verify_a_paper` (hypotheses of `cor_verify_a_paper`, plus
  `D ⊆ closure(D°)` and `H` with nonempty interior, `thm:gdmle`(b)), for every closed nonempty `H₁ ⊆ H`: a version `Lc`
  of the field log-likelihood with continuous paths; `M` nonempty compact; independence of the score from the field
  on `D` (`P1FieldIndep`, `thm:jointmle`(a)); and for every maximiser selection over `Θ × H₁`: the expansion
  `û = Γₙ⁻¹Zₙ + o_P(1)`, `sup_H|Lₙ - L| → 0`, `L(η̂) ≥ sup_{H₁}L - o_P(1)`, `dist(η̂, M) → 0`, and `η̂ → η̂_∞` if a.s.
  unique (all in `P₀`-probability, on the path space of the field, the data being `fieldData x n`).
  The expansion in the paper's norming with the `N(0,Γ⁻¹)` limit is `thm_gdmle_a_paper_53y`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK GaussianLean.L2Compression Matrix
open ProbabilityTheory GaussianLean.Density
open AsymptoticStats (FieldEquiv fieldLogLik dataLogLik)
open scoped ENNReal InnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ : Measure E} [IsFiniteMeasure μ] {m : ℕ → ℕ} {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {M : Model (fun n => EuclideanSpace ℝ (Fin (m n))) q N d}
  {D : Set E} {t : ∀ n, Fin (m n) → E} {Qf : N → Measure (E → ℝ)} {Lc : N → (E → ℝ) → ℝ}

/-- **`thm:jointmle`(b) on a Part 1 model with a field link** (see the module docstring). -/
theorem p1FieldJoint_at_53y
    (hL : P1FieldLink μ M D t Qf Lc) (hd3 : LkD3 M.E M.R) (hrate : LkRate M.E M.R)
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hd : M.Dense) (he : M.Equiv H) (hAll : AllHyp M.E M.R U 𝒰 H H₁)
    (hEq' : AsymptoticStats.AsymEquicontInProb (Pb M.E M.E.η₀) (fun n η ω => M.E.L n 0 η ω) H)
    (hreg : MLEJets.FieldRegular Lc H)
    (S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N) (hS : MaxSel M.E.L (Pb M.E M.E.η₀) U H₁ S) :
    (∀ ε > (0 : ℝ), Tendsto (fun n => gaussianField μ
      {x | ∃ η ∈ H, ε ≤ |M.E.L n 0 η (fieldData t n x) - Lc η x|}) atTop (𝓝 0)) ∧
    (∀ δ > (0 : ℝ), Tendsto (fun n => gaussianField μ
      {x | Lc (S n (fieldData t n x)).2 x + δ ≤ sSup ((fun η => Lc η x) '' H₁)}) atTop (𝓝 0)) ∧
    (∀ ε > (0 : ℝ), Tendsto (fun n => gaussianField μ
      {x | ε ≤ Metric.infDist (S n (fieldData t n x)).2 (AsymptoticStats.argmaxSet Lc H₁ x)}) atTop (𝓝 0)) := by
  have hD := hL.dense hd
  have hy : ∀ n, Measurable (fieldData t n) := measurable_fieldData t
  have hlaw : ∀ n, (gaussianField μ).map (fieldData t n) = Pb M.E M.E.η₀ n := hL.law0
  obtain ⟨-, -, -, -, hHc, -, -, -, hH₁H, hH₁c, -⟩ := hAll.1
  have hDA : DAdm (fun (_ : ℕ) (_ : Fin q → ℝ) (_ : N) => (0 : ℝ)) U H :=
    ⟨⟨0, fun _ _ _ _ _ => by simp⟩, fun T ε hε => Eventually.of_forall fun n u v _ _ η _ => by
      simp only [sub_self, abs_zero]; positivity⟩
  have hS0 : MaxSel (fun n u η ω => M.E.L n u η ω + (fun (_ : ℕ) (_ : Fin q → ℝ) (_ : N) => (0 : ℝ)) n u η)
      (Pb M.E M.E.η₀) U H₁ S := by simpa only [add_zero] using hS
  have htight := hrate U 𝒰 H H₁ hAll _ hDA S hS0
  have hd3' := hd3 U 𝒰 H H₁ hAll
  have hpt : ∀ η ∈ H, AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n x => M.E.L n 0 η (fieldData t n x) - Lc η x) := by
    intro η hη
    have := hL.Qf_prob η
    refine convP_congr_ae (fun n => ?_) (AsymptoticStats.field_lk_i_convP μ D (fun n => fieldDesign (t n)) hD.subset
      hD.2 (Qf η) (hL.equiv H he η hη))
    filter_upwards [hL.L_eq n η, hL.version η] with x h1 h2
    rw [h1, h2]
  have htight' : AsymptoticStats.BddP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n x => ‖(S n (fieldData t n x)).1‖) := by
    intro γ hγ
    obtain ⟨K, hK⟩ := htight γ hγ
    exact ⟨K, hK.mono fun n hn =>
      (measure_preimage_le_of_map hy hlaw n {ω | K < |‖(S n ω).1‖|}).trans hn⟩
  have hEq'' : AsymptoticStats.AsymEquicontInProb (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n η x => M.E.L n 0 η (fieldData t n x)) H := by
    intro ε hε γ hγ
    obtain ⟨δ, hδ, hK⟩ := hEq' ε hε γ hγ
    exact ⟨δ, hδ, hK.mono fun n hn => (measure_preimage_le_of_map hy hlaw n
      {ω | ∃ η ∈ H, ∃ η' ∈ H, dist η η' < δ ∧ ε ≤ |M.E.L n 0 η ω - M.E.L n 0 η' ω|}).trans hn⟩
  have hd3'' : ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => gaussianField μ {x | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |M.E.L n u η (fieldData t n x) - M.E.L n 0 η (fieldData t n x) -
        AsymptoticStats.quadCrit (M.E.Γ n M.E.η₀) (M.E.Z n M.E.η₀ (fieldData t n x)) u|}) atTop (𝓝 0) :=
    fun T ε hε => tendsto_preimage_of_map hy hlaw (A := fun n => {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |M.E.L n u η ω - M.E.L n 0 η ω - AsymptoticStats.quadCrit (M.E.Γ n M.E.η₀) (M.E.Z n M.E.η₀ ω) u|})
      (hd3' T ε hε)
  have hmax' : Tendsto (fun n => gaussianField μ {x | ¬ ((S n (fieldData t n x)).1 ∈ U n ∧
      (S n (fieldData t n x)).2 ∈ H₁ ∧ ∀ u ∈ U n, ∀ η ∈ H₁, M.E.L n u η (fieldData t n x) ≤
        M.E.L n (S n (fieldData t n x)).1 (S n (fieldData t n x)).2 (fieldData t n x))}) atTop (𝓝 0) :=
    tendsto_preimage_of_map hy hlaw (A := fun n => {ω | ¬ ((S n ω).1 ∈ U n ∧ (S n ω).2 ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, M.E.L n u η ω ≤ M.E.L n (S n ω).1 (S n ω).2 ω)}) hS
  obtain ⟨h1, hnear, h2⟩ := AsymptoticStats.unifConv_nearMax_argmax_of_expansion_equicont (μ := gaussianField μ) (V := Fin q → ℝ)
    (Ln := fun n u η x => M.E.L n u η (fieldData t n x))
    (Q := fun n u x => AsymptoticStats.quadCrit (M.E.Γ n M.E.η₀) (M.E.Z n M.E.η₀ (fieldData t n x)) u)
    (uh := fun n x => (S n (fieldData t n x)).1) (eh := fun n x => (S n (fieldData t n x)).2) (U := U)
    hHc hH₁c hH₁H hpt hEq'' hreg.1 hreg.2 hd3'' htight' hmax'
  have hH₁k : IsCompact H₁ := hHc.of_isClosed_subset hH₁c hH₁H
  exact ⟨h1, AsymptoticStats.nearMaxSup_of_nearMax hH₁k (fun x => (hreg.2 x).mono hH₁H) hnear, h2⟩

end General

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin d)

namespace P1ScoreFamily

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))

section FieldJoint

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {Θ : Set (Fin q → ℝ)}
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N}

local notation "𝓜g" => P1ScoreFamily.model P K x hx Θ Dset O (P1ScoreFamily.trG P K x hx)
  (P1ScoreFamily.klG P K x hx) (P1ScoreFamily.klM' P K x hx)

/-- **`thm:jointmle`(b) on the Part 1 model** (as `fieldIv_model`, with the conclusions of `p1FieldJoint_at_53y`). -/
theorem fieldJoint_model_53y (hJ : P.JointC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜g))
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp (𝓜g).E (𝓜g).R U 𝒰 H H₁) (hd : (𝓜g).Dense)
    (he : (𝓜g).Equiv H) (hHi : (interior H).Nonempty ∨ H.Subsingleton) :
    ∃ Lc : N → (Ed → ℝ) → ℝ, (∀ η, Lc η =ᵐ[gaussianField P.μ0] fieldLogLik P.μ0 Dset (P.Qf η)) ∧
      MLEJets.FieldRegular Lc H ∧
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N, MaxSel (𝓜g).E.L (Pb (𝓜g).E (𝓜g).E.η₀) U H₁ S →
        (∀ ε > (0 : ℝ), Tendsto (fun n => gaussianField P.μ0
          {y | ∃ η ∈ H, ε ≤ |(𝓜g).E.L n 0 η (fieldData x n y) - Lc η y|}) atTop (𝓝 0)) ∧
        (∀ δ > (0 : ℝ), Tendsto (fun n => gaussianField P.μ0
          {y | Lc (S n (fieldData x n y)).2 y + δ ≤ sSup ((fun η => Lc η y) '' H₁)}) atTop (𝓝 0)) ∧
        (∀ ε > (0 : ℝ), Tendsto (fun n => gaussianField P.μ0
          {y | ε ≤ Metric.infDist (S n (fieldData x n y)).2 (AsymptoticStats.argmaxSet Lc H₁ y)}) atTop (𝓝 0)) := by
  have hUn : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  have hEq : AsymptoticStats.AsymEquicontInProb (Pb (𝓜g).E (𝓜g).E.η₀) (fun n η ω => (𝓜g).E.L n 0 η ω) H := by
    rcases hHi with hHi | hHs
    · exact P.asymEquicont_L_model hx hJ hD hxD hAll hHi
    · intro ε hε γ _
      refine ⟨1, one_pos, Eventually.of_forall fun n => le_of_eq_of_le ?_ bot_le⟩
      refine measure_mono_null (fun ω hω => ?_) measure_empty
      obtain ⟨η, hη, η', hη', -, hle⟩ := hω
      rw [hHs hη hη', sub_self, abs_zero] at hle
      exact absurd hle (not_le.2 hε)
  have hy : ∀ n, Measurable (fieldData x n) := measurable_fieldData x
  have hlaw : ∀ n, (gaussianField P.μ0).map (fieldData x n) = Pb (𝓜g).E (𝓜g).E.η₀ n := P.law0 K x hx
  have hEqF : AsymptoticStats.AsymEquicontInProb (Ω := fun _ => Ed → ℝ) (fun _ => gaussianField P.μ0)
      (fun n η y => (𝓜g).E.L n 0 η (fieldData x n y)) H := by
    intro ε hε γ hγ
    obtain ⟨δ, hδ, hK'⟩ := hEq ε hε γ hγ
    exact ⟨δ, hδ, hK'.mono fun n hn => (measure_preimage_le_of_map hy hlaw n
      {ω | ∃ η ∈ H, ∃ η' ∈ H, dist η η' < δ ∧ ε ≤ |(𝓜g).E.L n 0 η ω - (𝓜g).E.L n 0 η' ω|}).trans hn⟩
  have hfd := P1ScoreFamily.dense_of hK hxD hd
  have hpt : ∀ η ∈ H, TendstoInMeasure (gaussianField P.μ0) (fun n y => (𝓜g).E.L n 0 η (fieldData x n y)) atTop
      (fieldLogLik P.μ0 Dset (P.Qf η)) := by
    intro η hη
    have := P.Qf_prob η
    exact (AsymptoticStats.field_lk_i P.μ0 Dset (fun n => fieldDesign (x n)) hfd.subset hfd.2 (P.Qf η)
      (he η hη)).congr_left fun n => (P.L_eq_field hx n η).symm
  have hmeas : ∀ η ∈ H, Measurable (fieldLogLik P.μ0 Dset (P.Qf η)) :=
    fun η _ => AsymptoticStats.measurable_fieldLogLik _ _ _
  obtain ⟨Lc, hae, hm, hc⟩ := hEqF.exists_continuous_version hpt hmeas
  refine ⟨Lc, hae, ⟨hm, hc⟩, fun S hS => ?_⟩
  set M' := P.model K x hx Θ Dset (P.fieldOc K x hx Dset Lc) (P.trG K x hx) (P.klG K x hx) (P.klM' K x hx)
  have hL : P1FieldLink P.μ0 M' Dset x P.Qf Lc := P.fieldLink hx hK hxD hae
  have hinfo' : InfoAss M' := hinfo
  have hΓ : GammaLink M' := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hnorm : Norming M' := info_norming M' hΓ (fun _ _ => rfl) (fun n => CovData.info_posSemidef _ n _)
    (P.Jm_tendsto hKt hγd) hinfo'
  have hd3 : LkD3 M'.E M'.R := P.lkD3_model hx hJ hD hxD hK hUn hKt hγd hinfo'
  have hrate : LkRate M'.E M'.R := P.lkRate_model hx hJ hD hxD hK hUn hKt hγd hinfo'
    (P.contig_model hx hD hxD hK hΘ hΘU hnorm)
  exact p1FieldJoint_at_53y (M := M') hL hd3 hrate hd he hAll hEq ⟨hm, hc⟩ S hS

end FieldJoint

end P1ScoreFamily

end MLEJets.Bridge

namespace MLEJets.Bridge.P1ScoreLocal'

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric ProbabilityTheory
open MLEJets.GdmleR53y
open AsymptoticStats (fieldLogLik)

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 4000000 in
/-- **`thm:gdmle`(b): the conclusions of `thm:jointmle`** on the model of `cor_verify_a_paper` (G-3); see the module
docstring. Hypotheses: those of `cor_verify_a_paper` without `ηs`, `D ⊆ closure(D°)`, and `H` with nonempty
interior (`thm:gdmle`(b): "`H ⊂ H'` compact and convex with nonempty interior"). -/
theorem thm_gdmle_b1_paper_53y (P : P1ScoreLocal' (q + 1) N d) [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {R : ℝ} (hR : 0 < R) (hd : 0 < d)
    {x : ∀ n, Fin n → E} (hx : ∀ n, Function.Injective (x n)) {Dset : Set E}
    {lo hi : Fin (q + 1) → ℝ} (hbox : ∀ a, lo a < P.θ0 a ∧ P.θ0 a < hi a) (hΘU : Icc lo hi ⊆ P.U)
    (hC2 : P.ScoreC2)
    (hD : Bornology.IsBounded Dset) (hfr : volume (frontier Dset) = 0) (hvol : 0 < (volume (closure Dset)).toReal)
    (hxD : ∀ n j, x n j ∈ Dset) (hdes : Part1Lower.AssDesign Dset x) (hDint : Dset ⊆ closure (interior Dset))
    (hu : ∀ ω, P.Dℓ P.θ0 P.η0 ω (Pi.single 0 1) = 1) (hγ0 : P.γ 0 = 0)
    (hγ : ∀ j : Fin q, P.γ j.succ = (d : ℝ) / 2)
    (hdiff : ∀ j : Fin q, Differentiable ℝ fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) {Cg : ℝ}
    (hgrad : ∀ (j : Fin q) ω, ‖fderiv ℝ (fun ω => P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1)) ω‖ ≤
      Cg * GaussianLean.R1.wP ((d : ℝ) / 2 + 1) ω)
    {Cω ρ1 : ℝ} (hCω : 0 ≤ Cω) (hℓd : ∀ ω, ρ1 ≤ ‖ω‖ → DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) ω)
    (hℓb : ∀ ω, ρ1 ≤ ‖ω‖ → ‖fderiv ℝ (P.ℓ P.θ0 P.η0) ω‖ ≤ Cω / (1 + ‖ω‖))
    {σ : Fin q → E → ℝ} {M : ℝ} (hσm : ∀ j, Measurable (σ j)) (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ (j : Fin q) ω, R ≤ ‖ω‖ →
      |‖ω‖ ^ ((d : ℝ) / 2) * P.Dℓ P.θ0 P.η0 ω (Pi.single j.succ 1) - Part1Lower.dirN (σ j) ω| ≤ η)
    (hA : (Part1Lower.gramDir σ).PosDef)
    (G : (Fin q → ℝ) → E → ℝ) (hfac : ∀ ϑ ∈ Icc lo hi, ∀ ω, P.ℓ ϑ P.η0 ω = ϑ 0 + G (Fin.tail ϑ) ω)
    [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    {H : Set N} (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hη₀ : P.η0 ∈ H) (hHi : (interior H).Nonempty) :
    let Pe := (P1ScoreLocal.retΘ P.toLocal isCompact_Icc (convex_Icc lo hi) hΘU
      (mem_of_mem_nhds (box_nhds hbox))).extend R hR
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Icc lo hi) Dset
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) Dset)
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    -- (a): the score is asymptotically independent of the field on `D`
    P1FieldIndep Pe.μ0 M.E (fun n => x (n + 1)) Dset ∧
    ∀ H₁ : Set N, H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty →
    ∃ Lc : N → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ,
      (∀ η, Lc η =ᵐ[gaussianField Pe.μ0] fieldLogLik Pe.μ0 Dset (Pe.Qf η)) ∧ MLEJets.FieldRegular Lc H ∧
      -- (b): `M = argmax_{H₁} L` nonempty and compact
      (∀ y, (AsymptoticStats.argmaxSet Lc H₁ y).Nonempty ∧ IsCompact (AsymptoticStats.argmaxSet Lc H₁ y)) ∧
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin (q + 1) → ℝ) × N,
        MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
        -- (b): `sup_H |Lₙ - L| → 0`
        (∀ ε > (0 : ℝ), Tendsto (fun n => gaussianField Pe.μ0
          {y | ∃ η ∈ H, ε ≤ |M.E.L n 0 η (fieldData (fun n => x (n + 1)) n y) - Lc η y|}) atTop (𝓝 0)) ∧
        -- (b): `L(η̂) ≥ sup_{H₁} L - o_P(1)`
        (∀ δ > (0 : ℝ), Tendsto (fun n => gaussianField Pe.μ0
          {y | Lc (S n (fieldData (fun n => x (n + 1)) n y)).2 y + δ ≤ sSup ((fun η => Lc η y) '' H₁)})
          atTop (𝓝 0)) ∧
        -- (b): `dist(η̂, M) → 0`
        (∀ ε > (0 : ℝ), Tendsto (fun n => gaussianField Pe.μ0
          {y | ε ≤ Metric.infDist (S n (fieldData (fun n => x (n + 1)) n y)).2
            (AsymptoticStats.argmaxSet Lc H₁ y)}) atTop (𝓝 0)) ∧
        -- (b): a.s. unique maximiser `η̂_∞` ⇒ `η̂ → η̂_∞`
        (∀ einf : (EuclideanSpace ℝ (Fin d) → ℝ) → N,
          (∀ᵐ y ∂(gaussianField Pe.μ0), AsymptoticStats.argmaxSet Lc H₁ y = {einf y}) →
          TendstoInMeasure (gaussianField Pe.μ0) (fun n y => (S n (fieldData (fun n => x (n + 1)) n y)).2)
            atTop einf) := by
  intro Pe M
  have hint : (intrinsicInterior ℝ H).Nonempty := by
    obtain ⟨y, hy⟩ := hHi
    exact ⟨y, interior_subset_intrinsicInterior hy⟩
  obtain ⟨-, -, hinfo, hid, -, -⟩ := P.cor_verify_a_paper hR hd hx hbox hΘU hC2 hD hfr hvol hxD hdes
    hu hγ0 hγ hdiff hgrad hCω hℓd hℓb hσm hσb hlim hA G hfac hH hHR hHc hHv hη₀ hint hη₀
  have hΘc : IsCompact (Icc lo hi) := isCompact_Icc
  have hΘcv : Convex ℝ (Icc lo hi) := convex_Icc lo hi
  have hΘ : Icc lo hi ∈ 𝓝 P.θ0 := box_nhds hbox
  set K : ℕ → ℕ := fun n => n + 1
  set x' : ∀ n, Fin (K n) → E := fun n => x (n + 1)
  have hx' : ∀ n, Function.Injective (x' n) := fun n => hx (n + 1)
  have hxD' : ∀ n j, x' n j ∈ Dset := fun n j => hxD (n + 1) j
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hR
  have hΘU' := P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)
  have hKt : Tendsto K atTop atTop := tendsto_add_atTop_nat 1
  have hK : ∀ n, 1 ≤ K n := fun n => Nat.le_add_left 1 n
  have hγd : ∀ a : Fin (q + 1), 2 * Pe.γ a ≤ d := fun a => by
    refine Fin.cases ?_ (fun j => ?_) a
    · show 2 * P.γ 0 ≤ d
      rw [hγ0, mul_zero]; exact Nat.cast_nonneg d
    · show 2 * P.γ j.succ ≤ d
      rw [hγ j]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hH' : H ⊆ Pe.H' := fun η hη => ⟨hH hη, hHR hη⟩
  have hDense : M.Dense := dense_of_assDesign_53y hd hdes hDint
  have hinfo' : InfoAss (P1ScoreFamily.model Pe K x' hx' (Icc lo hi) Dset (P1ScoreFamily.fieldOt Pe K x' hx' Dset)
      (P1ScoreFamily.trG Pe K x' hx') (P1ScoreFamily.klG Pe K x' hx') (P1ScoreFamily.klM' Pe K x' hx')) := hinfo
  have hF := Pe.fieldThm_t hx' hD hxD' hK hΘ hΘU' hKt hγd hinfo'
  have hlan := genlan_P1Score_model Pe hx' hD hxD' hK hΘ hΘU' hF hKt hγd hinfo' (H₂ := H) (Hc := H)
    ⟨hHc, hHv, subset_rfl, hH'⟩ hη₀
  have hindep := (hlan.2.2 hDense).1
  refine ⟨hindep, fun H₁ hH₁H hH₁c hH₁n => ?_⟩
  have hΓ : GammaLink M := fun n => Pe.info_scale K x' hx' (Pe.Δn K x' hx') n Pe.η0
  have hnorm : Norming M := info_norming M hΓ (fun _ _ => rfl) (fun n => CovData.info_posSemidef _ n _)
    (Pe.Jm_tendsto hKt hγd) hinfo
  have hV := Pe.verifyLemma_model hx' (O := Pe.fieldO K x' hx' Dset) (trE2 := Pe.trG K x' hx')
    (kl₁ := Pe.klG K x' hx') (kl₂ := Pe.klM' K x' hx') hD hxD' hK hΘ hΘU'
  have hKL := P1ScoreFamily.klComparable_model Pe K x' hx' (Icc lo hi) Dset (Pe.fieldO K x' hx' Dset)
  have hAll := allHyp_of_verify M hV hKL hid hH' hH₁H hH₁c hH₁n Pe.ellipP Pe.scoreP hnorm
  obtain ⟨Lc, hver, hreg, hconcl⟩ := Pe.fieldJoint_model_53y hx' hJ hD hxD' hK hΘ hΘU' hKt hγd hinfo hAll hDense
    (fun η hη => Pe.fieldEquiv hD (hH' hη)) (Or.inl hHi)
  have hH₁k : IsCompact H₁ := hHc.of_isClosed_subset hH₁c hH₁H
  refine ⟨Lc, hver, hreg, fun y => ?_, fun S hS => ?_⟩
  · -- `M` nonempty and compact
    have hcont : ContinuousOn (fun η => Lc η y) H₁ := (hreg.2 y).mono hH₁H
    obtain ⟨η₁, hη₁, hmax⟩ := hH₁k.exists_isMaxOn hH₁n hcont
    have heq : AsymptoticStats.argmaxSet Lc H₁ y = H₁ ∩ (fun η => Lc η y) ⁻¹' Set.Ici (Lc η₁ y) := by
      ext η
      simp only [AsymptoticStats.argmaxSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_Ici]
      constructor
      · rintro ⟨hη, hle⟩; exact ⟨hη, hle η₁ hη₁⟩
      · rintro ⟨hη, hle⟩; exact ⟨hη, fun η' hη' => (isMaxOn_iff.1 hmax η' hη').trans hle⟩
    refine ⟨⟨η₁, hη₁, fun η' hη' => isMaxOn_iff.1 hmax η' hη'⟩, ?_⟩
    rw [heq]
    exact hH₁k.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hH₁c isClosed_Ici)
      Set.inter_subset_left
  · obtain ⟨h1, h2, h3⟩ := hconcl S hS
    refine ⟨h1, h2, h3, fun einf hae => tendstoInMeasure_iff_dist.2 fun ε hε => ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h3 ε hε) (fun _ => bot_le)
      fun n => measure_mono_ae ?_
    filter_upwards [hae] with y hy hmem
    show ε ≤ Metric.infDist _ _
    rw [hy, Metric.infDist_singleton]
    exact hmem

end MLEJets.Bridge.P1ScoreLocal'
