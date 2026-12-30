import MLEJets.Bridge.IdentifyFieldP1
import MLEJets.Bridge.ComposePart1
import MLEJets.FieldArgmax

/-!
# `thm:lk-field` plugged into the Part 1 skeleton: `FieldThm` derived

With the meaning link `P1FieldLink` (`MLEJets.Bridge.IdentifyFieldP1`) for the opaque premises (`M.Dense`,
`M.Equiv H`) and conclusions (`M.O.indep`, `M.O.expConv H`, `M.O.etaConv H₁ S`) of `FieldThm`, and the links of the
Gaussian experiment (`IsCovExper`, `PaperHyp0`, `RepMatches`, `AllMatches`), the named hypothesis
`FieldThm M.E M.R M.O M.Dense M.Equiv` is derived (`fieldThm_of_paperHyps`):

* `ii`: `p1FieldIndep_of_paperHyps` (`field_lk_ii_mixing`);
* `iii`: `p1FieldExpConv_of_paperHyps` (`field_lk_iii_llr`, `field_lk_iii_mutContig`);
* `iv`: `p1FieldEtaConv_of_paperHyps`: the argmax argument (`AsymptoticStats.unifConv_and_argmax_of_expansion`) on the
  path space, with (i) from `field_lk_i_convP` and the link, (d3) (`LkD3`, derived:
  `lkD3_of_lkSupMatWithin`/`lkSupMatWithin_of_resUnif`/`lkResUnif_of_paperHyps`) and the rate (`LkRate`, derived:
  `lkRate_lkD2_of_paperHyps_tailHS`) transported from the data spaces to the path space through the law of the
  data (`law0`); remaining named hypotheses `LkNuisLip` ((d3), Lipschitz part) and `FieldRegular Lc H`.

The `_paper` theorems without `FieldThm`: `genlan_of_norming_field_paper`, `genlan_field_paper` (only (ii), (iii)
used: no further named hypothesis), `genmle_b_of_norming_field_paper`, `genmle_b_field_paper` (field (iv):
`LkNuisLip`, `FieldRegular`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open AsymptoticStats (FieldEquiv dataLLRVec dataLogLik fieldLogLik field_lk_i_convP field_lk_i_sub field_lk_ii_mixing
  field_lk_iii_llr field_lk_iii_mutContig llrLimit measurable_dataLogLik measurable_fieldLogLik measurable_quadScore
  quadScore quadScoreCov)

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open scoped Matrix.Norms.L2Operator
open MLEJets.DeriveSup (lkSupMatWithin_of_resUnif)
open MLEJets.DeriveRes (lkResUnif_of_paperHyps)

set_option linter.unusedSectionVars false

section Transport

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P₀ : Measure Ω₀}
  {P : ∀ n, Measure (Ω n)} {y : ∀ n, Ω₀ → Ω n}

lemma measure_preimage_le_of_map (hy : ∀ n, Measurable (y n)) (hlaw : ∀ n, P₀.map (y n) = P n) (n : ℕ)
    (A : Set (Ω n)) : P₀ (y n ⁻¹' A) ≤ P n A := by
  rw [← hlaw n]; exact Measure.le_map_apply (hy n).aemeasurable A

lemma tendsto_preimage_of_map (hy : ∀ n, Measurable (y n)) (hlaw : ∀ n, P₀.map (y n) = P n)
    {A : ∀ n, Set (Ω n)} (h : Tendsto (fun n => P n (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => P₀ (y n ⁻¹' A n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => measure_preimage_le_of_map hy hlaw n (A n)

end Transport

section Part1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ : Measure E} [IsFiniteMeasure μ] {m : ℕ → ℕ} {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} {C : CovData m q N} {F : FinRep q N m}
  {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {M : Model (fun n => EuclideanSpace ℝ (Fin (m n))) q N d}
  {D : Set E} {t : ∀ n, Fin (m n) → E} {Qf : N → Measure (E → ℝ)} {Lc : N → (E → ℝ) → ℝ}

/-- **Concrete (iv) derived** (`thm:lk-field`(iv) for the Part 1 experiment, on the path space). -/
theorem p1FieldEtaConv_of_paperHyps [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V) (hM : RepMatches M.E M.R C F) (hA : AllMatches M.E M.R C F)
    (hL : P1FieldLink μ M D t Qf Lc) (hlip : MLEJets.LkNuisLip M.E M.R)
    (hreg : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp M.E M.R U 𝒰 H H₁ → MLEJets.FieldRegular Lc H) :
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), M.Dense → M.Equiv H → AllHyp M.E M.R U 𝒰 H H₁ →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel M.E.L (Pb M.E M.E.η₀) U H₁ S →
        P1FieldEtaConv (q := q) μ t Lc H₁ S := by
  intro U 𝒰 H H₁ hd he hAll S hS
  have hD := hL.dense hd
  have hy : ∀ n, Measurable (fieldData t n) := measurable_fieldData t
  have hlaw : ∀ n, (gaussianField μ).map (fieldData t n) = Pb M.E M.E.η₀ n := hL.law0
  have hd3 : LkD3 M.E M.R :=
    lkD3_of_lkSupMatWithin hX (lkSupMatWithin_of_resUnif hX h0 hA (lkResUnif_of_paperHyps hX h0 hM hA))
  have hrate : LkRate M.E M.R := (lkRate_lkD2_of_paperHyps_tailHS hX h0 hM hA (lkTailHS_of_paperHyps hX h0 hM hA)).1
  obtain ⟨-, -, -, -, hHc, -, -, -, hH₁H, hH₁c, -⟩ := hAll.1
  have hDA : DAdm (fun (_ : ℕ) (_ : Fin q → ℝ) (_ : N) => (0 : ℝ)) U H :=
    ⟨⟨0, fun _ _ _ _ _ => by simp⟩, fun T ε hε => Eventually.of_forall fun n u v _ _ η _ => by
      simp only [sub_self, abs_zero]; positivity⟩
  have hS0 : MaxSel (fun n u η ω => M.E.L n u η ω + (fun (_ : ℕ) (_ : Fin q → ℝ) (_ : N) => (0 : ℝ)) n u η)
      (Pb M.E M.E.η₀) U H₁ S := by simpa only [add_zero] using hS
  have htight := hrate U 𝒰 H H₁ hAll _ hDA S hS0
  have hd3' := hd3 U 𝒰 H H₁ hAll
  have hlip' := hlip U 𝒰 H H₁ hAll
  -- (i) on the path space
  have hpt : ∀ η ∈ H, AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n x => M.E.L n 0 η (fieldData t n x) - Lc η x) := by
    intro η hη
    have := hL.Qf_prob η
    refine convP_congr_ae (fun n => ?_) (AsymptoticStats.field_lk_i_convP μ D (fun n => fieldDesign (t n)) hD.subset
      hD.2 (Qf η) (hL.equiv H he η hη))
    filter_upwards [hL.L_eq n η, hL.version η] with x h1 h2
    rw [h1, h2]
  -- transports
  have htight' : AsymptoticStats.BddP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n x => ‖(S n (fieldData t n x)).1‖) := by
    intro γ hγ
    obtain ⟨K, hK⟩ := htight γ hγ
    exact ⟨K, hK.mono fun n hn =>
      (measure_preimage_le_of_map hy hlaw n {ω | K < |‖(S n ω).1‖|}).trans hn⟩
  have hlip'' : AsymptoticStats.LipInProb (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n η x => M.E.L n 0 η (fieldData t n x)) H := by
    intro γ hγ
    obtain ⟨K, hK⟩ := hlip' γ hγ
    exact ⟨K, hK.mono fun n hn => (measure_preimage_le_of_map hy hlaw n
      {ω | ∃ η ∈ H, ∃ η' ∈ H, K * dist η η' < |M.E.L n 0 η ω - M.E.L n 0 η' ω|}).trans hn⟩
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
  obtain ⟨-, h2⟩ := AsymptoticStats.unifConv_and_argmax_of_expansion (μ := gaussianField μ) (V := Fin q → ℝ)
    (Ln := fun n u η x => M.E.L n u η (fieldData t n x))
    (Q := fun n u x => AsymptoticStats.quadCrit (M.E.Γ n M.E.η₀) (M.E.Z n M.E.η₀ (fieldData t n x)) u)
    (uh := fun n x => (S n (fieldData t n x)).1) (eh := fun n x => (S n (fieldData t n x)).2) (U := U)
    hHc hH₁c hH₁H hpt hlip'' (hreg U 𝒰 H H₁ hAll).1 (hreg U 𝒰 H H₁ hAll).2 hd3'' htight' hmax'
  intro ε hε
  simpa only [abs_of_nonneg Metric.infDist_nonneg] using h2 ε hε

/-- **`FieldThm` (`thm:lk-field`) derived for the Part 1 Gaussian experiment** from the structural links
(`IsCovExper`, `PaperHyp0`, `RepMatches`, `AllMatches`, `P1FieldLink`) and the named hypotheses `LkNuisLip`,
`FieldRegular` of (iv). -/
theorem fieldThm_of_paperHyps [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V) (hM : RepMatches M.E M.R C F) (hA : AllMatches M.E M.R C F)
    (hL : P1FieldLink μ M D t Qf Lc) (hlip : MLEJets.LkNuisLip M.E M.R)
    (hreg : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp M.E M.R U 𝒰 H H₁ → MLEJets.FieldRegular Lc H) :
    FieldThm M.E M.R M.O M.Dense M.Equiv :=
  ⟨fun hd _ => hL.indep (p1FieldIndep_of_paperHyps hX h0 hL.law0 (hL.dense hd).subset),
    fun H hd he _ => hL.expConv H (p1FieldExpConv_of_paperHyps hX h0 hL.law0 (hL.dense hd) hL.Qf_prob
      (hL.equiv H he)),
    fun U 𝒰 H H₁ hd he hAll S hS => hL.etaConv H₁ S
      (p1FieldEtaConv_of_paperHyps hX h0 hM hA hL hlip hreg U 𝒰 H H₁ hd he hAll S hS)⟩

variable (M)

/-- **`thm:genlan` chain with `Norming` supplied**, with `FieldThm` replaced by the link `P1FieldLink`: as
`genlan_of_norming_paper`; (ii), (iii) of `thm:lk-field` derived (`p1FieldIndep_of_paperHyps`,
`p1FieldExpConv_of_paperHyps`); no further named hypothesis. -/
theorem genlan_of_norming_field_paper (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V)
    (hM : RepMatches M.E M.R C F) (hL : P1FieldLink μ M D t Qf Lc)
    (hV : VerifyLemma M) (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    {H Hc : Set N} (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H) := by
  have hcond := hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm)
  have hc := hypC_of_verify M hV hel hsc hnorm hHc hη₀
  have hA := partA_of_cov hX (gaussCond0_of_paperHyps h0)
  refine ⟨⟨hA.1, hA.2.1, hA.2.2, lamAt_η₀_of_cov hX (gaussCond0_of_paperHyps h0)⟩,
    fun η hη => ⟨c1_of_cov_eigen hX (gaussCond0_of_paperHyps h0)
      (nuisCondEigen_of_paperHyps h0 (hcond η (hc η hη))) M.R (hc η hη),
      c2_of_cov_eigen hX (nuisCondEigen_of_paperHyps h0 (hcond η (hc η hη))) M.R (hc η hη),
      c3_of_cov_eigen hX (nuisCondEigen_of_paperHyps h0 (hcond η (hc η hη)))⟩,
    fun hd => ⟨hL.indep (p1FieldIndep_of_paperHyps hX h0 hL.law0 (hL.dense hd).subset),
      hL.expConv H (p1FieldExpConv_of_paperHyps hX h0 hL.law0 (hL.dense hd) hL.Qf_prob
        (hL.equiv H (hFH hel hsc)))⟩⟩

/-- **`thm:genlan`** with `FieldThm` replaced by the link `P1FieldLink` (as `genlan_paper`). -/
theorem genlan_field_paper (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V)
    (hM : RepMatches M.E M.R C F) (hL : P1FieldLink μ M D t Qf Lc)
    (hV : VerifyLemma M)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H Hc : Set N} (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H) :=
  genlan_of_norming_field_paper M hX h0 hM hL hV hel hsc (info_norming M hΓ hΔ hpsd hJ hinfo) hHc hη₀ hFH

/-- **`thm:genmle`(b) chain with `Norming` supplied**, with `FieldThm` derived (`fieldThm_of_paperHyps`): as
`genmle_b_of_norming_paper`; remaining named hypotheses of the field part: `LkNuisLip`, `FieldRegular`. -/
theorem genmle_b_of_norming_field_paper [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V)
    (hM : RepMatches M.E M.R C F) (hA : AllMatches M.E M.R C F) (hL : P1FieldLink μ M D t Qf Lc)
    (hlip : MLEJets.LkNuisLip M.E M.R)
    (hreg : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp M.E M.R U 𝒰 H H₁ → MLEJets.FieldRegular Lc H)
    (hV : VerifyLemma M) (hKL : KLComparable M)
    (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) :=
  genmle_b_of_norming_paper M hX h0 hM hA hV hKL (fieldThm_of_paperHyps hX h0 hM hA hL hlip hreg) hel hsc hnorm
    hid hH' hFH hηs

/-- **`thm:genmle`(b)** with `FieldThm` derived (as `genmle_b_paper`). -/
theorem genmle_b_field_paper [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V)
    (hM : RepMatches M.E M.R C F) (hA : AllMatches M.E M.R C F) (hL : P1FieldLink μ M D t Qf Lc)
    (hlip : MLEJets.LkNuisLip M.E M.R)
    (hreg : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp M.E M.R U 𝒰 H H₁ → MLEJets.FieldRegular Lc H)
    (hV : VerifyLemma M) (hKL : KLComparable M)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) :=
  genmle_b_paper M hX h0 hM hA hV hKL (fieldThm_of_paperHyps hX h0 hM hA hL hlip hreg) hΓ hΔ hpsd hJ hel hsc
    hinfo hid hH' hFH hηs

end Part1

end MLEJets.Bridge
