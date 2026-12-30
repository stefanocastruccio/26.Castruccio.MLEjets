import MLEJets.GaussianD1Rate
import MLEJets.Bridge.ConditionsInputs
import MLEJets.GaussianMorrey
import MLEJets.GaussianMorreyWithin
import MLEJets.DeriveSupInfo
import MLEJets.DeriveSupReg
import MLEJets.DeriveResUnif
import MLEJets.DeriveScoreRem
import MLEJets.DeriveScoreTail
import MLEJets.DeriveTailHS
import MLEJets.DeriveScoreHS
import MLEJets.DeriveNuisBdd

/-!
# Downstream theorems of Part 1 from the paper's hypotheses (finite form)

The `_gauss` theorems of `IdentifyLikThm` (`mle_near_far_gauss`, `genlan_of_norming_gauss`, `genlan_gauss`,
`genmle_b_of_norming_gauss`, `genmle_b_gauss`, `semipar_gauss`) assume the bridge-2 matrix conditions `GaussCond0`,
`NuisCond`. Here they are re-derived with those conditions replaced by the paper's hypotheses in finite whitened form
(`PaperHyp0 C F V` at the truth, `PaperHypNuis C F η` at every `η` satisfying the skeleton's `HypC`, the latter
derived by `hcond_of_repMatches` from the link `RepMatches` between the skeleton's representation `R` and `F`), through
`gaussCond0_of_paperHyps`, `nuisCondEigen_of_paperHyps` and the spectral/`W`-invariant field lemmas
`c1_of_cov_eigen`–`c5_of_cov_eigen` (`ComposeLikThm`). The field `d1` is no longer assumed: it is derived
(`lkD1_of_cov`, through `MLEJets.GaussianD1`) from `LkD3` ((d3)) and `LkRate` (`ûₙ = O_P(1)`), which are themselves
derived, from the paper's first-derivative (Morrey, `lem:lk-sup`) matrix conditions in local (within) form:
`LkD3` from `LkSupMatWithin` (`lkD3_of_lkSupMatWithin`, `MLEJets.GaussianMorreyWithin`: the residual condition with the
nuisance reparametrized by the affine hull of `H`, `ψ(p) = Lp + η₀`, `p ∈ ℝ^{r_H}` (`MLEJets.AffineParam`; `H` need
not have interior in `N`, it may be a point), derivatives within `[-T,T]^q × H'`), itself derived
(`lkSupMatWithin_of_resUnif`, `MLEJets.DeriveSupReg`: regularity from the whitening and the joint `C²` of the symbols
read by `AllMatches.reg`) from the uniform residual estimate `LkResUnif` (`tr(resMat²)`, `|resConst|` and their
first derivatives → 0 uniformly on `[-T,T]^q × H'`), which is **derived** (`lkResUnif_of_paperHyps`,
`MLEJets.DeriveResUnif`, from `PaperHyp0`, `RepMatches`, `AllMatches`: the cancellations of the proof of (d));
`LkRate` and `LkD2` ((d2), tails) from `LkKLMat` (Step 1, KL lower bound; derived from the link `AllMatches`,
`lkKLMat_of_paperHyps`) and the Hilbert–Schmidt growth form of Step 2, `LkTailHS` (in the affine hull of `H`:
`tr N² ≤ C(1+‖u‖)²`, `tr(∂N)² ≤ C` on the cylinders `(cⱼ + [-½,½]^q) × H'`, lattice tail `∑‖cⱼ‖^{-s}` small;
`lkRate_lkD2_of_paperHyps_tailHS`, `MLEJets.DeriveScoreTail`; (c3) derived), which is **derived**
(`lkTailHS_of_paperHyps`, `MLEJets.DeriveTailHS`, from `PaperHyp0`, `RepMatches`, `AllMatches`; no interior condition
on `H`). The field `f` (concrete Bernstein–von Mises `BvMAt`) is derived
(`bvmAt_of_cov`, `MLEJets.GaussianF`) from `LkD3`, `LkD2` and `LkNuisBdd` (`sup_H|Lₙ(0,·)| = O_P(1)`), which is
**derived** (`lkNuisBdd_of_paperHyps`, `MLEJets.DeriveNuisBdd`: the KL part bounded by (F1), (F3), (F5), (N), the
chaos part by the within-`K` Morrey bound on the cylinder `{0} × H'` of Step 2). The field `b`: the uniform information approximation `InfoUnif` is derived
(`infoUnif_of_paperHyps`, `MLEJets.DeriveSupInfo`), and the score remainder is reduced to the uniform Hilbert–Schmidt
form `ScoreUnifHS` (`lkB_of_paperHyps_unifHS`, `MLEJets.DeriveScoreWithin`), itself derived
(`scoreUnifHS_of_repC2`, `MLEJets.DeriveScoreHSC1`) from `BptC2` ((B) at every `η*` with `HypC`: a
representation `F'` whitened at `η*` with `F'.LocalM` and continuous second derivatives `D2r`, which gives the `C¹`
fields `ScoreFieldsC1`; **derived** from `RepMatches.bpt`, `bptC2_of_repMatches`) and the uniform bounds `ScoreHSBounds` on the closed-form remainder fields, which are
**derived** (`scoreHSBounds_of_paperHyps`, `MLEJets.DeriveScoreHS`: the estimates (1)–(3) of the proof of (b) in
the coordinates of `F'`, and the change of base to `η₀` by (c) at `η*`).
The mixed-partial forms (`LkSupMat`, `LkTailMat`, `Exper.ScoreCubeGaussian`), the global first-derivative forms
(`LkSupMatD1`, `LkTailMatD1`, `Exper.ScoreCubeGaussianD1`) and the intermediate forms (`LkSupMatWithin`,
`LkTailMatWithin`, `Exper.ScoreCubeWithin`, `Exper.InfoUnif`) remain in the library but are no longer hypotheses here.
Remaining likelihood hypotheses (no `LikThm` field): none (`genlan_*`: `a_lam` derived); `AllMatches`
(`genmle_b_*`: both halves of `c5` derived; `mle_near_far_paper`, whose Markov bound is proved,
`pb_logLik_lt_le`); the same (`semipar_paper`;
the one-step part is derived through `expandsUnder_oneStepEst_of_unif`, the transfer being trivial since the
expansion is only needed under the truth); the other named hypotheses of each skeleton theorem are kept verbatim. `LikThm` itself from the paper's hypotheses:
`likThm_of_paperHyps` (below).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open scoped Matrix.Norms.L2Operator
open MLEJets.DeriveSup (LkResUnif lkSupMatWithin_of_resUnif infoUnif_of_paperHyps)
open MLEJets.DeriveRes (lkResUnif_of_paperHyps)
open MLEJets.DeriveScoreHS (scoreHSBounds_of_paperHyps)

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

section Main

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
  {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **Maximum likelihood with a near and a far region** (`prop:qumle`) for the Gaussian experiment, from the
paper's hypotheses: as `mle_near_far_gauss`, with `c3` derived from `PaperHypNuis` at `η₁` (spectral condition) and
`d1` derived from (d3) and the rate (`lkD1_of_cov`, with `LkD3` from `LkSupMatWithin`, derived from `AllMatches` and
`LkResUnif`, derived by `lkResUnif_of_paperHyps`, and `LkRate` from `LkKLMat` (from `AllMatches`) and `LkTailHS`, derived by `lkTailHS_of_paperHyps`); the Markov bound at `η₁` is proved (`pb_logLik_lt_le`). -/
theorem mle_near_far_paper [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {R : Rep q N d} (hX : IsCovExper X C) (h0 : PaperHyp0 C F V)
    (hM : RepMatches X R C F)
    (hA : AllMatches X R C F)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp X R Unear 𝒰 H H₁) (hsub : ∀ n, Unear n ⊆ U n)
    (hfar : ∀ M : ℝ, Tendsto (fun n => Pb X X.η₀ n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ X.L n u η ω})
      atTop (𝓝 0))
    {η₁ : N} (hη₁ : η₁ ∈ H₁)
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N} (hS : MaxSel X.L (Pb X X.η₀) U H₁ S) :
    ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) := by
  have hcond := hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm)
  have hP := hAll.1
  have hcη₁ : HypC X R η₁ := hAll.hypC (hP.2.2.2.2.2.2.2.2.1 hη₁)
  have hcontig := (c3_of_cov_eigen hX (nuisCondEigen_of_paperHyps h0 (hcond η₁ hcη₁))).2
  have hfeas : BddBelowP (Pb X X.η₀) (fun n ω => X.L n (0, η₁).1 (0, η₁).2 ω) :=
    bddBelowP_of_contig hcontig (pb_logLik_lt_le hX η₁)
  have hx₀ : ∀ᶠ n in atTop, ((0 : Fin q → ℝ), η₁).1 ∈ Unear n := by
    filter_upwards [hP.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  have hin := localize (0, η₁) hx₀ hη₁ hsub hfar hfeas hS
  exact cor_lk_near_of_d1 (lkD1_of_cov hX (lkD3_of_lkSupMatWithin hX (lkSupMatWithin_of_resUnif hX h0 hA (lkResUnif_of_paperHyps hX h0 hM hA)))
    (lkRate_lkD2_of_paperHyps_tailHS hX h0 hM hA (lkTailHS_of_paperHyps hX h0 hM hA)).1) hAll hsub hS hin


end Main

/-! ### `BptC2` from the link -/

section Bpt

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`BptC2` is derived**: (B) at every `η*` with `HypC` (`HypC` contains `R.Bpt η*`), read through
`RepMatches.bpt`, gives a representation `F'` whitened at `η*` with `F'.LocalM` and continuous `D2r` on balls,
i.e. `RepC2At` (`repC2At_of_rep`). -/
theorem bptC2_of_repMatches {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {R : Rep q N d}
    {C : CovData m q N} {F : FinRep q N m} (hM : RepMatches X R C F) : BptC2 X R C := by
  rintro ηs ⟨-, -, -, -, hB⟩
  obtain ⟨-, F', V', h1, h2, h3, h4⟩ := hM.bpt ηs hB
  exact ⟨F', V', repC2At_of_rep h1 h2 h3 h4⟩

end Bpt

/-! ### `LikThm` from the paper's hypotheses -/

section Paper

variable [NormedAddCommGroup N] [NormedSpace ℝ N] [MeasurableSpace N]
  {C : CovData m q N} {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **`LikThm` from the paper's hypotheses** (finite form), every field derived: if `X` is the Gaussian experiment of
`C`, the paper's hypotheses at the truth hold (`PaperHyp0 C F V`) and the skeleton's representation `R` matches `F`
(`RepMatches X R C F`), then `LikThm X R O` follows from the matrix-level / paper-analysis named hypotheses
the link `AllMatches` (giving `LkResUnif`, `lkResUnif_of_paperHyps`, then `LkSupMatWithin`,
`lkSupMatWithin_of_resUnif`, hence (d3),
`lkD3_of_lkSupMatWithin`), `AllMatches` (giving `LkKLMat` and `LkTailHS`, `lkTailHS_of_paperHyps`, hence the rate
and `LkD2`, `lkRate_lkD2_of_paperHyps_tailHS`) and `LkNuisBdd` (`sup_H|Lₙ(0,·)| = O_P(1)`, derived,
`lkNuisBdd_of_paperHyps`) — fields `d1` (`lkD1_of_cov`), `f` (`lkF_of_cov`), `f_far` (`lkFFar_of_cov`) — and, for `b`
(`lkB_of_paperHyps_unifHS`, with `hC0 : HypC X R X.η₀` for the transfer: a statement about the skeleton's opaque
atoms at `η₀`, which the one-way link `RepMatches` cannot produce), `BptC2` (derived, `bptC2_of_repMatches`;
giving the fields; `ScoreHSBounds` derived, `scoreHSBounds_of_paperHyps`; hence `ScoreUnifHS`,
`scoreUnifHS_of_repC2`); `InfoUnif` is derived (`infoUnif_of_paperHyps`). Remaining inputs: `AllMatches`, `hC0`. -/
theorem likThm_of_paperHyps [FiniteDimensional ℝ N] [BorelSpace N] {d : ℕ} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} (hX : IsCovExper X C)
    (h0 : PaperHyp0 C F V) {R : Rep q N d} {O : Opq (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    (hM : RepMatches X R C F) (hA : AllMatches X R C F)
    (hC0 : HypC X R X.η₀) : LikThm X R O :=
  have hC2 := bptC2_of_repMatches hM
  have hnuis := lkNuisBdd_of_paperHyps hX h0 hM hA
  have hd3 := lkD3_of_lkSupMatWithin hX (lkSupMatWithin_of_resUnif hX h0 hA (lkResUnif_of_paperHyps hX h0 hM hA))
  have hrd := lkRate_lkD2_of_paperHyps_tailHS hX h0 hM hA (lkTailHS_of_paperHyps hX h0 hM hA)
  likThm_of_gaussian_eigen hX (gaussCond0_of_paperHyps h0)
    (fun η hH => nuisCondEigen_of_paperHyps h0
      (hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm) η hH))
    (lkD1_of_cov hX hd3 hrd.1)
    (lkB_of_paperHyps_unifHS hX h0 hM hC0 (fun ηs h => scoreUnifHS_of_repC2 hX (hC2 ηs h) (scoreHSBounds_of_paperHyps hX h0 hM hC2 ηs h))
      (infoUnif_of_paperHyps hX h0 hM))
    (lkF_of_cov hX hd3 hrd.2 hnuis) (lkFFar_of_cov hX hd3 hrd.2 hnuis)

end Paper

/-! ### Part 1: `thm:genlan`, `thm:genmle`(b) for the Gaussian experiment -/

section Part1

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} {C : CovData m q N}
  {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (m n))) q N d)

/-- **`thm:genlan` chain with `Norming` supplied** (also `thm:gdlan`(b),(c), LAN part of `thm:gdperiodic`) for the
Gaussian experiment, from the paper's hypotheses (`PaperHyp0`, `PaperHypNuis`); no remaining likelihood field (`a_lam`
derived, `lamAt_η₀_of_cov`). -/
theorem genlan_of_norming_paper (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V)
    (hM : RepMatches M.E M.R C F)
    (hV : VerifyLemma M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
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
  have hloc : Local M.E M.R := (hc _ hη₀).1
  have hA := partA_of_cov hX (gaussCond0_of_paperHyps h0)
  refine ⟨⟨hA.1, hA.2.1, hA.2.2, lamAt_η₀_of_cov hX (gaussCond0_of_paperHyps h0)⟩,
    fun η hη => ⟨c1_of_cov_eigen hX (gaussCond0_of_paperHyps h0)
      (nuisCondEigen_of_paperHyps h0 (hcond η (hc η hη))) M.R (hc η hη),
      c2_of_cov_eigen hX (nuisCondEigen_of_paperHyps h0 (hcond η (hc η hη))) M.R (hc η hη),
      c3_of_cov_eigen hX (nuisCondEigen_of_paperHyps h0 (hcond η (hc η hη)))⟩,
    fun hd => ⟨hF.ii hd hloc, hF.iii H hd (hFH hel hsc) hc⟩⟩

/-- **`thm:genlan`** for the Gaussian experiment: as `genlan`, with `LikThm` replaced by `IsCovExper`, the paper's
hypotheses `PaperHyp0`, `PaperHypNuis`; no remaining likelihood field (`a_lam`, Hájek–Le Cam, derived). -/
theorem genlan_paper (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V)
    (hM : RepMatches M.E M.R C F)
    (hV : VerifyLemma M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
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
  genlan_of_norming_paper M hX h0 hM hV hF hel hsc (info_norming M hΓ hΔ hpsd hJ hinfo) hHc hη₀ hFH

/-- **`thm:genmle`(b) chain with `Norming` supplied** (also `thm:gdmle`, MLE part of `thm:gdperiodic`) for the
Gaussian experiment, from the paper's hypotheses: both halves of `c5` and `d1` are derived; remaining likelihood
hypothesis `AllMatches` (giving `LkResUnif`, then `LkSupMatWithin`, hence (d3), and `LkTailHS`,
`lkTailHS_of_paperHyps`, giving the rate). -/
theorem genmle_b_of_norming_paper [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V)
    (hM : RepMatches M.E M.R C F)
    (hA : AllMatches M.E M.R C F)
    (hV : VerifyLemma M) (hKL : KLComparable M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) := by
  have hcond := hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm)
  have hη₀ : M.E.η₀ ∈ H := hid.2.2.2.1
  have hAllH := allHyp_of_verify M hV hKL hid hH' subset_rfl hid.2.1.isClosed ⟨_, hη₀⟩ hel hsc hnorm
  refine ⟨fun H₁ hH₁ S hS => ?_, fun hd S hS => hF.iv _ _ H H hd (hFH hel hsc) hAllH S hS⟩
  have hsub : H₁ ⊆ H ∧ IsClosed H₁ ∧ H₁.Nonempty := by
    rcases hH₁ with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hηs, isClosed_singleton, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨subset_rfl, hid.2.1.isClosed, ⟨_, hη₀⟩⟩
  have hAll := allHyp_of_verify M hV hKL hid hH' hsub.1 hsub.2.1 hsub.2.2 hel hsc hnorm
  have hexp := lkD1_of_cov hX (lkD3_of_lkSupMatWithin hX (lkSupMatWithin_of_resUnif hX h0 hA (lkResUnif_of_paperHyps hX h0 hM hA)))
    (lkRate_lkD2_of_paperHyps_tailHS hX h0 hM hA (lkTailHS_of_paperHyps hX h0 hM hA)).1 _ _ H H₁ hAll (fun _ _ _ => 0) (dAdm_zero _ _) S (by simpa using hS)
  refine ⟨hexp, fun η hη => ?_⟩
  have hc0 := hAll.hypC hη₀
  have hcη := hAll.hypC hη
  have hη' := nuisCondEigen_of_paperHyps h0 (hcond η hcη)
  have hT := c5_of_cov_eigen hX (nuisCondEigen_of_paperHyps h0 (hcond _ hc0)) hη' M.R hc0 hcη _ hexp
  exact ⟨hT, c5_attains_of_cov_eigen hX (gaussCond0_of_paperHyps h0) hη' M.R hcη hT⟩

/-- **`thm:genmle`(b)** for the Gaussian experiment, from the paper's hypotheses (remaining likelihood hypothesis
`AllMatches`). -/
theorem genmle_b_paper [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V)
    (hM : RepMatches M.E M.R C F)
    (hA : AllMatches M.E M.R C F)
    (hV : VerifyLemma M) (hKL : KLComparable M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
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
  genmle_b_of_norming_paper M hX h0 hM hA hV hKL hF hel hsc (info_norming M hΓ hΔ hpsd hJ hinfo) hid hH'
    hFH hηs

end Part1

/-! ### `thm:semipar` for the Gaussian (augmented) experiment -/

section Semipar

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`thm:semipar`** for an augmented experiment that is Gaussian (`IsCovExper E C`, nuisance `N × ℝ`): as `semipar`,
with `c1`, `c2`, `a` derived from the paper's hypotheses (`PaperHyp0`, `PaperHypNuis` for the augmented
covariance family), `d1` derived from `AllMatches` (giving `LkResUnif`, then `LkSupMatWithin`, and `LkTailHS` by
`lkTailHS_of_paperHyps`, giving `LkKLMat`, the rate and `LkD2`) (`lkD1_of_cov`), `f` (concrete Bernstein–von Mises `BvMAt`, `bvmAt_of_cov`) from these
and `LkNuisBdd` (derived, `lkNuisBdd_of_paperHyps`), and `b` (the one-step estimator `oneStepEst` with nuisance at `(η*,0)`, under the truth) derived
through `expandsUnder_oneStepEst_of_unif` from the score remainder at `(η*,0)` in the whitened coordinates of the truth
(`ScoreUnifHS`, from `BptC2` at `(η*,0)` (derived, `bptC2_of_repMatches`) and `ScoreHSBounds` at `(η*,0)`, derived by
`scoreHSBounds_of_paperHyps`; `scoreUnifHS_of_repC2`) and the uniform
information approximation at `(η*,0)` (derived, `infoUnif_of_paperHyps` at `HypC E R (η*,0)`); no remaining field of
`LikThm`. -/
theorem semipar_paper [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {E : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q (N × ℝ)} {C : CovData m q (N × ℝ)}
    {F : FinRep q (N × ℝ) m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {R : Rep q (N × ℝ) d}
    (hX : IsCovExper E C) (h0 : PaperHyp0 C F V) (hM : RepMatches E R C F)
    (hA : AllMatches E R C F)
    {H : Set N} {η₀ ηs : N}
    (hE₀ : E.η₀ = (η₀, 1)) (hH : IsCompact H) (hHc : Convex ℝ H) (hη₀ : η₀ ∈ H)
    (hηs : ηs ∈ H) (hint : (intrinsicInterior ℝ (H ×ˢ Icc (0 : ℝ) 1)).Nonempty)
    {U 𝒰 : ℕ → Set (Fin q → ℝ)}
    (hUsets : (∀ n, Convex ℝ (𝒰 n)) ∧ (∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ 𝒰 n) ∧
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n) ∧ (∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n))
    (hrest : HF1 R 𝒰 (H ×ˢ Icc 0 1) ∧ HF2 R (H ×ˢ Icc 0 1) ∧ HF3 R ∧ HF4 R (fun n => E.Γ n E.η₀) ∧ HF5 R ∧
      HE R 𝒰 (H ×ˢ Icc 0 1) ∧ HN1 R 𝒰 (H ×ˢ Icc 0 1) ∧ HN2 R 𝒰 (H ×ˢ Icc 0 1) ∧ HK R U ∧ HB R (H ×ˢ Icc 0 1)) :
    ((∀ i j, Tendsto (fun n => E.Γ n (ηs, 0) i j - E.Γ n E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb E E.η₀) (fun n ω => ‖E.Z n (ηs, 0) ω - E.Z n E.η₀ ω‖) ∧ LANAt E E.η₀) ∧
    (∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × (N × ℝ),
      MaxSel E.L (Pb E E.η₀) U H₁ S →
      ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)) ∧
    (∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, BddP (Pb E E.η₀) (fun n ω => ‖T n ω‖) →
      ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ,
      (∀ i j, ConvP (Pb E E.η₀) (fun n ω => Ihat n ω i j - E.I n (T n ω) (ηs, 0) i j)) →
      ExpandsUnder E (oneStepEst E.sc Ihat T (ηs, 0)) E.η₀ E.η₀) ∧
    (∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))), BvMAt E U H₁) := by
  have hcond := hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm)
  have hC2 := bptC2_of_repMatches hM
  have hnuis := lkNuisBdd_of_paperHyps hX h0 hM hA
  obtain ⟨hcpt, hcvx, htruth, hslice, hsub0, hcl0, hne0⟩ := semipar_sets hH hHc hη₀ hηs
  obtain ⟨h1, h2, h3, h4, h5, hE, hN1, hN2, hK, hB⟩ := hrest
  have hAll : ∀ H₁ : Set (N × ℝ), H₁ ⊆ H ×ˢ Icc 0 1 → IsClosed H₁ → H₁.Nonempty →
      AllHyp E R U 𝒰 (H ×ˢ Icc 0 1) H₁ := by
    intro H₁ hs hc hn
    refine ⟨⟨hUsets.1, hUsets.2.1, hUsets.2.2.1, hUsets.2.2.2, hcpt, hcvx, ?_, hint, hs, hc, hn⟩,
      h1, h2, h3, h4, h5, hE, hN1, hN2, hK, hB⟩
    rw [hE₀]; exact htruth
  have hH₁ : ∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))),
      H₁ ⊆ H ×ˢ Icc 0 1 ∧ IsClosed H₁ ∧ H₁.Nonempty := by
    intro H₁ h
    rcases h with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hslice, isClosed_singleton, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨hsub0, hcl0, hne0⟩
  have hAll0 := hAll _ (singleton_subset_iff.2 hslice) isClosed_singleton (singleton_nonempty _)
  have hcs : HypC E R (ηs, 0) := hAll0.hypC hslice
  have hct : HypC E R E.η₀ := hAll0.hypC (by rw [hE₀]; exact htruth)
  refine ⟨⟨c1_of_cov_eigen hX (gaussCond0_of_paperHyps h0) (nuisCondEigen_of_paperHyps h0 (hcond _ hcs)) R hcs,
    c2_of_cov_eigen hX (nuisCondEigen_of_paperHyps h0 (hcond _ hcs)) R hcs,
    (partA_of_cov hX (gaussCond0_of_paperHyps h0)).1⟩,
    fun H₁ h S hS => ?_, fun T hT Ihat hI => ?_, fun H₁ h => ?_⟩
  · obtain ⟨hs, hc, hn⟩ := hH₁ H₁ h
    exact lkD1_of_cov hX (lkD3_of_lkSupMatWithin hX (lkSupMatWithin_of_resUnif hX h0 hA (lkResUnif_of_paperHyps hX h0 hM hA)))
      (lkRate_lkD2_of_paperHyps_tailHS hX h0 hM hA (lkTailHS_of_paperHyps hX h0 hM hA)).1 _ _ _ H₁ (hAll H₁ hs hc hn) (fun _ _ _ => 0) (dAdm_zero _ _) S (by simpa using hS)
  · have hZ : AsymptoticStats.BddP (Pb E E.η₀) (fun n ω => ‖E.Z n E.η₀ ω‖) := by
      obtain ⟨c, K, _, hev⟩ := h4.1
      exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
    exact expandsUnder_oneStepEst_of_unif h4.1 hZ
      (unifScoreApprox_whitened_iff.1
        ((scoreUnifHS_of_repC2 hX (hC2 _ hcs) (scoreHSBounds_of_paperHyps hX h0 hM hC2 _ hcs)).toWithin.unifScoreApprox hX.isGaussianExper))
      (infoUnif_of_paperHyps hX h0 hM _ hcs) hT hI
  · obtain ⟨hs, hc, hn⟩ := hH₁ H₁ h
    exact bvmAt_of_cov hX (hAll H₁ hs hc hn) (lkD3_of_lkSupMatWithin hX (lkSupMatWithin_of_resUnif hX h0 hA (lkResUnif_of_paperHyps hX h0 hM hA)))
      (lkRate_lkD2_of_paperHyps_tailHS hX h0 hM hA (lkTailHS_of_paperHyps hX h0 hM hA)).2 hnuis

end Semipar

end MLEJets.Bridge
