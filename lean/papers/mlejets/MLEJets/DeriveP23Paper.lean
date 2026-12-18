import MLEJets.GaussianD1P23
import MLEJets.DeriveP23Sup
import MLEJets.DeriveP23Tail
import MLEJets.DeriveP23Info
import MLEJets.DeriveP23Score
import MLEJets.DeriveP3RemlKL

/-!
# The Part 2 / Part 3 `_paper` theorems with the analysis inputs derived

The downstream theorems of Parts 2 and 3 using the fields `b` or `d1` of the likelihood theorem (moved here from
`MLEJets.GaussianD1P23`, `MLEJets.Bridge.ComposeP2`, `MLEJets.Bridge.ComposeP3`), with the matrix-level analysis
inputs **derived** from the paper's hypotheses through the Part 2/3 ports of the Part 1 derivations:

* (d3), `P*LkSupMatWithin`: `p2LkSupMatWithin_of_paperHyps`, `p3LkSupMatWithin_of_paperHyps`
  (`MLEJets.DeriveP23Sup`, the analysis of `lkResUnif_of_paperHyps`, `lkSupMatWithin_of_resUnif`);
* Step 2 of (d), in Hilbert–Schmidt growth form `P*LkTailHS` (replacing `P*LkTailMatD1`):
  `p2LkTailHS_of_paperHyps`, `p3LkTailHS_of_paperHyps` (`MLEJets.DeriveP23Tail`, the analysis of
  `lkTailHS_of_paperHyps`), consumed through the far-region chaos bound `farChaos_of_tailHSBody`
  (`P2_expand_of_cov_HS`, `P3_expand_of_cov_HS`, the (d1) assembly `expand_of_covPath_of_far`);
* Step 1, `P*LkKLMat`: `p*LkKLMat_of_paperHyps` (as before);
* the information approximation `P*Model.InfoUnif` at every `η*` with `HypC`: `p2InfoUnif_of_paperHyps`,
  `p3InfoUnif_of_paperHyps` (`MLEJets.DeriveP23Info`, the analysis of `infoUnif_of_paperHyps`), with `P*InfoMatches`
  proved from the information link field `P*IsCovModel.Info_eqN` (the analogue of `IsCovExper.I_eq`) and (c1) (from
  the derived field `c`);
* the local score hypothesis `P*Model.ScoreCubeWithin` at every `η*` with `HypC`: `p2ScoreCubeWithin_of_paperHyps`,
  `p3ScoreCubeWithin_of_paperHyps` (`MLEJets.DeriveP23Score`, the port of `scoreHSBounds_of_paperHyps` /
  `scoreUnifHS_of_repC2`), from the score link field `P*IsCovModel.score_eqN` (the analogue of `IsCovExper.sc_eq`), the
  `C²` of (E) at `η*` read by `P*RepMatches.bpt`, and (c), (c1) (from the derived field `c`);
* the REML inputs of `thm:mle`(e) ((d3) for `M.Lreml`, `Zᴬ = O_P(1)`, rate of REML maximizers): `p3Reml_inputs`
  (`MLEJets.DeriveP3Reml`, the contrast data as a Gaussian covariance model with the compressed representation), with
  (K) for the contrast data `p3RemlKL_of_paperHyps` (`MLEJets.DeriveP3RemlKL`, interlacing with shift `r₀`);
* the pathwise likelihood `P*LikPath M hc.cov`: proved (`P*IsCovModel.likPath`), the skeleton's `Lₙ(u,η)` being
  defined pathwise as the Gaussian log-likelihood ratio of the data.

This module is a **leaf** (nothing imports it): it imports `MLEJets.GaussianD1P23` and the heavy Part 1 analysis
(through `MLEJets.DeriveP23Sup`, `MLEJets.DeriveP23Tail`, `MLEJets.DeriveP23Info`, `MLEJets.DeriveP23Score`,
`MLEJets.DeriveP3RemlKL`).

## Main results

* `P2_expand_of_cov_HS`, `P2_lkMain_d1_of_cov_HS`, `P3_expand_of_cov_HS`, `P3_lkMain_d1_of_cov_HS`: (d1) from
  `P*LkSupMatWithin`, `P*LkKLMat`, `P*LkTailHS`.
* `P2_thm_part2_b_paper`, `P2_prop_nlbeta_ab_paper`, `P3_thm_mle_paper`, `P3_thm_grid_b_paper`,
  `P3_thm_grid_d_paper`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open AsymptoticStats (UnifQuadApproxOn)
open scoped ENNReal

set_option linter.unusedSectionVars false

/-! ### (d1) with the Hilbert–Schmidt form of Step 2 -/

section D1HS

open GaussianLean.Skeleton

variable {q r : ℕ}

section P2

variable {M : P2Model q r} {C : CovData M.N q (P2Vec r)}

/-- **(d1) for the Part P2 Gaussian model under a given `AllHyp`, Hilbert–Schmidt form of Step 2**: as
`P2_expand_of_cov_W`, with `P2LkTailMatD1` replaced by `P2LkTailHS` (far-region bound `farChaos_of_tailHSBody`). -/
theorem P2_expand_of_cov_HS (nobs : ℕ → ℝ) (hC : P2CovLik M C) (hpath : P2LikPath M C)
    {calU U : ℕ → Set (P2Vec q)} {H H1 : Set (P2Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hcontig : ∀ η ∈ H1, P2Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P2LkSupMatWithin M nobs C) (hkl : P2LkKLMat M nobs C) (htail : P2LkTailHS M nobs C) :
    ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  obtain ⟨c, K, hc, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc hev
  obtain ⟨η₁, hη₁⟩ := hAll.1.H1_ne
  obtain ⟨r', L, H₁', Hc, s, M', c', hH₁, hs⟩ := hsup calU U H H1 hAll
  obtain ⟨c', C₀, hc', hk⟩ := hkl calU U H H1 hAll
  have ht := htail calU U H H1 hAll
  exact expand_of_covPath_of_far C (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hAll.1.U_ball (Lik := M.L) (fun n => (hpath n).mono fun ω h u η _ => h u η) (Z := fun n => M.Z n M.η0)
    hC.Z_eq hC.Γ_eq hEig hmax
    (unifQuadApproxOn_of_lkSupMatCondWithin_comp C.isCovExper_toExper _ (by simp) hH₁ hs) hc'
    (hk.mono fun n hn u hu η hη => hn u hu η (hAll.1.H1_sub hη))
    (fun hc' _ hε => farChaos_of_tailHSBody ht hc' hε) hη₁ (contig_of_mapContig (hcontig η₁ hη₁))

/-- **The field `P2LkMain.d1`**, Hilbert–Schmidt form of Step 2 (`P2_expand_of_cov_HS` under every `AllHyp`). -/
theorem P2_lkMain_d1_of_cov_HS (nobs : ℕ → ℝ) (hC : P2CovLik M C) (hpath : P2LikPath M C)
    (hcontig : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ η ∈ H1, P2Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
        (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P2LkSupMatWithin M nobs C) (hkl : P2LkKLMat M nobs C) (htail : P2LkTailHS M nobs C) :
    ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.L U H1 uh eh →
        M.Expand uh M.η0 :=
  fun _ _ _ _ hAll => P2_expand_of_cov_HS nobs hC hpath hAll (hcontig _ _ _ _ hAll) hsup hkl htail

end P2

section P3

variable {M : P3Model q r} {C : CovData M.N q (P3Vec r)}

/-- **(d1) for the Part P3 Gaussian model under a given `AllHyp`, Hilbert–Schmidt form of Step 2** (as
`P2_expand_of_cov_HS`). -/
theorem P3_expand_of_cov_HS (nobs : ℕ → ℝ) (hC : P3CovLik M C) (hpath : P3LikPath M C)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hcontig : ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P3LkSupMatWithin M nobs C) (hkl : P3LkKLMat M nobs C) (htail : P3LkTailHS M nobs C) :
    ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  obtain ⟨c, K, hc, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc hev
  obtain ⟨η₁, hη₁⟩ := hAll.1.H1_ne
  obtain ⟨r', L, H₁', Hc, s, M', c', hH₁, hs⟩ := hsup calU U H H1 hAll
  obtain ⟨c', C₀, hc', hk⟩ := hkl calU U H H1 hAll
  have ht := htail calU U H H1 hAll
  exact expand_of_covPath_of_far C (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hAll.1.U_ball (Lik := M.L) (fun n => (hpath n).mono fun ω h u η _ => h u η) (Z := fun n => M.Z n M.η0)
    hC.Z_eq hC.Γ_eq hEig hmax
    (unifQuadApproxOn_of_lkSupMatCondWithin_comp C.isCovExper_toExper _ (by simp) hH₁ hs) hc'
    (hk.mono fun n hn u hu η hη => hn u hu η (hAll.1.H1_sub hη))
    (fun hc' _ hε => farChaos_of_tailHSBody ht hc' hε) hη₁ (contig_of_mapContig (hcontig η₁ hη₁))

/-- **The field `P3LkMain.d1`**, Hilbert–Schmidt form of Step 2 (`P3_expand_of_cov_HS` under every `AllHyp`). -/
theorem P3_lkMain_d1_of_cov_HS (nobs : ℕ → ℝ) (hC : P3CovLik M C) (hpath : P3LikPath M C)
    (hcontig : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
        (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P3LkSupMatWithin M nobs C) (hkl : P3LkKLMat M nobs C) (htail : P3LkTailHS M nobs C) :
    ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.L U H1 uh eh →
        M.Expand uh M.η0 :=
  fun _ _ _ _ hAll => P3_expand_of_cov_HS nobs hC hpath hAll (hcontig _ _ _ _ hAll) hsup hkl htail

end P3

end D1HS

/-! ### Part 2 -/

section P2Thms

open GaussianLean.Skeleton

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P2Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

open P2Model P2Design in
/-- **`thm:part2`(b)** from the paper's hypotheses: as `P2_thm_part2_b`, with the fields `a`, `c` of `P2LkMain`
derived (`P2IsCovModel`, `P2PaperHyp0`, `P2RepMatches`, `hcont`); `b_onestep` derived
(`p2LkMain_b_onestep_of_gaussian_within`) with the local score hypothesis `P2Model.ScoreCubeWithin` **derived**
(`p2ScoreCubeWithin_of_paperHyps`) and the information approximation **derived** (`p2InfoUnif_of_paperHyps`, through
the link fields of `P2IsCovModel` and (c1) of the derived field `c`), the transfer (c5) from `η₀` being the last
conjunct of the derived field `c` (`η₀ ∈ H`); field `d1` derived (`P2_lkMain_d1_of_cov_HS`) from the pathwise
likelihood (`P2IsCovModel.likPath`, proved), with (d3) (`P2LkSupMatWithin`,
`p2LkSupMatWithin_of_paperHyps`), Step 1 (`P2LkKLMat`, `p2LkKLMat_of_paperHyps`) and Step 2 (`P2LkTailHS`,
`p2LkTailHS_of_paperHyps`) **derived** from the paper's hypotheses through `hM` and the link `hAM : P2AllMatches`;
the contiguity `P₀ ◁ P_{ϑ₀,η}` from the derived field `c`; no remaining field; other named hypotheses
`HypNuggetVerif`, `HypNuggetGlobal` unchanged. -/
theorem P2_thm_part2_b_paper (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V)
    (D : P2Design M) (nobs : ℕ → ℝ) (e : Fin q)
    (hM : P2RepMatches M nobs SigN dSigN F V)
    (hcont : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs →
      AsymptoticStats.Contig (Ω := fun _ => M.Ω) (fun _ => M.QM ηs) (fun _ => M.QM η))
    (hAM : P2AllMatches M hc.cov F)
    (H : Set (P2Vec r)) (hη₀H : M.η0 ∈ H) (hver : D.HypNuggetVerif nobs e H) (hS : D.AssStd) (hIe : D.InfoEps e) :
    M.LAN M.η0 ∧
    (∀ η ∈ H, Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0)) ∧
    (∀ (ηs : P2Vec r), ηs ∈ H → ∀ (calU : ℕ → Set (P2Vec q)), (∀ n, Convex ℝ (calU n)) →
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        ∀ η ∈ H, M.Expand T η) ∧
    (∀ (calU U : ℕ → Set (P2Vec q)), M.HypP calU U H H → D.HypNuggetGlobal nobs e calU H →
      P2IdentEps M U →
      (∀ ηs ∈ H, ∀ uh eh, M.IsMax M.L U {ηs} uh eh → M.Expand uh M.η0) ∧
      (∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0)) := by
  have hcfield := p2LkMain_c_of_paperHyps hc h0
      (hcond_of_p2RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η) hcont
  have d1 := P2_lkMain_d1_of_cov_HS nobs hc.covLik hc.likPath (fun _ _ _ _ hAll η hη => hc.contig_cov
    (hcfield η (M.hypC_of_allHyp hAll (hAll.1.H1_sub hη))).2.2.1.1)
    (p2LkSupMatWithin_of_paperHyps hc h0 hM hAM) (p2LkKLMat_of_paperHyps hc h0 hM hAM)
    (p2LkTailHS_of_paperHyps hc h0 hM hAM)
  have hinfo := p2InfoUnif_of_paperHyps hc h0 hM fun ηs hs => (hcfield ηs hs).1
  obtain ⟨hL, hF5, hC⟩ := hver hS hIe
  have b_onestep := p2LkMain_b_onestep_of_gaussian_within hc.toP2IsCovAt.isGaussian nobs
    (p2ScoreCubeWithin_of_paperHyps hc h0 hM fun ηs hs => (hcfield ηs hs).1) hinfo
    fun η hη T hT => (hcfield η hη).2.2.2.2.2 M.η0 (hC M.η0 hη₀H) T hT
  refine ⟨hc.toP2IsCovAt.lan (p2GaussCond0_of_paperHyps hc.toP2IsCovAt h0), fun η hη => ?_,
    fun ηs hηs calU hconv hballs ut Ihat T hut hadm hT η hη => ?_, fun calU U hP hglob hK => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hcfield η (hC η hη)
    exact ⟨h1, h2, h3⟩
  · exact b_onestep hL ηs calU hconv hballs (hC ηs hηs) ut Ihat T hut hadm hT η (hC η hη)
  · obtain ⟨hF1, hF2, hE, hN, hB⟩ := hglob hS hIe
    have hall : ∀ H1, M.HypP calU U H H1 → M.AllHyp nobs calU U H H1 := fun H1 hP1 =>
      ⟨hP1, hF1, hF2, hL.2.1, hL.2.2.1, hF5, hE, hN, hK, hB⟩
    refine ⟨fun ηs hηs uh eh hmax => ?_, fun uh eh hmax => ?_⟩
    · exact d1 _ _ _ _ (hall {ηs} (hP.with_H1 (by simpa using hηs) isClosed_singleton ⟨ηs, rfl⟩))
        uh eh (M.isAsMax_of_max hmax)
    · exact d1 _ _ _ _ (hall H hP) uh eh (M.isAsMax_of_max hmax)

open P2Model P2Design in
/-- **`prop:nlbeta`(a),(b)** from the paper's hypotheses: as `P2_prop_nlbeta_ab`, with the fields `a`, `c` derived
and `b_onestep` derived (`p2LkMain_b_onestep_of_gaussian_within`) with the local score hypothesis
`P2Model.ScoreCubeWithin` and the information approximation **derived** (`p2ScoreCubeWithin_of_paperHyps`,
`p2InfoUnif_of_paperHyps`; `η₀ ∈ H`); no remaining field; other named hypotheses `HypNlBetaInfo`, `HypNlBetaLocal`
unchanged. -/
theorem P2_prop_nlbeta_ab_paper (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V)
    (D : P2Design M) (nobs : ℕ → ℝ) (e : Fin q)
    (hM : P2RepMatches M nobs SigN dSigN F V)
    (hcont : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs →
      AsymptoticStats.Contig (Ω := fun _ => M.Ω) (fun _ => M.QM ηs) (fun _ => M.QM η))
    (H : Set (P2Vec r)) (hη₀H : M.η0 ∈ H) (hinfoe : D.HypNlBetaInfo e) (hloc : D.HypNlBetaLocal nobs H)
    (hb : D.nlbeta) (hdes : D.fill ∨ D.locregBeta) :
    D.InfoEps e ∧ M.LAN M.η0 ∧
    (∀ η ∈ H, Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) ∧
    (∀ (ηs : P2Vec r), ηs ∈ H → ∀ (calU : ℕ → Set (P2Vec q)), (∀ n, Convex ℝ (calU n)) →
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        ∀ η ∈ H, M.Expand T η) := by
  have hcfield := p2LkMain_c_of_paperHyps hc h0
      (hcond_of_p2RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η) hcont
  have hinfo := p2InfoUnif_of_paperHyps hc h0 hM fun ηs hs => (hcfield ηs hs).1
  obtain ⟨hL, -, hC⟩ := hloc hb hdes
  have b_onestep := p2LkMain_b_onestep_of_gaussian_within hc.toP2IsCovAt.isGaussian nobs
    (p2ScoreCubeWithin_of_paperHyps hc h0 hM fun ηs hs => (hcfield ηs hs).1) hinfo
    fun η hη T hT => (hcfield η hη).2.2.2.2.2 M.η0 (hC M.η0 hη₀H) T hT
  refine ⟨hinfoe hb hdes, hc.toP2IsCovAt.lan (p2GaussCond0_of_paperHyps hc.toP2IsCovAt h0),
    fun η hη => ⟨(hcfield η (hC η hη)).1, (hcfield η (hC η hη)).2.1⟩,
    fun ηs hηs calU hconv hballs ut Ihat T hut hadm hT η hη =>
      b_onestep hL ηs calU hconv hballs (hC ηs hηs) ut Ihat T hut hadm hT η (hC η hη)⟩

end P2Thms

/-! ### Part 3 -/

section P3Thms

open GaussianLean.Skeleton

open P3Model P3Grid

variable {q r : ℕ} {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`thm:mle`** from the paper's hypotheses: field `a` derived; field `e` derived (`MLEJets.MeanE.expand_euclid`,
`thm:lk-main`(e)) for the REML criterion `M.Lreml` of contrasts `Aₙ` (`mₙ × kₙ`, full column rank, `kₙ + r₀ = mₙ`),
with REML score `P3RemlScore M hc.cov A` and information `RemlFin.contrInfo hc.cov A`: `Γᴬ - Γₙ → 0`, `Zᴬ - Zₙ = o_P(1)`
and the symmetry of `Γᴬ` from `lem:remlfin` under `RemlOpCond` (derived from (F2) at `η₀`,
`remlOpCond_of_paperHyp0`); (d3) on `H₁`, `Zᴬ = O_P(1)` and the rate of REML
maximizers **derived** (`p3Reml_inputs`, `MLEJets.DeriveP3Reml`: the contrast data are the Gaussian covariance model
`contrCov hc.cov A`, whose paper hypotheses are those of `hc.cov` compressed by `Q = (AᵀΣ₀A)^{-1/2}AᵀV`), from the link
`hLreml : P3RemlPath` (REML is the contrast log-likelihood ratio of the data); (K) at `η₀` for the contrast data
(`P3RemlKL`) is **derived** (`p3RemlKL_of_paperHyps`, `MLEJets.DeriveP3RemlKL`: interlacing of the compressed pencil
with shift `r₀`). Field `d1` derived (`P3_expand_of_cov_HS`) for the covariance
data `hc.cov` of the model (`P3IsCovModel.covLik` proved) from the pathwise likelihood (`P3IsCovModel.likPath`,
proved), with (d3) (`P3LkSupMatWithin`), Step 1 (`P3LkKLMat`) and Step 2 (`P3LkTailHS`) **derived** from the paper's
hypotheses (`p3LkSupMatWithin_of_paperHyps`, `p3LkKLMat_of_paperHyps`, `p3LkTailHS_of_paperHyps`, through `hM` and the
link `hAM : P3AllMatches`); contiguity is trivial for `H₁ = {η₀}`; no remaining field; other named hypotheses of
`P3_thm_mle` unchanged. -/
theorem P3_thm_mle_paper (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V) (G : P3Grid M)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V) (hAM : P3AllMatches M hc.cov F)
    {k : ℕ → ℕ} {r₀ : ℕ} (A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hAinj : ∀ n, Function.Injective (A n).mulVec) (hk : ∀ n, k n + r₀ = M.N n)
    (hLreml : P3RemlPath M hc.cov A hAinj)
    (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hglob : ∀ calU, G.HypGlobalVerif nobs calU {M.η0})
    (hpcK : ∀ U, G.HypPcK U) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q))
    (hP : M.HypP calU U {M.η0} {M.η0}) (hD : G.AssD U) :
    (∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ uh eh, M.IsMax M.Lreml U {M.η0} uh eh → M.Expand uh M.η0) := by
  have hCv := hc.covLik
  obtain ⟨hΓn, hL, hF5, -, -, hclt⟩ :=
    P3_thm_lan_paper hc.toP3IsCovAt h0 G nobs Γ hfold henv hinfo hloc hnorm hA hC1 hC2
  have hall := P3_allHyp_grid G nobs calU U {M.η0} {M.η0} hP hL hF5 (hglob calU) (hpcK U) hAu
    (Or.inl rfl) hD
  have hop := remlOpCond_of_paperHyp0 (paperHyp0_of_p3 hc h0 hM)
  have hΓA : ∀ i j, Tendsto (fun n => MLEJets.RemlFin.contrInfo hc.cov A n hc.cov.η₀ i j - M.Γn n M.η0 i j)
      atTop (𝓝 0) := fun i j =>
    (MLEJets.RemlFin.contrInfo_sub_tendsto hc.cov hAinj hk hop i j).congr fun n => by rw [hCv.Γ_eq n]
  refine ⟨fun uh eh hmax => ?_, fun uh eh hmax => ?_⟩
  swap
  · have hm := M.isAsMax_of_max hmax
    obtain ⟨hd3A, hZA, hrateA⟩ := p3Reml_inputs hc h0 hM hAM A hAinj hk hLreml
      (p3RemlKL_of_paperHyps hc h0 hM hAM A hAinj hk) hall
      (Set.mem_singleton M.η0) (fun _ h => h) hm
    obtain ⟨c, K, hc0, hev, -⟩ := hall.2.2.2.2.1
    exact MLEJets.MeanE.expand_euclid (M.QM M.η0) M.η0 hall.1.U_ball hm hd3A hZA hrateA
      (Eventually.of_forall fun n => MLEJets.RemlFin.contrInfo_isSymm hc.cov A n hc.cov.η₀)
      (MLEJets.MeanE.eigBdd_of_euclid hc0 hev) hΓA (hCv.convP_remlScore_sub hAinj hk hop)
  have hexp := P3_expand_of_cov_HS nobs hCv hc.likPath hall (fun η hη => by
      rw [Set.mem_singleton_iff.1 hη, ← hCv.η₀_eq]; exact fun _ _ h => h)
    (p3LkSupMatWithin_of_paperHyps hc h0 hM hAM) (p3LkKLMat_of_paperHyps hc h0 hM hAM)
    (p3LkTailHS_of_paperHyps hc h0 hM hAM) uh eh (M.isAsMax_of_max hmax)
  exact ⟨hexp, fun hm => M.asN_of_expand hexp hclt hΓn hC2.2 hm⟩

/-- **`thm:grid`(b)** from the paper's hypotheses: fields `a`, `c` derived; field `d1` derived
(`P3_lkMain_d1_of_cov_HS`) from the pathwise likelihood (`P3IsCovModel.likPath`, proved), with (d3) (`P3LkSupMatWithin`), Step 1
(`P3LkKLMat`) and Step 2 (`P3LkTailHS`) **derived** from the paper's hypotheses (through `hM` and the link
`hAM : P3AllMatches`) for the covariance data `P3IsCovModel.cov` (`P3IsCovModel.covLik` proved; contiguity from the
derived field `c`); no remaining field; other named hypotheses of `P3_thm_grid_b` unchanged (plus `P3IsCovModel`,
`hac`). -/
theorem P3_thm_grid_b_paper (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (G : P3Grid M)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hAM : P3AllMatches M hc.cov F)
    (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q)) (H : Set (P3Vec r))
    (hP : M.HypP calU U H H) (hglob : G.HypGlobalVerif nobs calU H) (hpcK : G.HypPcK U)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hD : G.AssD U) :
    (∀ ηs ∈ H, ∀ uh eh, M.IsMax M.L U {ηs} uh eh → ∀ η ∈ H, M.Expand uh η) ∧
    (∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹))) := by
  have hcfield := p3LkMain_c_of_paperHyps hc h0
      (hcond_of_p3RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η) hac
  have d1 := P3_lkMain_d1_of_cov_HS nobs hc.covLik hc.likPath (fun _ _ _ _ hAll η hη => hc.contig_cov
    (hcfield η (M.hypC_of_allHyp hAll (hAll.1.H1_sub hη))).2.2.1.1)
    (p3LkSupMatWithin_of_paperHyps hc h0 hM hAM) (p3LkKLMat_of_paperHyps hc h0 hM hAM)
    (p3LkTailHS_of_paperHyps hc h0 hM hAM)
  obtain ⟨hΓn, hL, hF5, -, -, hclt⟩ :=
    P3_thm_lan_paper hc.toP3IsCovAt h0 G nobs Γ hfold henv hinfo hloc hnorm hA hC1 hC2
  refine ⟨fun ηs hηs => ?_, fun uh eh hmax => ?_⟩
  · have hall := P3_allHyp_grid G nobs calU U H {ηs} (hP.with_H1 (by simpa using hηs)
      isClosed_singleton ⟨ηs, rfl⟩) hL hF5 hglob hpcK hAu hH hD
    intro uh eh hmax η hη
    have hexp := d1 _ _ _ _ hall uh eh (M.isAsMax_of_max hmax)
    exact (hcfield η (M.hypC_of_allHyp hall hη)).2.2.2.2.2 M.η0
      (M.hypC_of_allHyp hall hall.1.η0_mem) uh hexp
  · have hall := P3_allHyp_grid G nobs calU U H H hP hL hF5 hglob hpcK hAu hH hD
    have hexp := d1 _ _ _ _ hall uh eh (M.isAsMax_of_max hmax)
    exact ⟨hexp, fun hm => M.asN_of_expand hexp hclt hΓn hC2.2 hm⟩

/-- **`thm:grid`(d)** from the paper's hypotheses: fields `a`, `c` derived; `b_onestep` derived
(`p3LkMain_b_onestep_of_gaussian_within`, `MLEJets.DeriveScoreWithinCore`) with the local score hypothesis
`P3Model.ScoreCubeWithin` (whitened coordinates `p3CovZ`, `p3CovD`) **derived** (`p3ScoreCubeWithin_of_paperHyps`)
and the information approximation **derived** (`p3InfoUnif_of_paperHyps`; (c), (c1) from the derived field `c`) at every `η*` with `HypC`, the transfer (c5) from `η₀` being the last conjunct of the derived field `c`
(with `η₀ ∈ H`); no remaining field; other named hypotheses of `P3_thm_grid_d` unchanged (plus `P3IsCovModel`,
`hac`). -/
theorem P3_thm_grid_d_paper (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (G : P3Grid M)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hη₀H : M.η0 ∈ H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) (ηs : P3Vec r) (hηs : ηs ∈ H)
    (calU : ℕ → Set (P3Vec q)) (hconv : ∀ n, Convex ℝ (calU n))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n)
    (hunif : G.HypUniformWhittle nobs ηs) (ut : ℕ → M.Ω → P3Vec q) (hpilot : P3OP (M.QM M.η0) ut)
    (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
    (hIh : Ihat = (fun n ω => M.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => G.Jw n (ut n ω) ηs))
    (T : ℕ → M.Ω → P3Vec q) (hT : M.IsOneStep ηs calU ut Ihat T) :
    ∀ η ∈ H, M.Expand T η ∧ ((∀ n, AEMeasurable (T n) (M.QM η)) →
      TendstoInDistribution T atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ⁻¹)) := by
  intro η hη
  have h := P3_thm_nuislan_paper hc h0 G nobs Γ hM hac hfold henv hinfo hloc hnorm hA hC1 hC2 H hH hnv hwn
  obtain ⟨hΓn, hL, -⟩ := P3_thm_lan_paper hc.toP3IsCovAt h0 G nobs Γ hfold henv hinfo hloc hnorm hA hC1 hC2
  have hadm : M.AdmissibleI ηs ut Ihat := by
    intro i j
    rcases hIh with rfl | rfl
    · simp only [sub_self, P3norm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
      intro ε hε; simp [hε.ne']
    · exact P3_oP_of_OP_unif (M.QM M.η0) (fun n u => P3norm (M.Δ n) (G.Jw n u ηs - M.Info n u ηs) i j)
        ut (fun T ε hε => (hunif hL T ε hε).mono fun n hn u hu => hn u hu i j) hpilot
  have hcfield := p3LkMain_c_of_paperHyps hc h0
      (hcond_of_p3RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η) hac
  have hinfoU := p3InfoUnif_of_paperHyps hc h0 hM fun ηs hs => (hcfield ηs hs).1
  have b_onestep := p3LkMain_b_onestep_of_gaussian_within hc.toP3IsCovAt.isGaussian.toModel nobs
    (p3ScoreCubeWithin_of_paperHyps hc h0 hM fun ηs hs => (hcfield ηs hs).1) hinfoU
    fun η' hη' T' hT' => (hcfield η' hη').2.2.2.2.2 M.η0 (hnv hH M.η0 hη₀H) T' hT'
  have hexp := b_onestep hL ηs calU hconv hballs (hnv hH ηs hηs) ut Ihat T hpilot hadm hT η (hnv hH η hη)
  exact ⟨hexp, fun hm => M.asN_of_expand hexp (h η hη).2.2.2.2.1 hΓn hC2.2 hm⟩

end P3Thms

end MLEJets.Bridge
