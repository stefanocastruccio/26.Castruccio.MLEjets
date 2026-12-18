import MLEJets.Bridge.IdentifyField
import MLEJets.FieldArgmax
import MLEJets.DeriveP23Paper

/-!
# `thm:lk-field` plugged into the Part 3 skeleton: `P3LkField` derived

The Part 3 skeleton takes `thm:lk-field` as the named hypothesis `P3LkField M nobs FD Lfield fieldEquiv` (used by
`P3_thm_indep`, `P3_thm_jointmle`). With the structural links of `MLEJets.Bridge.IdentifyField` (`P3IsFieldModel`:
the sample space carries the field, `P₀ = gaussianField μ`, the data are the field at the design points, `Lₙ(0,η)` is
the log-likelihood ratio of the data; `P3FieldVersion`: `Lc` is a version of the field log-likelihood) and those of
the earlier compositions (`P3IsCovModel`, `P3PaperHyp0`, `P3RepMatches`, `P3AllMatches`, `hac`), every field of
`P3LkField` is derived, for `FD = p3FieldMeas M Y D`, `Lfield = Lc` and
`fieldEquiv η = FieldEquiv μ D (p3FieldLaw M Y η)`:

* (i): `p3LkField_i_of_field` (`field_lk_i_sub`), from the density of the design (`FieldDesignDense`);
* (ii): `p3LkField_ii_of_field` (`field_lk_ii_mixing`), with `‖Aₙ‖_op → 0` and `Γₙ` bounded from `P3PaperHyp0`;
* (iv): `p3LkField_iv_of_paperHyps`, the argument of `P3_lkField_iv` (`AsymptoticStats.unifConv_and_argmax_of_expansion`)
  with **(d3), expansion part, and the tightness of `ûₙ` derived** (`covPath_inputs_of_far` with the derived inputs
  `p3LkSupMatWithin_of_paperHyps`, `p3LkKLMat_of_paperHyps`, `p3LkTailHS_of_paperHyps`, contiguity from the derived
  field `c`); the named hypothesis `P3LkD3Exp` and the tightness input `hΓZ` of `P3_lkField_iv` are no longer
  needed. Remaining named hypotheses of (iv): `P3LkNuisLip` ((d3), Lipschitz part) and `FieldRegular Lc H`
  (continuous paths of the version `Lc` on `H`).

## Main results

* `p3LkField_of_paperHyps`: `P3LkField` from the links and `P3LkNuisLip`, `FieldRegular`.
* `P3_thm_indep_paper` (`thm:indep`(a),(b)) and `P3_thm_jointmle_paper` (`thm:jointmle`): the skeleton theorems
  with `P3LkMain` and `P3LkField` replaced by the links (no likelihood field, no field theorem assumed).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open AsymptoticStats (FieldEquiv dataLLRVec dataLogLik fieldLogLik field_lk_i_convP field_lk_i_sub field_lk_ii_mixing
  field_lk_iii_llr field_lk_iii_mutContig llrLimit measurable_dataLogLik measurable_fieldLogLik measurable_quadScore
  quadScore quadScoreCov)

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.Skeleton
open AsymptoticStats (UnifQuadApproxOn quadCrit argmaxSet unifConv_and_argmax_of_expansion)
open scoped ENNReal

set_option linter.unusedSectionVars false

section P3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ : Measure E} [IsFiniteMeasure μ] {q r : ℕ} {M : P3Model q r}
  {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {Y : M.Ω → E → ℝ} {t : ∀ n, Fin (M.N n) → E}

/-- **(d3), expansion part, and the rate, derived** (the inputs of the argmax step of `thm:lk-field`(iv)): under all
the hypotheses and the links, for every asymptotic maximizer `(ûₙ, η̂ₙ)` of `Lₙ` over `Uₙ × H₁`,
`sup_{|u|≤T, η∈H₁}|Lₙ(u,η) - Lₙ(0,η) - (uᵀZₙ - ½uᵀΓₙu)| → 0` in probability (Fin-`q` coordinates), `Zₙ = O_P(1)` and
`ûₙ = O_P(1)` (`covPath_inputs_of_far`). -/
theorem p3_covPath_inputs_of_paperHyps (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    {nobs : ℕ → ℝ} (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs) (hAM : P3AllMatches M hc.cov F)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    {uh : ℕ → M.Ω → P3Vec q} {eh : ℕ → M.Ω → P3Vec r} (hmax : M.IsAsMax M.L U H1 uh eh) :
    UnifQuadApproxOn (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n u η ω => M.L n (WithLp.toLp 2 u) η ω - M.L n 0 η ω) (fun n ω => (M.Z n M.η0 ω).ofLp)
        (fun n => M.Γn n M.η0) H1 ∧
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖(M.Z n M.η0 ω).ofLp‖) ∧
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖(uh n ω).ofLp‖) := by
  have hC := hc.covLik
  have hcfield := p3LkMain_c_of_paperHyps hc h0
      (hcond_of_p3RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η) hac
  have hcontig : ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (hc.cov.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀)).map WithLp.ofLp) := fun η hη =>
    hc.contig_cov (hcfield η (M.hypC_of_allHyp hAll (hAll.1.H1_sub hη))).2.2.1.1
  obtain ⟨c, K, hc0, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc0 hev
  obtain ⟨η₁, hη₁⟩ := hAll.1.H1_ne
  obtain ⟨r', L, H₁', Hc, s, M', c', hH₁, hs⟩ := p3LkSupMatWithin_of_paperHyps hc h0 hM hAM calU U H H1 hAll
  obtain ⟨c', C₀, hc', hk⟩ := p3LkKLMat_of_paperHyps hc h0 hM hAM calU U H H1 hAll
  have ht := p3LkTailHS_of_paperHyps hc h0 hM hAM calU U H H1 hAll
  exact covPath_inputs_of_far hc.cov (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hAll.1.U_ball (Lik := M.L) (fun n => (hc.likPath n).mono fun ω h u η _ => h u η)
    (Z := fun n => M.Z n M.η0) hC.Z_eq hC.Γ_eq hEig hmax
    (unifQuadApproxOn_of_lkSupMatCondWithin_comp hc.cov.isCovExper_toExper _ (by simp) hH₁ hs) hc'
    (hk.mono fun n hn u hu η hη => hn u hu η (hAll.1.H1_sub hη))
    (fun hc' _ hε => farChaos_of_tailHSBody ht hc' hε) hη₁ (contig_of_mapContig (hcontig η₁ hη₁))

/-- **`P3LkField.iv` from the paper's hypotheses and the links**: (i) from the field (`p3LkField_i_of_field`), (d3)
expansion part and the rate derived (`p3_covPath_inputs_of_paperHyps`); remaining: `P3LkNuisLip` ((d3), Lipschitz
part) and `FieldRegular Lc H`. -/
theorem p3LkField_iv_of_paperHyps (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    {nobs : ℕ → ℝ} (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs) (hAM : P3AllMatches M hc.cov F)
    (hF : P3IsFieldModel μ M Y t) {D : Set E} (hD : FieldDesignDense D t) {Lc : P3Vec r → M.Ω → ℝ}
    (hver : P3FieldVersion μ M Y D Lc) (hlip : P3LkNuisLip M nobs)
    (hreg : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      FieldRegular Lc H) :
    ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    (∀ η ∈ H, AsymptoticStats.FieldEquiv μ D (p3FieldLaw M Y η)) → ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r),
      M.IsAsMax M.L U H1 uh eh →
      (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ η ∈ H, ε ≤ |M.L n 0 η ω - Lc η ω|}) atTop (𝓝 0)) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) atTop 0 := by
  intro calU U H H1 hAll hequiv uh eh hmax
  have hP := hAll.1
  obtain ⟨hd3, -, hrate⟩ := p3_covPath_inputs_of_paperHyps hc h0 hM hac hAM hAll hmax
  have hi := p3LkField_i_of_field hF hD hver
  have hpt : ∀ η ∈ H, AsymptoticStats.ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => M.L n (WithLp.toLp 2 (0 : Fin q → ℝ)) η ω - Lc η ω) := fun η hη =>
    (AsymptoticStats.convP_const_iff_tendstoInMeasure _ _).2 (hi η (hequiv η hη))
  have hS : Tendsto (fun n => M.QM M.η0 {ω | ¬ ((uh n ω).ofLp ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n} ∧
      eh n ω ∈ H1 ∧ ∀ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}, ∀ η ∈ H1,
        M.L n (WithLp.toLp 2 u) η ω ≤ M.L n (WithLp.toLp 2 (uh n ω).ofLp) (eh n ω) ω)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax (fun _ => zero_le)
      fun n => measure_mono fun ω hω h => hω ⟨?_, h.2.1, fun u hu η hη => ?_⟩
    · show WithLp.toLp 2 (uh n ω).ofLp ∈ U n
      simpa using h.1
    · have := h.2.2 (WithLp.toLp 2 u) hu η hη
      simpa using this
  obtain ⟨h1, h2⟩ := unifConv_and_argmax_of_expansion (μ := M.QM M.η0) (V := Fin q → ℝ)
    (Ln := fun n u η ω => M.L n (WithLp.toLp 2 u) η ω)
    (Q := fun n u ω => quadCrit (M.Γn n M.η0) (M.Z n M.η0 ω).ofLp u) (U := fun n => {u | WithLp.toLp 2 u ∈ U n})
    hP.H_compact hP.H1_closed hP.H1_sub hpt (hlip calU U H H1 hAll) (hreg calU U H H1 hAll).1
    (hreg calU U H H1 hAll).2 hd3 hrate hS
  refine ⟨fun ε hε => (h1 ε hε).congr fun n => rfl, ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg, argmaxSet]
    using h2 ε hε

/-- **`P3LkField` (`thm:lk-field`) derived** from the structural links and the remaining named hypotheses
`P3LkNuisLip`, `FieldRegular`: with `FD = p3FieldMeas M Y D` (`𝓕_D`-measurable), `Lfield = Lc` (a version of the
field log-likelihood) and `fieldEquiv η = FieldEquiv μ D (p3FieldLaw M Y η)`. -/
theorem p3LkField_of_paperHyps (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    {nobs : ℕ → ℝ} (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs) (hAM : P3AllMatches M hc.cov F)
    (hF : P3IsFieldModel μ M Y t) {D : Set E} (hD : FieldDesignDense D t) {Lc : P3Vec r → M.Ω → ℝ}
    (hver : P3FieldVersion μ M Y D Lc) (hlip : P3LkNuisLip M nobs)
    (hreg : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      FieldRegular Lc H) :
    P3LkField M nobs (p3FieldMeas M Y D) Lc (fun η => AsymptoticStats.FieldEquiv μ D (p3FieldLaw M Y η)) :=
  ⟨p3LkField_i_of_field hF hD hver,
    fun _ => p3LkField_ii_of_field hF hc.toP3IsCovAt h0 hD.subset,
    p3LkField_iv_of_paperHyps hc h0 hM hac hAM hF hD hver hlip hreg⟩

/-! ### Downstream theorems -/

/-- **`thm:indep`(a),(b)** from the paper's hypotheses and the field links: as `P3_thm_indep`, with `P3LkMain`
(field `c`, derived: `p3LkMain_c_of_paperHyps`) and `P3LkField` (fields (i), (ii), derived:
`p3LkField_i_of_field`, `p3LkField_ii_of_field`) replaced by the structural links `P3IsCovModel`, `P3PaperHyp0`,
`P3RepMatches`, `hac`, `P3IsFieldModel`, `P3FieldVersion`; own hypotheses: `AssH`, `HypNuisVerif`, the density of
the design and the equivalence of the laws of the field on `D` (`FieldEquiv`, the Feldman–Hájek input of
`rem:lk-field`). The premise `M.Local nobs` of (b) is not needed. -/
theorem P3_thm_indep_paper (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (G : P3Grid M) {nobs : ℕ → ℝ} (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hF : P3IsFieldModel μ M Y t) {D : Set E} (hD : FieldDesignDense D t) {Lc : P3Vec r → M.Ω → ℝ}
    (hver : P3FieldVersion μ M Y D Lc) (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H)
    (hequiv : ∀ η ∈ H, AsymptoticStats.FieldEquiv μ D (p3FieldLaw M Y η)) :
    (∀ η ∈ H, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n 0 η ω - Lc η ω) atTop 0 ∧
      P3MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0)) ∧
    (∀ (u : P3Vec q) (s : ℝ) (W : M.Ω → ℝ), p3FieldMeas M Y D W → (∃ B, ∀ ω, |W ω| ≤ B) →
      Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * s * inner ℝ u (M.Z n M.η0 ω)) * W ω ∂(M.QM M.η0)) -
        Complex.exp (-(s ^ 2 / 2 * P3qf (M.Γn n M.η0) u)) * ∫ ω, (W ω : ℂ) ∂(M.QM M.η0)) atTop (𝓝 0)) := by
  have hcfield := p3LkMain_c_of_paperHyps hc h0
      (hcond_of_p3RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η) hac
  exact ⟨fun η hη => ⟨p3LkField_i_of_field hF hD hver η (hequiv η hη), (hcfield η (hnv hH η hη)).2.2.1⟩,
    p3LkField_ii_of_field hF hc.toP3IsCovAt h0 hD.subset⟩

/-- **`thm:jointmle`** from the paper's hypotheses and the field links: as `P3_thm_jointmle`, with `P3LkMain`
(field `d1`, derived: `P3_lkMain_d1_of_cov_HS` with `p3LkSupMatWithin_of_paperHyps`, `p3LkKLMat_of_paperHyps`,
`p3LkTailHS_of_paperHyps`; field `a`, derived, giving the CLT `Zₙ ⇒ N(0,Γ)`) and `P3LkField` (field (iv), derived:
`p3LkField_iv_of_paperHyps`) replaced by the structural links; remaining named hypotheses `P3LkNuisLip` ((d3),
Lipschitz part) and `FieldRegular Lc H` (continuous version of the field log-likelihood); own hypotheses: all the
hypotheses (`AllHyp` with `H₁ = H`), `Γₙ → Γ ≻ 0`, density of the design, equivalence of the laws of the field. -/
theorem P3_thm_jointmle_paper (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    {nobs : ℕ → ℝ} (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs) (hAM : P3AllMatches M hc.cov F)
    (hF : P3IsFieldModel μ M Y t) {D : Set E} (hD : FieldDesignDense D t) {Lc : P3Vec r → M.Ω → ℝ}
    (hver : P3FieldVersion μ M Y D Lc) (hlip : P3LkNuisLip M nobs)
    (hreg : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      FieldRegular Lc H)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (calU U : ℕ → Set (P3Vec q)) (H : Set (P3Vec r))
    (hall : M.AllHyp nobs calU U H H) (hequiv : ∀ η ∈ H, AsymptoticStats.FieldEquiv μ D (p3FieldLaw M Y η))
    (hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef) :
    ∀ uh eh, M.IsMax M.L U H uh eh →
      M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) ∧
      (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ η ∈ H, ε ≤ |M.L n 0 η ω - Lc η ω|}) atTop (𝓝 0)) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H ∧ ∀ η' ∈ H, Lc η' ω ≤ Lc η ω}) atTop 0 := by
  intro uh eh hmax
  have hm := M.isAsMax_of_max hmax
  have hcfield := p3LkMain_c_of_paperHyps hc h0
      (hcond_of_p3RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η) hac
  have d1 := P3_lkMain_d1_of_cov_HS nobs hc.covLik hc.likPath (fun _ _ _ _ hAll η hη => hc.contig_cov
    (hcfield η (M.hypC_of_allHyp hAll (hAll.1.H1_sub hη))).2.2.1.1)
    (p3LkSupMatWithin_of_paperHyps hc h0 hM hAM) (p3LkKLMat_of_paperHyps hc h0 hM hAM)
    (p3LkTailHS_of_paperHyps hc h0 hM hAM)
  have hexp := d1 _ _ _ _ hall uh eh hm
  have hclt := M.clt_of_LAN (hc.toP3IsCovAt.lan (p3GaussCond0_of_paperHyps hc.toP3IsCovAt h0)) hΓn
  exact ⟨hexp, fun hmeas => M.asN_of_expand hexp hclt hΓn hΓ hmeas,
    p3LkField_iv_of_paperHyps hc h0 hM hac hAM hF hD hver hlip hreg _ _ _ _ hall hequiv uh eh hm⟩

end P3

end MLEJets.Bridge
