import MLEJets.DeriveP23Paper

/-!
# `thm:part2`(b) and `prop:nlbeta`(a),(b) without contiguity of whole-sequence laws

The earlier statements `P2_thm_part2_b_paper`, `P2_prop_nlbeta_ab_paper` (`DeriveP23Paper.lean`) assume
`hcont : ∀ η ηs, HypC η → HypC ηs → Contig (fun _ => QM ηs) (fun _ => QM η)`, contiguity of **constant** sequences of
laws on the sample space, i.e. `QM η ≪ QM ηs`. For a Gaussian model realized on the product of the stage data spaces
this is false when `η ≠ η₀` (the product laws are mutually singular, Kakutani), so those statements say nothing about
`η ≠ η₀`. `hcont` enters only through the last conjunct of field `c` (the transfer `Expand T η* → Expand T η` for an
arbitrary `T` on the sample space). Here:

* `P2Model.convP_data_transfer`: `o_P(1)` transfer from `P_{ϑ₀,η₁}` to `P_{ϑ₀,η₂}` for variables that are a.e. a
  measurable function of the stage-`n` data, under contiguity of the laws of the stage-`n` data;
* `P2IsCovModel.expand_transfer_data`: `Tₙ = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀` gives the same with `Zₙ(η)` under
  `P_{ϑ₀,η}`, for `Tₙ` a measurable function of the stage-`n` data (`Zₙ(η₀)` is a quadratic form of the data under both
  laws, `score_eq`, `score0N`);
* `p2LkMain_c_noCont_of_gaussian_eigen`, `p2LkMain_c_noCont_of_paperHyps`: the first five conjuncts of field `c`
  (`Γₙ(η) - Γₙ(η₀) → 0`, `Zₙ(η) - Zₙ(η₀) → 0` under `P₀` and under `P_{ϑ₀,η}`, mutual contiguity of the data laws,
  LAN at `η`), with no contiguity hypothesis;
* **`P2_thm_part2_b_paper_noCont`**, **`P2_prop_nlbeta_ab_paper_noCont`**: the conclusions of the `_paper` versions,
  with the one-step estimator's expansion under `P₀` for every one-step estimator and under every `P_{ϑ₀,η}`,
  `η ∈ H`, for a one-step estimator that is a measurable function of the stage-`n` data; no `hcont`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton AsymptoticStats
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **`o_P(1)` transfer for functions of the stage data** (Part 2 skeleton): if `Xₙ = xₙ(yₙ)` a.e. under both
`P_{ϑ₀,η₁}` and `P_{ϑ₀,η₂}` with `xₙ` measurable and the laws of the data `yₙ` at `η₂` are contiguous to those at
`η₁`, then `Xₙ = o_P(1)` under `P_{ϑ₀,η₁}` gives `Xₙ = o_P(1)` under `P_{ϑ₀,η₂}`. -/
theorem P2Model.convP_data_transfer {q r : ℕ} (M : P2Model q r) {η₁ η₂ : P2Vec r}
    (hc : P2Contig (fun n => M.Pn n 0 η₁) (fun n => M.Pn n 0 η₂))
    (hm₁ : ∀ n, AEMeasurable (M.data n) (M.QM η₁)) (hm₂ : ∀ n, AEMeasurable (M.data n) (M.QM η₂))
    {X : ℕ → M.Ω → ℝ} {x : ∀ n, (Fin (M.N n) → ℝ) → ℝ} (hx : ∀ n, Measurable (x n))
    (hX₁ : ∀ n, X n =ᵐ[M.QM η₁] fun ω => x n (M.data n ω))
    (hX₂ : ∀ n, X n =ᵐ[M.QM η₂] fun ω => x n (M.data n ω))
    (h : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM η₁) X) :
    ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM η₂) X := by
  intro ε hε
  set S : ∀ n, Set (Fin (M.N n) → ℝ) := fun n => {y | ε ≤ |x n y|} with hSdef
  have hS : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le measurable_const (hx n).abs
  have key : ∀ (η : P2Vec r), (∀ n, AEMeasurable (M.data n) (M.QM η)) →
      (∀ n, X n =ᵐ[M.QM η] fun ω => x n (M.data n ω)) →
      ∀ n, M.QM η {ω | ε ≤ |X n ω|} = M.Pn n 0 η (S n) := by
    intro η hm hX n
    have e1 : M.QM η {ω | ε ≤ |X n ω|} = M.QM η (M.data n ⁻¹' S n) := by
      refine measure_congr ?_
      filter_upwards [hX n] with ω hω
      simp only [hSdef, Set.mem_preimage, Set.mem_ofPred_eq, hω]
    rw [e1, ← Measure.map_apply_of_aemeasurable (hm n) (hS n), M.Q_data]
  have h1 := h ε hε
  simp only [key η₁ hm₁ hX₁] at h1
  simp only [key η₂ hm₂ hX₂]
  exact hc S hS h1

/-- **Field `c` of `P2LkMain`, first five conjuncts, without any contiguity hypothesis** (the proof of
`p2LkMain_c_of_gaussian_eigen` without its last conjunct, the only one that used `hcont`). -/
theorem p2LkMain_c_noCont_of_gaussian_eigen {q r : ℕ} {M : P2Model q r} {m : ℕ → ℕ}
    {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E D) (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) (nobs : ℕ → ℝ)
    (W : P2Vec r → ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (E' : P2Vec r → ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D' : P2Vec r → ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hη : ∀ η, M.HypC nobs η → M.GaussianCAtEigen z D η (W η) (E' η) (D' η)) :
    ∀ η, M.HypC nobs η →
      Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
      M.LAN η ∧
      TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  intro η hH
  have h := hη η hH
  obtain ⟨g, hg, hd0, hd⟩ := h.data
  obtain ⟨Cf, hCf⟩ := h.htrF
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := h.hspec
  obtain ⟨S, B, hS, hB, hΔ⟩ := h.hΔinv
  exact ⟨h.gauss.tendsto_Γn_sub_inv hG S B hS hB hΔ hC,
    h.gauss.tendstoInMeasure_score_sub_base hG h.Z_eq0 h.htrM h.hshift,
    h.gauss.p2MutContig_of_eigen hG g hg hd0 hd hc₁ hspec hCf,
    h.gauss.lan h.h1 h.h2 h.hC h.hnormD,
    h.gauss.tendstoInMeasure_score_sub_of_eigen hG h.Z0_eq h.htrM h.hshift hc₁ hspec hCf⟩

section P2CovModelC

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P2Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **Field `c` of `P2LkMain`, first five conjuncts, from the paper's hypotheses, without `hcont`.** -/
theorem p2LkMain_c_noCont_of_paperHyps (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V)
    {nobs : ℕ → ℝ} (hcond : ∀ η, M.HypC nobs η → P2PaperHypNuis M SigN dSigN F V η) :
    ∀ η, M.HypC nobs η →
      Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
      M.LAN η ∧
      TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 :=
  p2LkMain_c_noCont_of_gaussian_eigen hc.toP2IsCovAt.isGaussian
    (p2GaussCond0_of_paperHyps hc.toP2IsCovAt h0).lan.h3 nobs
    (fun η => p2W M Sig SigN η) (fun η => p2E' M SigN η) (fun η => p2D' M SigN dSigN η)
    (fun η hH => p2GaussianCAtEigen_of_paperHyps hc.toP2IsCovAt h0 (hcond η hH) (hc.identAt η))

end P2CovModelC

section P2CovModel

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- The score at `(ϑ₀,η₀)` as a function of the data vector (`P2IsCovAt.score_eq`). -/
noncomputable def p2Score0Fn (Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (n : ℕ) (y : Fin (M.N n) → ℝ) : P2Vec q :=
  WithLp.toLp 2 fun a => M.Δ n a * ((quadForm ((Sig n 0)⁻¹ * dSig n a * (Sig n 0)⁻¹) (WithLp.toLp 2 y) -
      ((Sig n 0)⁻¹ * dSig n a).trace) / 2)

lemma measurable_p2Score0Fn (n : ℕ) : Measurable (p2Score0Fn (M := M) Sig dSig n) := by
  have : Continuous (p2Score0Fn (M := M) Sig dSig n) := by
    unfold p2Score0Fn quadForm
    fun_prop
  exact this.measurable

/-- **Transfer of the expansion from `P₀` to `P_{ϑ₀,η}` for estimators that are measurable functions of the stage-`n`
data** (Part 2, the Gaussian model at every nuisance value): if `Tₙ = gₙ(yₙ)` with `gₙ` measurable,
`Tₙ = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀`, the data laws at `η` are contiguous to those at `η₀`,
`Zₙ(η) - Zₙ(η₀) → 0` under `P_{ϑ₀,η}` and `‖Γₙ(η₀)⁻¹v‖ ≤ K‖v‖`, then `Tₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}`. -/
theorem P2IsCovModel.expand_transfer_data (hc : P2IsCovModel M Sig dSig SigN dSigN) {η : P2Vec r}
    (hcon : P2Contig (fun n => M.Pn n 0 M.η0) (fun n => M.Pn n 0 η))
    (hZ : TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) {K : ℝ}
    (hK : ∀ᶠ n in atTop, ∀ v : P2Vec q, ‖P2act (M.Γn n M.η0)⁻¹ v‖ ≤ K * ‖v‖)
    {T : ℕ → M.Ω → P2Vec q} (hTd : ∀ n, ∃ g : (Fin (M.N n) → ℝ) → P2Vec q, Measurable g ∧ T n = g ∘ M.data n)
    (hT : M.Expand T M.η0) : M.Expand T η := by
  choose g hg hTg using hTd
  unfold P2Model.Expand at hT ⊢
  rw [tendstoInMeasure_zero_iff_convP_norm] at hT hZ ⊢
  set x : ∀ n, (Fin (M.N n) → ℝ) → ℝ := fun n y =>
    ‖g n y - P2act (M.Γn n M.η0)⁻¹ (p2Score0Fn (M := M) Sig dSig n y)‖ with hxdef
  have hxm : ∀ n, Measurable (x n) := fun n =>
    ((hg n).sub ((P2act (M.Γn n M.η0)⁻¹).continuous.measurable.comp (measurable_p2Score0Fn n))).norm
  have hX : ∀ n η', (M.score n 0 M.η0 =ᵐ[M.QM η'] fun ω => p2Score0Fn (M := M) Sig dSig n (M.data n ω)) →
      (fun ω => ‖T n ω - P2act (M.Γn n M.η0)⁻¹ (M.Z n M.η0 ω)‖) =ᵐ[M.QM η'] fun ω => x n (M.data n ω) := by
    intro n η' h
    filter_upwards [h] with ω hω
    simp only [hxdef, hTg n, Function.comp_apply, P2Model.Z]
    rw [hω]
  have h1 := P2Model.convP_data_transfer M hcon (fun n => hc.data_measN n M.η0) (fun n => hc.data_measN n η) hxm
    (fun n => hX n M.η0 (hc.score_eq n)) (fun n => hX n η (hc.score0N n η)) hT
  refine (h1.add (hZ.const_mul K)).of_abs_le_ae (hK.mono fun n hn => ae_of_all _ fun ω => ?_)
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  have e : T n ω - P2act (M.Γn n M.η0)⁻¹ (M.Z n η ω) =
      (T n ω - P2act (M.Γn n M.η0)⁻¹ (M.Z n M.η0 ω)) +
        P2act (M.Γn n M.η0)⁻¹ (-(M.Z n η ω - M.Z n M.η0 ω)) := by
    rw [map_neg, map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((hn _).trans (le_of_eq ?_)))
  rw [norm_neg]

end P2CovModel

section P2Thms

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P2Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

open P2Model P2Design in
/-- **`thm:part2`(b) from the paper's hypotheses, without `hcont`**: as `P2_thm_part2_b_paper` with the hypothesis
`hcont` (contiguity of constant sequences of sample-space laws, false for a product realization when `η ≠ η₀`)
removed. The one-step estimator at `η* ∈ H` satisfies `Tₙ = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀`, and, when it is a
measurable function of the stage-`n` data, `Tₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under every `P_{ϑ₀,η}`, `η ∈ H` (transfer through
the contiguity of the data laws, derived). Other conclusions as `P2_thm_part2_b_paper`. -/
theorem P2_thm_part2_b_paper_noCont (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V)
    (D : P2Design M) (nobs : ℕ → ℝ) (e : Fin q)
    (hM : P2RepMatches M nobs SigN dSigN F V)
    (hAM : P2AllMatches M hc.cov F)
    (H : Set (P2Vec r)) (hη₀H : M.η0 ∈ H) (hver : D.HypNuggetVerif nobs e H) (hS : D.AssStd) (hIe : D.InfoEps e) :
    M.LAN M.η0 ∧
    (∀ η ∈ H, Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0)) ∧
    (∀ (ηs : P2Vec r), ηs ∈ H → ∀ (calU : ℕ → Set (P2Vec q)), (∀ n, Convex ℝ (calU n)) →
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        M.Expand T M.η0 ∧
        ((∀ n, ∃ g : (Fin (M.N n) → ℝ) → P2Vec q, Measurable g ∧ T n = g ∘ M.data n) → ∀ η ∈ H, M.Expand T η)) ∧
    (∀ (calU U : ℕ → Set (P2Vec q)), M.HypP calU U H H → D.HypNuggetGlobal nobs e calU H →
      P2IdentEps M U →
      (∀ ηs ∈ H, ∀ uh eh, M.IsMax M.L U {ηs} uh eh → M.Expand uh M.η0) ∧
      (∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0)) := by
  have hcfield := p2LkMain_c_noCont_of_paperHyps hc h0
      (hcond_of_p2RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η)
  have d1 := P2_lkMain_d1_of_cov_HS nobs hc.covLik hc.likPath (fun _ _ _ _ hAll η hη => hc.contig_cov
    (hcfield η (M.hypC_of_allHyp hAll (hAll.1.H1_sub hη))).2.2.1.1)
    (p2LkSupMatWithin_of_paperHyps hc h0 hM hAM) (p2LkKLMat_of_paperHyps hc h0 hM hAM)
    (p2LkTailHS_of_paperHyps hc h0 hM hAM)
  have hinfo := p2InfoUnif_of_paperHyps hc h0 hM fun ηs hs => (hcfield ηs hs).1
  have hscore := p2ScoreCubeWithin_of_paperHyps hc h0 hM fun ηs hs => (hcfield ηs hs).1
  have hG := hc.toP2IsCovAt.isGaussian
  obtain ⟨hL, hF5, hC⟩ := hver hS hIe
  refine ⟨hc.toP2IsCovAt.lan (p2GaussCond0_of_paperHyps hc.toP2IsCovAt h0), fun η hη => ?_,
    fun ηs hηs calU hconv hballs ut Ihat T hut hadm hT => ?_, fun calU U hP hglob hK => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := hcfield η (hC η hη)
    exact ⟨h1, h2, h3⟩
  · obtain ⟨c, C, hc', hEig, -⟩ := hL.2.2.1
    have hexp0 := GaussianLean.Skeleton.P2Model.p2_expand_oneStep_of_unif hG hc' hEig
      ((hscore ηs (hC ηs hηs)).unifScoreApprox hG) (hinfo ηs (hC ηs hηs)) hballs hut hadm hT
    refine ⟨hexp0, fun hTd η hη => ?_⟩
    have h := hcfield η (hC η hη)
    exact hc.expand_transfer_data h.2.2.1.2 h.2.2.2.2 (hEig.mono fun n hn v => P2_inv_bound hc' hn v) hTd hexp0
  · obtain ⟨hF1, hF2, hE, hN, hB⟩ := hglob hS hIe
    have hall : ∀ H1, M.HypP calU U H H1 → M.AllHyp nobs calU U H H1 := fun H1 hP1 =>
      ⟨hP1, hF1, hF2, hL.2.1, hL.2.2.1, hF5, hE, hN, hK, hB⟩
    refine ⟨fun ηs hηs uh eh hmax => ?_, fun uh eh hmax => ?_⟩
    · exact d1 _ _ _ _ (hall {ηs} (hP.with_H1 (by simpa using hηs) isClosed_singleton ⟨ηs, rfl⟩))
        uh eh (M.isAsMax_of_max hmax)
    · exact d1 _ _ _ _ (hall H hP) uh eh (M.isAsMax_of_max hmax)

open P2Model P2Design in
/-- **`prop:nlbeta`(a),(b) from the paper's hypotheses, without `hcont`**: as `P2_prop_nlbeta_ab_paper` with
`hcont` removed; the one-step estimator's expansion under `P₀`, and under every `P_{ϑ₀,η}`, `η ∈ H`, when it is a
measurable function of the stage-`n` data. -/
theorem P2_prop_nlbeta_ab_paper_noCont (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V)
    (D : P2Design M) (nobs : ℕ → ℝ) (e : Fin q)
    (hM : P2RepMatches M nobs SigN dSigN F V)
    (H : Set (P2Vec r)) (hη₀H : M.η0 ∈ H) (hinfoe : D.HypNlBetaInfo e) (hloc : D.HypNlBetaLocal nobs H)
    (hb : D.nlbeta) (hdes : D.fill ∨ D.locregBeta) :
    D.InfoEps e ∧ M.LAN M.η0 ∧
    (∀ η ∈ H, Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) ∧
    (∀ (ηs : P2Vec r), ηs ∈ H → ∀ (calU : ℕ → Set (P2Vec q)), (∀ n, Convex ℝ (calU n)) →
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        M.Expand T M.η0 ∧
        ((∀ n, ∃ g : (Fin (M.N n) → ℝ) → P2Vec q, Measurable g ∧ T n = g ∘ M.data n) → ∀ η ∈ H, M.Expand T η)) := by
  have hcfield := p2LkMain_c_noCont_of_paperHyps hc h0
      (hcond_of_p2RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η)
  have hinfo := p2InfoUnif_of_paperHyps hc h0 hM fun ηs hs => (hcfield ηs hs).1
  have hscore := p2ScoreCubeWithin_of_paperHyps hc h0 hM fun ηs hs => (hcfield ηs hs).1
  have hG := hc.toP2IsCovAt.isGaussian
  obtain ⟨hL, -, hC⟩ := hloc hb hdes
  refine ⟨hinfoe hb hdes, hc.toP2IsCovAt.lan (p2GaussCond0_of_paperHyps hc.toP2IsCovAt h0),
    fun η hη => ⟨(hcfield η (hC η hη)).1, (hcfield η (hC η hη)).2.1⟩,
    fun ηs hηs calU hconv hballs ut Ihat T hut hadm hT => ?_⟩
  obtain ⟨c, C, hc', hEig, -⟩ := hL.2.2.1
  have hexp0 := GaussianLean.Skeleton.P2Model.p2_expand_oneStep_of_unif hG hc' hEig
    ((hscore ηs (hC ηs hηs)).unifScoreApprox hG) (hinfo ηs (hC ηs hηs)) hballs hut hadm hT
  refine ⟨hexp0, fun hTd η hη => ?_⟩
  have h := hcfield η (hC η hη)
  exact hc.expand_transfer_data h.2.2.1.2 h.2.2.2.2 (hEig.mono fun n hn v => P2_inv_bound hc' hn v) hTd hexp0

end P2Thms

end MLEJets.Bridge
