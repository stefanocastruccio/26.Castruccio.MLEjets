import MLEJets.Bridge.NlBetaInfoEpsPaper_55a
import MLEJets.Bridge.NlBetaFarHPaper_54b
import MLEJets.Bridge.P2CRawPartC_51m
import AsymptoticStats.ContigLowerTight

/-!
# `prop:nlbeta`(c) for a general family, `H₁ ⊆ H` arbitrary, `ass:infoeps` derived

Paper: `supp/part2.tex` l.536–540 (maximisation over `Θ × H₁ × S`, `H₁ = H` or `H₁ = {η*}`), `prop:nlbeta`(c)
(l.572–574).

* `contig_of_p2_55a`, **`lowerTight_L_of_contig_55a`**: Le Cam's first lemma for the skeleton log-likelihood of a
  Gaussian covariance model of Part 2 (`P2HypLeCam1` proved, `hypLeCam1_55a`);
* **`expand_sub_cov_55a`**: `P2IsCovModel.expand_joint_cov_52c` with the nuisance maximised over any nonempty
  `H₁ ⊆ H` (the comparison point is `(0, η₁)`, `η₁ ∈ H₁`, contiguous to the truth);
* **`nlbeta_c_sub_55a`**: every exact maximiser over the raw `Θ × H₁ × S`, `∅ ≠ H₁ ⊆ H`, expands,
  `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀`. Hypotheses: `ass:nlbeta` (`NlBetaAssH2_53o` and `QuNearF3w`), `S`
  compact in `(0,∞)` with `σ₀²` in its interior, `K_n → ∞`, `Lₙ = log N_n`, and a `prop:nlorders` design. The model is
  `(noisyCov …).toModel A` for ANY atoms `A` (the statement does not depend on them);
* **`nlbeta_c_jointH_paper_55a`** (`H₁ = H`), **`nlbeta_c_star_paper_55a`** (`H₁ = {η*}`, any `η* ∈ H`);
* **`nlbeta_c_paper_55a`** (nuisance known, `H₁ = {η₀}`): from the smaller package `NlBetaAss_52m` and `QuNearF3w`.

`ass:infoeps` is no longer a hypothesis anywhere.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Density
open AsymptoticStats (UnifQuadApproxOn Contig)
open scoped ENNReal

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- The skeleton's contiguity (measurable events, laws on `ℝ^{Nₙ}`) in the form used by `expand_of_covPath_of_far`
(all events, laws on `EuclideanSpace`). -/
lemma contig_of_p2_55a (hc : P2IsCovModel M Sig dSig SigN dSigN) {η : P2Vec r}
    (h : P2Contig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0)) :
    Contig (fun n => multivariateGaussian 0 (hc.cov.Sig n 0 η))
      (fun n => multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀)) := by
  have h' := hc.contig_cov h
  have hm : ∀ n, Measurable (WithLp.toLp 2 : (Fin (M.N n) → ℝ) → EuclideanSpace ℝ (Fin (M.N n))) := fun n =>
    (PiLp.continuous_toLp 2 _).measurable
  have hm' : ∀ n, Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin (M.N n)) → (Fin (M.N n) → ℝ)) := fun n =>
    (PiLp.continuous_ofLp 2 _).measurable
  intro A hA
  set B : ∀ n, Set (EuclideanSpace ℝ (Fin (M.N n))) := fun n =>
    toMeasurable (multivariateGaussian 0 (hc.cov.Sig n 0 η)) (A n)
  have hBm : ∀ n, MeasurableSet (B n) := fun n => measurableSet_toMeasurable _ _
  have hB : Tendsto (fun n => multivariateGaussian 0 (hc.cov.Sig n 0 η) (B n)) atTop (𝓝 0) := by
    simpa only [B, measure_toMeasurable] using hA
  have key : ∀ n (η' : P2Vec r), ((multivariateGaussian 0 (hc.cov.Sig n 0 η')).map WithLp.ofLp)
      ((WithLp.toLp 2 : (Fin (M.N n) → ℝ) → EuclideanSpace ℝ (Fin (M.N n))) ⁻¹' (B n)) =
      multivariateGaussian 0 (hc.cov.Sig n 0 η') (B n) := fun n η' => by
    rw [Measure.map_apply (hm' n) (hm n (hBm n))]
    rfl
  have h1 := h' (fun n => (WithLp.toLp 2 : (Fin (M.N n) → ℝ) → EuclideanSpace ℝ (Fin (M.N n))) ⁻¹' (B n))
    (fun n => hm n (hBm n)) (by simpa only [key] using hB)
  simp only [key] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    (fun n => measure_mono (subset_toMeasurable _ _))

/-- **Le Cam's first lemma, lower-tightness form, for a Gaussian covariance model of Part 2**: if
`P_{ϑ₀,η₀} ◁ P_{ϑ₀,η}` then `Lₙ(0,η)` is lower tight under `P₀`. -/
theorem lowerTight_L_of_contig_55a (hc : P2IsCovModel M Sig dSig SigN dSigN) {η : P2Vec r}
    (h : P2Contig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0)) :
    P2LowerTight (M.QM M.η0) (fun n ω => M.L n 0 η ω) := by
  have hcontig := contig_of_p2_55a hc h
  set C := hc.cov with hC
  have hCv := hc.covLik
  set X : ∀ n, EuclideanSpace ℝ (Fin (M.N n)) → ℝ := fun n y => C.logLik n 0 η y with hXdef
  have hX : ∀ n, Measurable (X n) := fun n =>
    Real.measurable_log.comp ((measurable_mvGaussianPDFReal _).div (measurable_mvGaussianPDFReal _))
  have hν : ∀ ε > 0, ∃ K : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (C.Sig n 0 η) {y | X n y < -K} ≤ ENNReal.ofReal ε := by
    intro ε hε
    refine ⟨-Real.log ε, Eventually.of_forall fun n => ?_⟩
    rw [multivariateGaussian_eq_withDensity_ratio (C.Sig_pd n 0 C.η₀) (C.Sig_pd n 0 η)]
    refine (AsymptoticStats.withDensity_lt_neg_le_exp _ (hX n) _ fun y _ => le_of_eq ?_).trans_eq ?_
    · congr 1
      simp only [hXdef, CovData.logLik]
      rw [Real.exp_log (div_pos (mvGaussianPDFReal_pos (C.Sig_pd n 0 η) _)
        (mvGaussianPDFReal_pos (C.Sig_pd n 0 C.η₀) _))]
    · rw [neg_neg, Real.exp_log hε]
  have hμ := AsymptoticStats.lowerTight_of_contig (fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀))
    (fun n => multivariateGaussian 0 (C.Sig n 0 η)) X hX (fun B _ h => hcontig B h) hν
  intro ε hε
  obtain ⟨K, hK⟩ := hμ ε hε
  refine ⟨K, hK.mono fun n hn => ?_⟩
  have hs : MeasurableSet {y | X n y < -K} := measurableSet_lt (hX n) measurable_const
  have hzm : AEMeasurable (fun ω => (WithLp.toLp 2 (M.data n ω) : EuclideanSpace ℝ (Fin (M.N n)))) (M.QM M.η0) :=
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hCv.data_meas n)
  have hp := hc.likPath n
  calc M.QM M.η0 {ω | M.L n 0 η ω < -K}
      ≤ M.QM M.η0 ((fun ω => (WithLp.toLp 2 (M.data n ω) : EuclideanSpace ℝ (Fin (M.N n)))) ⁻¹' {y | X n y < -K}) := by
        refine measure_mono_ae ?_
        filter_upwards [hp] with ω hω h1
        have h2 := hω 0 η
        change M.L n 0 η ω < -K at h1
        rw [h2] at h1
        exact h1
    _ = (M.QM M.η0).map (fun ω => (WithLp.toLp 2 (M.data n ω) : EuclideanSpace ℝ (Fin (M.N n))))
          {y | X n y < -K} := (Measure.map_apply_of_aemeasurable hzm hs).symm
    _ = multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | X n y < -K} := by rw [hCv.map_data n]
    _ ≤ _ := hn

/-- `P2HypLeCam1` holds for every Gaussian covariance model of Part 2. -/
theorem hypLeCam1_55a (hc : P2IsCovModel M Sig dSig SigN dSigN) (η : P2Vec r) : P2HypLeCam1 M η :=
  fun h => lowerTight_L_of_contig_55a hc h.1

/-- **ML over `Uₙ × H₁`, `∅ ≠ H₁ ⊆ H`, for a Gaussian covariance model of Part 2**, from the uniform inputs over `H`
of `P2IsCovModel.expand_joint_cov_52c` and contiguity of `P_{ϑ₀,η₁}`, `η₁ ∈ H₁`, with the truth. -/
theorem expand_sub_cov_55a (hc : P2IsCovModel M Sig dSig SigN dSigN) (iβ : Fin q) (Lh : ℕ → ℝ)
    (U : ℕ → Set (P2Vec q)) {H H₁ : Set (P2Vec r)} (hH₁ : H₁ ⊆ H) {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    (hcon : P2Contig (fun n => M.Pn n 0 η₁) (fun n => M.Pn n 0 M.η0))
    (hfar : P2FarBound M (P2far M iβ Lh 2 U H))
    (hUb : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ P2near M iβ Lh 2 U n)
    (hEig : GaussianLean.Skeleton.LK.EigBdd (fun n => M.Γn n M.η0))
    (hd3 : UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
      (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω)
      (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀) (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) H)
    {c C₀ : ℝ} (hc0 : 0 < c)
    (hkl : ∀ᶠ n in atTop, ∀ u ∈ P2near M iβ Lh 2 U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ hc.cov.klM n u.ofLp η)
    (hfarC : ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈
        P2near M iβ Lh 2 U n}, T < ‖u‖ ∧ ∃ η ∈ H, c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
            (hc.cov.chaosMat n u η).trace)|} ≤ ε) :
    ∀ uh eh, M.IsMax M.L U H₁ uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  have hcmp := lowerTight_L_of_contig_55a hc hcon
  have hfar₁ : P2FarBound M (P2far M iβ Lh 2 U H₁) := fun K =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfar K) (fun _ => zero_le)
      (fun n => measure_mono fun ω ⟨p, hp, h⟩ => ⟨p, ⟨hp.1, hp.2.1, hH₁ hp.2.2⟩, h⟩)
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P2near M iβ Lh 2 U n → ∀ η ∈ H₁, (u, η) ∈ P2far M iβ Lh 2 U H₁ n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hη⟩
    by_contra hc
    exact hnu ⟨hu, lt_of_not_ge hc⟩
  have h0 : ∀ᶠ n in atTop, (0 : P2Vec q) ∈ U n := by
    filter_upwards [hUb 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := M.max_in_near hcov h0 hη₁ (by intro K; exact hfar₁ K) hcmp (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P2near M iβ Lh 2 U n ⊆ U n := fun n u hu => hu.1
  have hnearmax := M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin
  have hC := hc.covLik
  have hη : M.η0 = hc.cov.η₀ := hC.η₀_eq.symm
  have hd3₁ : UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
      (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω)
      (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀) (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) H₁ :=
    fun T ε hε => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hd3 T ε hε) (fun _ => zero_le)
      (fun n => measure_mono fun ω ⟨u, hu, η, hη, h⟩ => ⟨u, hu, η, hH₁ hη, h⟩)
  exact expand_of_covPath_of_far hc.cov (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hUb (Lik := M.L) (fun n => (hc.likPath n).mono fun ω h u η _ => h u η) (Z := fun n => M.Z n M.η0)
    hC.Z_eq hC.Γ_eq hEig hnearmax hd3₁ hc0 (hkl.mono fun n hn u hu η hη => hn u hu η (hH₁ hη))
    (fun {c'} hc' {ε} hε => by
      obtain ⟨T, hT⟩ := hfarC hc' hε
      refine ⟨T, hT.mono fun n hn => (measure_mono ?_).trans hn⟩
      rintro y ⟨u, hu, hTu, η, hη, h⟩
      exact ⟨u, hu, hTu, η, hH₁ hη, h⟩) hη₁
    (contig_of_p2_55a hc hcon)

end MLEJets.Bridge

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression ProbabilityTheory GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc QuasiUnifK2)
open MLEJets.Bridge.R52j
open scoped InnerProductSpace ENNReal

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- The paper's `S` (compact in `(0,∞)`, a neighbourhood of `σ₀²`) lies in a bounded logarithmic range. -/
lemma S_log_55a (hσ : 0 < σ0sq) {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) :
    ∃ κ0 : ℝ, ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0 := by
  have hctn : ContinuousOn (fun s : ℝ => |Real.log (s / σ0sq)|) S :=
    (ContinuousOn.log (continuousOn_id.div_const _) fun s hs => (div_pos (hSp hs) hσ).ne').abs
  obtain ⟨κ0, h⟩ := hSc.bddAbove_image hctn
  exact ⟨κ0, fun s hs => h (mem_image_of_mem _ hs)⟩

/-- The degree and the constant of a `prop:nlorders` design in the form used by the (c) chain. -/
lemma design_55a (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hK : Tendsto K atTop atTop)
    (hQ : QuasiUnifK2 D K xd) :
    ∃ (D₂ : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ) (Ch : ℝ), (interior D₂).Nonempty ∧ d ≤ m ∧
      2 * P.β0 < 2 * (m : ℝ) + 2 ∧ closeExp d m < 1 - d / (2 * P.β0) ∧ 0 < Ch ∧
      ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))) := by
  obtain ⟨-, D₂, hDi, Ch, hfill⟩ := hQ
  obtain ⟨m0, hmd0, -, ham0⟩ := MLEJets.Bridge.P1ScoreFamily.exists_lpr_degree (d := d) P.dim_lt
  refine ⟨D₂, m0 + Nat.ceil P.β0, max Ch 1, hDi, le_trans hmd0 (Nat.le_add_right _ _), ?_, ?_,
    lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  · have h1 := Nat.le_ceil P.β0
    push_cast
    linarith [(Nat.cast_nonneg m0 : (0 : ℝ) ≤ m0)]
  · refine lt_of_le_of_lt ?_ ham0
    unfold closeExp
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    push_cast
    linarith [(Nat.cast_nonneg (Nat.ceil P.β0) : (0 : ℝ) ≤ (Nat.ceil P.β0 : ℕ))]
  · filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hn1 y hy
    obtain ⟨i, hi⟩ := hn y hy
    refine ⟨i, hi.trans ?_⟩
    have : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hn1
    rw [max_eq_left this]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)

set_option maxHeartbeats 16000000 in
/-- **`prop:nlbeta`(c), general family, nuisance maximised over any nonempty `H₁ ⊆ H`** (the paper's `H₁ = H` or
`{η*}`): every exact maximiser of the likelihood over the raw `Θ × H₁ × S` satisfies
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀`, `Δₙ = diag(Iₙ)^{-1/2}`. Hypotheses: `ass:nlbeta`
(`NlBetaAssH2_53o`, `QuNearF3w`), `S` compact in `(0,∞)` with `σ₀²` in its interior, a `prop:nlorders` design. -/
theorem nlbeta_c_sub_55a (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K xd)
    (A : P2Atoms (q + 1) r K) {H₁ : Set (P2Vec r)} (hH₁ : H₁ ⊆ H) (hne : H₁.Nonempty) :
    let M := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh → M.Expand uh P.η0 := by
  intro M uh eh hmax
  obtain ⟨κ0, hSκ⟩ := S_log_55a σ0sq hσ hSc hSp
  have hxD := hQ.1
  obtain ⟨D₂, m, Ch, hD₂, hmd, hβm, hm, hCh, hfill⟩ := P.design_55a K xd hd hK hQ
  have hIE := P.nlbeta_infoEps_paper_55a L K xd σ0sq h.base hF3 hσ hd hLn hD hQ A hK
  obtain ⟨η₁, hη₁⟩ := hne
  have hb := h.base
  -- thresholds of the envelope constant
  obtain ⟨Cs0, hF⟩ := P.nlbeta_field_J_53m L K xd D2ℓ σ0sq hσ hb hF3 hS hSκ hLn hK
  obtain ⟨Cs1, hA12⟩ := hb.eta0_A12_53o L K xd σ0sq hσ hLn hK
  obtain ⟨Cs2, hA3⟩ := h.eta0_A3_53o L K xd σ0sq hσ hLn hK
  obtain ⟨Cs3, hA3d⟩ := h.eta0_A3dir_53o L K xd σ0sq hσ hLn hK
  obtain ⟨R, BH, hN⟩ := hb.quNearF_52m
  have hN2 := hb.quNearF2log_52m
  set Cs := max (max Cs0 (max Cs1 (max Cs2 Cs3))) (max (CsN R (C + Real.log 2) BH) 1)
  have hCa : max Cs0 (max Cs1 (max Cs2 Cs3)) ≤ Cs := le_max_left _ _
  have hCsN : max (CsN R (C + Real.log 2) BH) 1 ≤ Cs := le_max_right _ _
  have hC0 : Cs0 ≤ Cs := (le_max_left _ _).trans hCa
  have hC1 : Cs1 ≤ Cs := ((le_max_left _ _).trans (le_max_right _ _)).trans hCa
  have hC2 : Cs2 ≤ Cs := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hCa
  have hC3 : Cs3 ≤ Cs := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hCa
  set κ : ℝ := κ0 + 1
  have hκ : κ0 < κ := by simp only [κ]; linarith
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  have hκp : 0 < κ := lt_of_le_of_lt hκ0 hκ
  set A0 := A
  set wN : ℝ → ℝ := fun _ => 0
  set Cn : ℝ := 0
  have hwN : ∀ t, 0 ≤ wN t := fun _ => le_rfl
  have hCn : 0 ≤ Cn := le_rfl
  set At := ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
        σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
          (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d) with hAt
  set hc := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).isCovModel At
  set MG := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn with hMG
  set U := P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S
  -- the field bound (ID1), `hdiff`, the far bound
  obtain ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩ := hF Cs κ hC0 hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm hm hCh
    hfill
  obtain ⟨Cd, hdiff⟩ := h.toH_53o.hdiff_53m L K xd σ0sq hσ hd hD hxD hLn hK S κ Cs A0 wN Cn
  have hfar := nlbeta_FarH_54b L K xd σ0sq hσ h hd hLn hK hS hSκ hD₂ hCh hfill κ Cs A0 wN Cn
  -- rates
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨hb.γ_nonneg j, by linarith [hb.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u L K xd σ0sq hσ hd γ hγ hLn hK hIE
  have hω := P.hω_of_infoEps_52u L K σ0sq hσ xd hd γ hγ hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A0 hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  -- (KH)
  obtain ⟨cK, CK, hcK, htr⟩ := P.nlbeta_htr_rawSet_52u D2ℓ L K xd σ0sq hσ hb.sub hN hSκ hκ Cs A0 wN Cn hD hxD hK hω
    hc₁ hε hε0 hfield
  obtain ⟨c', C', hc', hkl⟩ := P.nlbeta_KH_52u D2ℓ L K xd σ0sq hσ hb.sub hN hSκ hκ0 hκ Cs A0 wN Cn hd hLn hK hβL hcK
    htr hdiff
  -- (d3) at `η₀` and the chaos/KL equicontinuity: (d3H)
  have hΔp := P.natΔ_pos L K xd σ0sq
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
    (P.natΔ L K xd σ0sq) hΔp σ0sq hσ κ Cs hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnz
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L (P.natΔ L K xd σ0sq) hLt hβL
  obtain ⟨ρ', hρ', hΘρ'⟩ := Metric.isOpen_iff.1 hb.isOpen' P.ϑ0 hb.ϑ0_mem_52m
  have hLM := P.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) hΔp
    σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 hwm (fun n => le_max_right _ _) hκp hCsN hρ' hΘρ' hΔ0 hβL
    hbΔ hbt hint4 hL2 hL4
  have hR := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) hΔp σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hwm hint2 hint4
  obtain ⟨Cη, RH', hNS⟩ := hb.nuis
  have hη0' : P.η0 ∈ H' := hNS.sub hb.η0mem
  have hbase := P.nlbeta_d3_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) hΔp σ0sq hσ κ Cs
    A0 wN Cn hb.isOpen' hb.ϑ0_mem_52m (fun θ hθ ω a => hb.D2 θ hθ P.η0 hη0' ω a)
    (fun ω a => hb.D2cont P.η0 hη0' ω a) hΔ0 hβL hLM hR
  obtain ⟨h1, h2⟩ := hA12 Cs κ hC1 hκp A0 hd hD hxD hIE
  have h3 := hA3 Cs κ hC2 hκp A0 hd hD hxD hIE
  have h3d := hA3d Cs κ hC3 hκp A0 hd hD hxD hIE
  have hV := fun T t ε ht hε => h.chaosEqui_53o L K xd (P.natΔ L K xd σ0sq) hΔp σ0sq hσ At
    hD hxD hκ0 hκ hΔ0 hβL hLt h1 h2 h3 T t ε ht hε
  have hKe := h.KEqui_53o L K xd (P.natΔ L K xd σ0sq) hΔp σ0sq hσ At hD hxD hκ0 hκ hΔ0 hβL hLt h1 h3d
  have hpt := P.nuisRem_pt_53v D2ℓ L K xd σ0sq hσ hb hLn hK hIE At hd hD hxD
  have hX := CovData.isCovExper_toExper hc.cov
  have hd3 := GaussianLean.Skeleton.LK.unifQuadApproxOn_of_base_nuisRem hc.cov.toExper hbase
    (contrNuisRem_of_pt_equi hb.Hcpt hpt fun T t ε ht hε =>
      covNuisRemEqui_of_chaos_kl hX (H := H) hb.η0mem subset_rfl hV hKe T t ε ht hε)
  -- (ChH)
  have hUsub : ∀ n, U n ⊆ P.noisyRawU_52m L (P.natΔ L K xd σ0sq) σ0sq κ0 Θ n := fun n =>
    P.noisyRawSet_sub_52m L (P.natΔ L K xd σ0sq) σ0sq hσ hSκ n
  have hsig := h.sigTailData_of_eta0_53o L K xd (P.natΔ L K xd σ0sq) hΔp σ0sq hσ At
    hD hxD hκ0 hκ hΔ0 hβL hLt hUsub h1 h2 h3
  -- balls in the near region
  have hΘn : Θ ∈ 𝓝 P.ϑ0 := mem_interior_iff_mem_nhds.1 hb.mem_int
  have hUb : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (q + 1)) T ⊆
      P2near MG (Fin.castSucc P.iβ) L 2 U n := by
    intro T
    set T' := max T 0 + 1 with hT'
    have hT'0 : 0 < T' := by positivity
    have hΔL' : Tendsto (fun n => |P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n|) atTop (𝓝 0) := by
      simpa using hβL.abs
    have hev := hΔL'.eventually (gt_mem_nhds (show (0 : ℝ) < 2 / T' by positivity))
    filter_upwards [P.noisyRawSet_balls_52m L (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hΘn hS hΔ0
      hβL T, hev, hLt.eventually_gt_atTop 0] with n h1 h2 h3 u hu
    refine ⟨h1 hu, ?_⟩
    have hu' : |u (Fin.castSucc P.iβ)| ≤ T' := by
      have := PiLp.norm_apply_le u (Fin.castSucc P.iβ)
      rw [Real.norm_eq_abs] at this
      have := mem_closedBall_zero_iff.1 hu
      linarith [le_max_left T 0]
    have hΔpos : 0 < P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) := P.natΔ_pos L K xd σ0sq n _
    show |P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| < 2 / L n
    rw [abs_mul, lt_div_iff₀ h3, abs_of_pos hΔpos]
    rw [abs_mul, abs_of_pos h3, abs_of_pos hΔpos] at h2
    calc P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * |u (Fin.castSucc P.iβ)| * L n
        ≤ P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * T' * L n := by gcongr
      _ = (P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n) * T' := by ring
      _ < 2 / T' * T' := mul_lt_mul_of_pos_right h2 hT'0
      _ = 2 := by field_simp
  have hEigB : GaussianLean.Skeleton.LK.EigBdd (fun n => MG.Γn n MG.η0) :=
    MLEJets.MeanE.eigBdd_of_euclid hcE ((hEig At).mono fun n hn u => hn u)
  -- contiguity at `η₁`
  obtain ⟨-, -, hcon, -⟩ := P.nlbeta_stab_eta_nat_ev_52u D2ℓ L K xd σ0sq hσ hb hLn hK At hd hD hxD one_pos
    hΔj hβL hω (hH₁ hη₁)
  exact expand_sub_cov_55a (M := MG) hc (Fin.castSucc P.iβ) L U hH₁ hη₁ hcon.1 hfar hUb hEigB hd3 hc' hkl
    (fun hc' _ hε' => farChaos_of_tailHSBody (R53f.tailHSBody_of_sigData_53f hsig) hc' hε') uh eh hmax

/-- **`prop:nlbeta`(c), joint maximum likelihood over `Θ × H × S`, general family** (`H₁ = H`), `ass:infoeps`
derived. -/
theorem nlbeta_c_jointH_paper_55a (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K xd)
    (A : P2Atoms (q + 1) r K) :
    let M := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H uh eh → M.Expand uh P.η0 :=
  P.nlbeta_c_sub_55a L K xd σ0sq hσ h hF3 hSc hSp hS hLn hK hd hD hQ A subset_rfl ⟨_, h.base.η0mem⟩

/-- **`prop:nlbeta`(c), maximum likelihood over `Θ × {η*} × S`, general family** (`H₁ = {η*}`, any `η* ∈ H`, not
necessarily the truth), `ass:infoeps` derived. -/
theorem nlbeta_c_star_paper_55a (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K xd)
    (A : P2Atoms (q + 1) r K) {ηs : P2Vec r} (hηs : ηs ∈ H) :
    let M := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {ηs} uh eh → M.Expand uh P.η0 :=
  P.nlbeta_c_sub_55a L K xd σ0sq hσ h hF3 hSc hSp hS hLn hK hd hD hQ A (singleton_subset_iff.2 hηs)
    (singleton_nonempty _)

set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(c), nuisance known (`H₁ = {η₀}`), general family, `ass:infoeps` derived**: from the package
`NlBetaAss_52m` and `QuNearF3w` only (the bounds in the nuisance away from `ϑ₀` are not needed). -/
theorem nlbeta_c_paper_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K xd)
    (A : P2Atoms (q + 1) r K) :
    let M := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  intro M uh eh hmax
  obtain ⟨κ0, hSκ⟩ := S_log_55a σ0sq hσ hSc hSp
  obtain ⟨D₂, m, Ch, hD₂, hmd, hβm, hm, hCh, hfill⟩ := P.design_55a K xd hd hK hQ
  have hIE := P.nlbeta_infoEps_paper_55a L K xd σ0sq h hF3 hσ hd hLn hD hQ A hK
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_paper_J_53h L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  exact hmain Cs0 (κ0 + 1) le_rfl (by linarith) A (fun _ => 0) 0 (fun _ => le_rfl) le_rfl hd hD hQ.1 hIE
    (MLEJets.NlBetaW.trivDesign _ (fun _ _ => 0)) hD₂ m hmd hβm hm hCh hfill trivial (Or.inl trivial) uh eh hmax

end NlBetaFamily

end MLEJets.NlBeta
