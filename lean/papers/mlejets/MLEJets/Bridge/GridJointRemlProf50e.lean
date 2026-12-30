import MLEJets.Bridge.GridProfFar50e
import AsymptoticStats.ContigLowerTight
import GaussianLean.Densities.Likelihood

/-!
# `thm:jointbeta` for REML and profile ML on grids: maximisation jointly over `Uₙ × H₁`

The REML and profile counterparts of `P3_thm_jointbeta_lan_dN` (`ComposePart3FarLinkNH`): the criterion is
maximised jointly over `Uₙ × H₁`, `H₁ ⊆ H` closed, the comparison point `η₁ ∈ H₁` (the parenthesis of the proof of
`thm:jointbeta`: contiguity at the comparison point).

* `lowerTight_lreml_of_contig` (Le Cam's first lemma for the contrasts): `P₀ ◁ P_{η₁}` for the contrast laws makes
  `Lremlₙ(0,η₁)` lower tight under `P₀`.
* `lowerTight_of_sub_le`: lower tightness passes to `Y ≥ X - C` eventually.
* `dpr_bdd_of_allHyp`: under `AllHyp` (with small envelopes) `Dpr` is bounded on `Uₙ × H₁` for large `n`.
* **`P3_thm_jointbeta_reml_lan_dN`**: every exact REML maximiser over `Uₙ × H₁` expands and is `⇒ N(0,Γ⁻¹)`.
* **`P3_thm_jointbeta_prof_lan_dN`**: the same for the profile criterion.

All general. No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton GaussianLean.Density
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section LowerTight

variable {q r : ℕ}

/-- **Le Cam's first lemma for the REML criterion**: if the contrast laws satisfy `P₀ ◁ P_{η₁}`, then
`Lremlₙ(0,η₁)` is lower tight under `P₀`. -/
theorem lowerTight_lreml_of_contig {M : P3Model q r} {C : CovData M.N q (P3Vec r)} {k : ℕ → ℕ}
    {A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ} {hA : ∀ n, Function.Injective (A n).mulVec}
    (hCv : P3CovLik M C) (hLreml : P3RemlPath M C A hA) {η₁ : P3Vec r}
    (hcontig : AsymptoticStats.Contig (fun n => multivariateGaussian 0 ((contrCov C A hA).Sig n 0 η₁))
      (fun n => multivariateGaussian 0 ((contrCov C A hA).Sig n 0 M.η0))) :
    P3LowerTight (M.QM M.η0) (fun n ω => M.Lreml n 0 η₁ ω) := by
  set CA := contrCov C A hA with hCA
  rw [← hCv.η₀_eq] at hcontig
  have hm : ∀ n, Measurable (fun x : Fin (M.N n) → ℝ => AsymptoticStats.matCLM (A n)ᵀ (WithLp.toLp 2 x)) :=
    fun n => by fun_prop
  have hlaw : ∀ n, (M.QM M.η0).map (fun ω => AsymptoticStats.matCLM (A n)ᵀ (WithLp.toLp 2 (M.data n ω))) =
      multivariateGaussian 0 (CA.Sig n 0 C.η₀) := by
    intro n
    have e1 : (fun ω => AsymptoticStats.matCLM (A n)ᵀ (WithLp.toLp 2 (M.data n ω))) =
        (fun x : Fin (M.N n) → ℝ => AsymptoticStats.matCLM (A n)ᵀ (WithLp.toLp 2 x)) ∘ M.data n := rfl
    rw [e1, ← AEMeasurable.map_map_of_aemeasurable (hm n).aemeasurable (hCv.data_meas n), M.Q_data n M.η0,
      hCv.law n, Measure.map_map (hm n) (by fun_prop)]
    have e2 : (fun x : Fin (M.N n) → ℝ => AsymptoticStats.matCLM (A n)ᵀ (WithLp.toLp 2 x)) ∘ WithLp.ofLp =
        AsymptoticStats.matCLM (A n)ᵀ := by funext x; simp
    rw [e2, AsymptoticStats.map_multivariateGaussian_rect _ _ (C.Sig_pd n 0 C.η₀).posSemidef, map_zero,
      transpose_transpose]
    rfl
  set X : ∀ n, EuclideanSpace ℝ (Fin (k n)) → ℝ := fun n y => CA.logLik n 0 η₁ y with hXdef
  have hX : ∀ n, Measurable (X n) := fun n =>
    Real.measurable_log.comp ((measurable_mvGaussianPDFReal _).div (measurable_mvGaussianPDFReal _))
  have hν : ∀ ε > 0, ∃ K : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (CA.Sig n 0 η₁) {y | X n y < -K} ≤ ENNReal.ofReal ε := by
    intro ε hε
    refine ⟨-Real.log ε, Eventually.of_forall fun n => ?_⟩
    rw [multivariateGaussian_eq_withDensity_ratio (CA.Sig_pd n 0 CA.η₀) (CA.Sig_pd n 0 η₁)]
    refine (AsymptoticStats.withDensity_lt_neg_le_exp _ (hX n) _ fun y _ => le_of_eq ?_).trans_eq ?_
    · congr 1
      simp only [hXdef, CovData.logLik]
      rw [Real.exp_log (div_pos (mvGaussianPDFReal_pos (CA.Sig_pd n 0 η₁) _)
        (mvGaussianPDFReal_pos (CA.Sig_pd n 0 CA.η₀) _))]
    · rw [neg_neg, Real.exp_log hε]
  have hμ := AsymptoticStats.lowerTight_of_contig (fun n => multivariateGaussian 0 (CA.Sig n 0 C.η₀))
    (fun n => multivariateGaussian 0 (CA.Sig n 0 η₁)) X hX (fun B _ h => hcontig B h) hν
  intro ε hε
  obtain ⟨K, hK⟩ := hμ ε hε
  refine ⟨K, hK.mono fun n hn => ?_⟩
  have hs : MeasurableSet {y | X n y < -K} := measurableSet_lt (hX n) measurable_const
  calc M.QM M.η0 {ω | M.Lreml n 0 η₁ ω < -K}
      = (M.QM M.η0).map (fun ω => AsymptoticStats.matCLM (A n)ᵀ (WithLp.toLp 2 (M.data n ω)))
          {y | X n y < -K} := by
        have hzm : AEMeasurable (fun ω => AsymptoticStats.matCLM (A n)ᵀ (WithLp.toLp 2 (M.data n ω)))
            (M.QM M.η0) := (hm n).comp_aemeasurable (hCv.data_meas n)
        rw [Measure.map_apply_of_aemeasurable hzm hs]
        congr 1
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, hLreml n 0 η₁ ω, hXdef, WithLp.ofLp_zero]
        exact Iff.rfl
    _ = _ := by rw [hlaw n]
    _ ≤ _ := hn

/-- Lower tightness passes to `Y ≥ X - C` (eventually, pointwise). -/
lemma lowerTight_of_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℕ → Ω → ℝ}
    (hX : P3LowerTight μ X) {Cd : ℝ} (hY : ∀ᶠ n in atTop, ∀ ω, X n ω - Cd ≤ Y n ω) : P3LowerTight μ Y := by
  intro ε hε
  obtain ⟨K, hK⟩ := hX ε hε
  refine ⟨K + Cd, ?_⟩
  filter_upwards [hK, hY] with n hn hYn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [hYn ω]

end LowerTight

section DprBdd

open Real GaussianLean.L2Compression

variable {q r : ℕ} {X : Type*} [MeasurableSpace X] {M : P3Model q r}
  {R : L2Rep q (P3Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}

/-- **`Dpr` is bounded on `Uₙ × H₁` for large `n`** under `AllHyp` with uniformly small envelopes
(`dAdm_Dpr_ev_l2`, as in `P3_prof_expand_l2_H`). -/
theorem dpr_bdd_of_allHyp {r₀ : ℕ} (D : MLEJets.MeanE.MeanData M.N q (P3Vec r) r₀)
    (hM : P3RepMatchesL2 M nobs D.C R V) (hA : P3AllMatchesL2 M D.C R) (hR : P3RegMatchesL2 M R)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, R.M n a x ≤ ε)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1) :
    ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H1, |D.Dpr n u.ofLp η| ≤ Cd := by
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, -, -, h5, hE, hN, -, -⟩ := id hAll
  obtain ⟨w, C₀, d', Lη, h5', hw, hreg, hbdd, hN1, hE', hC1, hmix, hder⟩ := hR.reg calU H h5 hE hN
  have hspec : R.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  have hU : ∀ᶠ n in atTop, (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n ⊆
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n}) n :=
    hP.U_cubes.mono fun n hn u hu => hn (subset_p3CubeHull (U n) hu)
  obtain ⟨D', hD', hDev⟩ := D.dAdm_Dpr_ev_l2 hM.whitens hM.η₀_eq hc₁ hspec hE' hbdd hMenv
    (ball_toLp_preimage hP.calU_ball) hU
  obtain ⟨Cd, hCd⟩ := hD'.1
  refine ⟨Cd, hDev.mono fun n hn u hu η hη => ?_⟩
  rw [← hn]
  exact hCd n u.ofLp (by simpa using hu) η (hP.H1_sub hη)

end DprBdd

section Joint

open P3Model P3Grid

variable {q r d : ℕ} {M : P3Model q r} {iβ : Fin q} {Lh : ℕ → ℝ} {h : ℕ → ℝ}
  {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}
  {Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)} {Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs : ℝ}
  {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`thm:jointbeta` for REML on grids** (REML counterpart of `P3_thm_jointbeta_lan_dN`, `L²` route): the near-region
inputs with the nuisance set `H` (`HypP calU U H H`, `HypGlobalVerif … H`, `H = {η₀}` or `AssH H ∧ AssH2`), the `L²`
links and `L2RemlSide`, contrasts with the REML path, the REML far bound on `P3far M iβ Lh 1 U H`
(`P3GridFarLinkN.farBound_reml`), `H₁ ⊆ H` closed, and contiguity of the contrast laws at the comparison point
`η₁ ∈ H₁`. Every exact maximiser of the REML criterion over `Uₙ × H₁` satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and, when
measurable, `ûₙ ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_jointbeta_reml_lan_dN (hcA : P3IsCovAt M Sig dSig) {C : CovData M.N q (P3Vec r)}
    (hCv : P3CovLik M C) (nobs : ℕ → ℝ) {X : Type*} [MeasurableSpace X] {R : L2Rep q (P3Vec r) M.N X}
    {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    (hM : P3RepMatchesL2 M nobs C R V) (hA : P3AllMatchesL2 M C R) (hR : P3RegMatchesL2 M R) (hS : L2RemlSide R)
    {k : ℕ → ℕ} {r₀ : ℕ} (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hAinj : ∀ n, Function.Injective (Ac n).mulVec) (hk : ∀ n, k n + r₀ = M.N n)
    (hLreml : P3RemlPath M C Ac hAinj)
    (G : P3Grid M) (U calU : ℕ → Set (P3Vec q)) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hL : M.Local nobs) (hF5 : M.HypF5)
    (hclt : TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ))
    (H H1 : Set (P3Vec r)) (η₁ : P3Vec r)
    (hP : M.HypP calU U H H)
    (hglob : G.HypGlobalVerif nobs (P3near M iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * 1) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh 1 U))
    (hspec : P3PcKSpec G Sig (P3near M iβ Lh 1 U))
    (hfarR : P3FarBoundLik M M.Lreml (P3far M iβ Lh 1 U H))
    (hAu : G.AssABunif) (hKiii : G.AssKiii)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hη₁ : η₁ ∈ H1)
    (hcontig : AsymptoticStats.Contig (fun n => multivariateGaussian 0 ((contrCov C Ac hAinj).Sig n 0 η₁))
      (fun n => multivariateGaussian 0 ((contrCov C Ac hAinj).Sig n 0 M.η0))) :
    ∀ uh eh, M.IsMax M.Lreml U H1 uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  intro uh eh hmax
  have hall := allHyp_near_one hcA LN LK nobs hP hL hF5 hglob hsymb hCs henv hraw hlow hspec hAu hKiii
    hH hH1 hcl ⟨η₁, hη₁⟩
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P3near M iβ Lh 1 U n → ∀ η ∈ H1, (u, η) ∈ P3far M iβ Lh 1 U H n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hH1 hη⟩
    by_contra hc'
    exact hnu ⟨hu, lt_of_not_ge hc'⟩
  have h0' : ∀ᶠ n in atTop, (0 : P3Vec q) ∈ U n := by
    filter_upwards [hall.1.U_ball 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := max_in_near_lik M hcov h0' hη₁ hfarR (lowerTight_lreml_of_contig hCv hLreml hcontig)
    (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P3near M iβ Lh 1 U n ⊆ U n := fun n u hu => hu.1
  have hm := M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin
  have hop := remlOpCond_of_l2 hM.whitens hM.η₀_eq hM.deriv hS.loc hS.reg hS.Mm
  have hΓA : ∀ i j, Tendsto (fun n => MLEJets.RemlFin.contrInfo C Ac n C.η₀ i j - M.Γn n M.η0 i j)
      atTop (𝓝 0) := fun i j =>
    (MLEJets.RemlFin.contrInfo_sub_tendsto C hAinj hk hop i j).congr fun n => by rw [hCv.Γ_eq n]
  obtain ⟨hd3A, hZA, hrateA⟩ := p3Reml_inputs_l2 hCv hM hA hR hS Ac hAinj hk hLreml hall hη₁ hcontig hm
  obtain ⟨c, K, hc0, hev, -⟩ := hall.2.2.2.2.1
  have hexp : M.Expand uh M.η0 := MLEJets.MeanE.expand_euclid (M.QM M.η0) M.η0 hall.1.U_ball hm hd3A hZA hrateA
    (Eventually.of_forall fun n => MLEJets.RemlFin.contrInfo_isSymm C Ac n C.η₀)
    (MLEJets.MeanE.eigBdd_of_euclid hc0 hev) hΓA (hCv.convP_remlScore_sub hAinj hk hop)
  exact ⟨hexp, fun hm' => M.asN_of_expand hexp hclt hΓn hΓ hm'⟩

/-- **`thm:jointbeta` for the profile likelihood on grids** (profile counterpart of `P3_thm_jointbeta_lan_dN`):
hypotheses of `P3_thm_jointbeta_reml_lan_dN` for regressors/contrasts `D` over the model's covariance data, envelopes
uniformly small, and the profile far bound on `P3far M iβ Lh 1 U H` (`P3GridFarLinkN.farBound_prof`). Every exact
maximiser of the profile criterion over `Uₙ × H₁` satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable,
`ûₙ ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_jointbeta_prof_lan_dN (hcA : P3IsCovAt M Sig dSig) {r₀ : ℕ}
    (D : MLEJets.MeanE.MeanData M.N q (P3Vec r) r₀) (hCv : P3CovLik M D.C) (nobs : ℕ → ℝ) {X : Type*}
    [MeasurableSpace X] {R : L2Rep q (P3Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    (hM : P3RepMatchesL2 M nobs D.C R V) (hA : P3AllMatchesL2 M D.C R) (hR : P3RegMatchesL2 M R)
    (hS : L2RemlSide R) (hLreml : P3RemlPath M D.C D.A D.A_inj)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, R.M n a x ≤ ε)
    (G : P3Grid M) (U calU : ℕ → Set (P3Vec q)) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hL : M.Local nobs) (hF5 : M.HypF5)
    (hclt : TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ))
    (H H1 : Set (P3Vec r)) (η₁ : P3Vec r)
    (hP : M.HypP calU U H H)
    (hglob : G.HypGlobalVerif nobs (P3near M iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * 1) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh 1 U))
    (hspec : P3PcKSpec G Sig (P3near M iβ Lh 1 U))
    (hfarP : P3FarBoundLik M (p3Lpr D) (P3far M iβ Lh 1 U H))
    (hAu : G.AssABunif) (hKiii : G.AssKiii)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hη₁ : η₁ ∈ H1)
    (hcontig : AsymptoticStats.Contig (fun n => multivariateGaussian 0 ((contrCov D.C D.A D.A_inj).Sig n 0 η₁))
      (fun n => multivariateGaussian 0 ((contrCov D.C D.A D.A_inj).Sig n 0 M.η0))) :
    ∀ uh eh, M.IsMax (p3Lpr D) U H1 uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  intro uh eh hmax
  have hall := allHyp_near_one hcA LN LK nobs hP hL hF5 hglob hsymb hCs henv hraw hlow hspec hAu hKiii
    hH hH1 hcl ⟨η₁, hη₁⟩
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P3near M iβ Lh 1 U n → ∀ η ∈ H1, (u, η) ∈ P3far M iβ Lh 1 U H n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hH1 hη⟩
    by_contra hc'
    exact hnu ⟨hu, lt_of_not_ge hc'⟩
  have h0' : ∀ᶠ n in atTop, (0 : P3Vec q) ∈ U n := by
    filter_upwards [hall.1.U_ball 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have h0n : ∀ᶠ n in atTop, (0 : P3Vec q) ∈ P3near M iβ Lh 1 U n := by
    filter_upwards [hall.1.U_ball 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  obtain ⟨Cd, hCd⟩ := dpr_bdd_of_allHyp D hM hA hR hMenv hall
  have hlt : P3LowerTight (M.QM M.η0) (fun n ω => p3Lpr D n 0 η₁ ω) := by
    refine lowerTight_of_sub_le (lowerTight_lreml_of_contig hCv hLreml hcontig) (Cd := Cd) ?_
    filter_upwards [hCd, h0n] with n hn h0 ω
    rw [p3Lpr_eq D hLreml]
    have := (abs_le.1 (hn 0 h0 η₁ hη₁)).1
    linarith
  have hin := max_in_near_lik M hcov h0' hη₁ hfarP hlt (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P3near M iβ Lh 1 U n ⊆ U n := fun n u hu => hu.1
  have hm := M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin
  have hexp : M.Expand uh M.η0 := P3_prof_expand_l2_H_asMax D hCv hM hA hR hS hLreml hMenv hall hη₁
    (by rw [hCv.η₀_eq]; exact hcontig) uh eh hm
  exact ⟨hexp, fun hm' => M.asN_of_expand hexp hclt hΓn hΓ hm'⟩

end Joint

end MLEJets.Bridge
