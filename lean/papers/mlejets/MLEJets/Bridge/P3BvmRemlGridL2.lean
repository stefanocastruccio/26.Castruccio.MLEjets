import MLEJets.Bridge.P3BvmGridL2

/-!
# Part 3, `thm:bvm` / `prop:bvm` for the restricted likelihood on grids (known smoothness, no noise), `L²` route

`supp_core/remlbvm.tex`, `thm:bvm`: "The same holds with an unknown mean, for the restricted likelihood or a flat
prior on `ξ`"; `prop:bvm`: "The same holds for the posterior based on the restricted likelihood, which is also the
marginal posterior under a flat prior on the mean coefficients". The posterior built from the REML criterion
`Lᴬₙ(u,η) = log(φ_{AᵀΣₙ(u,η)A}/φ_{AᵀΣₙ(0,η₀)A})(Aᵀy)` is asymptotically `N(Γₙ⁻¹Zₙ(η₀),Γₙ⁻¹)`, with `Zₙ`, `Γₙ` the
score and information of the model with known mean.

* `P3_reml_bvm_l2` (generic, `L²` route): `BvMLik` on the product space for the REML criterion of `P3Atoms`, centred
  at the full-data `Zₙ(η₀)`, `Γₙ(η₀)`: (d3) of the contrast experiment (`lkSupMatWithin_l2` on the compressed
  representation) transported along `y ↦ Aᵀy` (`UnifQuadApproxOn.comp_of_map`) and recentred (`lem:remlfin`:
  `Zᴬ - Z = o_P(1)`, `Γᴬ - Γ → 0`); (d2) and the nuisance bound of the contrast experiment (KL lower bound
  `klM_lower_of_l2`, `lkTailHS_l2`, `|𝒦ᴬₙ(0,η)| ≤ K` by `klM_zero_abs_le_of_l2`) transported by
  `Measure.le_map_apply`; `Zₙ = O_P(1)` from the law of the data.
* `P3FoldModelAB.P3_thm_bvm_reml_of_NJHg`, `P3FoldModelABH.P3_thm_bvm_reml_H`: on the grid model (hypotheses of
  `P3_thm_reml_of_NJHg`), the REML criterion unchanged by a mean `Xₙξ` and `BvMLik` for it on `Uₙ × H₁`.
* **`MaternGrid.MaternParams.matern_grid_bvm_reml`**: on the concrete Matérn grid model, `1 ≤ d ≤ 3`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Skeleton.LK
open AsymptoticStats (matCLM UnifQuadApproxOn)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section Generic

variable {k : ℕ → ℕ} {X : Type*} [MeasurableSpace X] {M : P3Model q r}
  {C : CovData M.N q (P3Vec r)} {R : L2Rep q (P3Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {nobs : ℕ → ℝ}

/-- **`thm:lk-main`(f) for the restricted likelihood, Part 3, `L²` route**: under `AllHyp` on `Uₙ × H₁` and the
hypotheses of `p3Reml_inputs_l2` (without the contiguity), the posterior built from the REML criterion `M.Lreml`
(prior density on `Uₙ`, nuisance prior on `H₁`) satisfies `BvMLik` under `P₀`, centred at the known-mean score
`Zₙ(η₀)` and information `Γₙ(η₀)`. -/
theorem P3_reml_bvm_l2 (hCv : P3CovLik M C) (hM : P3RepMatchesL2 M nobs C R V) (hA : P3AllMatchesL2 M C R)
    (hR : P3RegMatchesL2 M R) (hS : L2RemlSide R)
    {r₀ : ℕ} (A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ) (hAinj : ∀ n, Function.Injective (A n).mulVec)
    (hk : ∀ n, k n + r₀ = M.N n) (hLreml : P3RemlPath M C A hAinj)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1) :
    BvMLik (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n u η ω => M.Lreml n (WithLp.toLp 2 u) η ω)
      (fun n ω => (M.Z n M.η0 ω).ofLp) (fun n => M.Γn n M.η0)
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) H1 := by
  set CA := contrCov C A hAinj with hCA
  have hop := remlOpCond_of_l2 hM.whitens hM.η₀_eq hM.deriv hS.loc hS.reg hS.Mm
  obtain ⟨c, K, hc0, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc0 hev
  have hΓA : ∀ i j, Tendsto (fun n => MLEJets.RemlFin.contrInfo C A n C.η₀ i j - M.Γn n M.η0 i j)
      atTop (𝓝 0) := fun i j =>
    (MLEJets.RemlFin.contrInfo_sub_tendsto C hAinj hk hop i j).congr fun n => by rw [hCv.Γ_eq n]
  -- the hypotheses of the full data in `L²` form
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, h2, -, h4, h5, hE, hN, -, -⟩ := id hAll
  obtain ⟨w, C₀, d', Lη, h5', hw, hreg, hbdd, hN1, hE', hC1, hmix, hder⟩ := hR.reg calU H h5 hE hN
  have hspec : R.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  -- the compressed representation of the contrast data
  have hQ := contrQ_mul_transpose_l2 C A hAinj hM.whitens hM.η₀_eq
  set Rc := R.contr (contrQ C A hAinj V) hQ with hRc
  have hWc : Rc.WhitensCov CA.Sig (contrW C A hAinj) := L2Rep.whitens_contr C A hAinj hM.whitens hM.η₀_eq hS.intR
  have hηc : Rc.η₀ = CA.η₀ := hM.η₀_eq
  obtain ⟨Cv, hCv'⟩ := hS.chr
  have h2c : Rc.HF2 {Rc.η₀} := R.hF2_contr (hM.hf2 hP.η0_mem h2) hS.loc.2.2
    (hS.reg.2.2.mono fun n hn a => (hn a).1) hS.dm
  have h4c : Rc.HF4 := R.hF4_contr (hM.hf4 h4) hS.reg
  have h5c : Rc.HF5 C₀ d' := R.hF5_contr h5' hreg.1 hCv'
  have hspecc : Rc.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ := R.specOn_contr hS.intR hspec
  have hwc : Rc.HW w := hw
  have hregc : Rc.RegEnv w := hreg
  have hbddc : Rc.BddOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H := hbdd
  have hN1c : Rc.HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H := hN1
  have hEc : Rc.HE (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H := hE'
  have hC1c : Rc.HC1on (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H := hC1
  have hmixc : Rc.HNmixOn w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H Lη := hmix
  have hderc : Rc.RegDer (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H Lη := hder
  have hη₀ : CA.η₀ ∈ H := hM.η₀_M ▸ hP.η0_mem
  -- (d3) for the contrast experiment
  obtain ⟨r', L, H₁', Hc, s, M', c', hH₁, hs⟩ := lkSupMatWithin_l2 hWc hηc (contrCov_isDeriv C A hAinj hM.deriv) h2c
    (fun n => convex_toLp_preimage (hP.calU_convex n)) (ball_toLp_preimage hP.calU_ball) hP.H_convex
    hP.H_compact hη₀ hP.H1_sub hc₁ hspecc h4c h5c hwc hregc hbddc hN1c hEc hC1c hmixc hderc
  have hd3E := unifQuadApproxOn_of_lkSupMatCondWithin_comp CA.isCovExper_toExper _ (by simp [hCA]) hH₁ hs
  -- (K) at `η₀` for the contrast data, from (K) for the full data by `klPart_compress_ge`
  obtain ⟨cF, CF, hcF, hKF⟩ := p3LkKLMat_of_l2 nobs hM.whitens hM.η₀_eq hM.η₀_M hA calU U H H1 hAll
  have hU : ∀ᶠ n in atTop, (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n ⊆
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n}) n :=
    hP.U_cubes.mono fun n hn u hu => hn (subset_p3CubeHull (U n) hu)
  have hC0H : C.η₀ ∈ H := hη₀
  have hK' : ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n,
      c * ‖u‖ ^ 2 - CK ≤ CA.klM n u CA.η₀ := by
    refine ⟨cF, CF + r₀ * ((min c₁ 1)⁻¹ + max C₁ 1), hcF, ?_⟩
    filter_upwards [hKF, hspec, hU] with n hKn hspn hUn u hu
    have hfull := hKn (WithLp.toLp 2 u) hu C.η₀ hC0H
    have hS0 := l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u R.η₀)
    have hcmp := klPart_compress_ge (hk n) hS0 (hQ n) hc₁ fun i =>
      ⟨(hspn _ (hUn hu) _ (hM.η₀_eq ▸ hC0H) i).1, (hspn _ (hUn hu) _ (hM.η₀_eq ▸ hC0H) i).2⟩
    have e1 : C.klM n u C.η₀ = klPart (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)) := by
      rw [C.klM_eq_klPart_l2Mat hM.whitens hM.η₀_eq, ← hM.η₀_eq]; rfl
    have e2 : CA.klM n u CA.η₀ = klPart (contrQ C A hAinj V n * l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀) *
        (contrQ C A hAinj V n)ᵀ) := by
      rw [CA.klM_eq_klPart_l2Mat hWc hηc, ← hηc]
      exact congrArg klPart (R.contr_l2Mat (hS.intR n u R.η₀))
    have h2' : cF * ‖u‖ ^ 2 ≤ cF * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_toLp u) 2) hcF.le
    have hfull' : cF * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 - CF ≤ C.klM n u C.η₀ := hfull
    rw [e2]
    rw [e1] at hfull'
    linarith
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hP.H_compact.isBounded
  have hD : ∀ η ∈ H, ‖η - Rc.η₀‖ ≤ Db + ‖Rc.η₀‖ := fun η hη =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη])
  obtain ⟨cL, CL, hcL, hevL⟩ := klM_lower_of_l2 hWc hηc hU hP.H_convex (hηc ▸ hη₀) hD hc₁ hspecc hK' h5c hwc
    hregc hbddc hN1c
  -- the far-region chaos bound and the KL part at `u = 0`
  have ht := lkTailHS_l2 hWc hηc (fun n => convex_toLp_preimage (hP.calU_convex n)) (ball_toLp_preimage hP.calU_ball)
    (hP.U_cubes.mono fun n hn => (cubeHull_toLp_subset_p3 (U n)).trans fun x hx => hn hx)
    hP.H_compact hP.H_convex hη₀ hP.H1_sub hc₁ hspecc h4c h5c hwc hregc hbddc hN1c hEc hC1c
  have h0c : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n} :=
    (hP.calU_ball 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
  obtain ⟨KZ, hKZ⟩ := klM_zero_abs_le_of_l2 hWc hηc h0c hP.H_convex (hηc ▸ hη₀) hD hc₁ hspecc h5c hwc hregc
    hbddc hN1c
  -- the contrast data on `Ω`
  set y : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (k n)) := fun n ω => matCLM (A n)ᵀ (WithLp.toLp 2 (M.data n ω))
    with hy
  have hdm : ∀ n, AEMeasurable (fun ω => WithLp.toLp 2 (M.data n ω)) (M.QM M.η0) := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hCv.data_meas n)
  have hym : ∀ n, AEMeasurable (y n) (M.QM M.η0) := fun n =>
    (matCLM (A n)ᵀ).continuous.measurable.comp_aemeasurable (hdm n)
  have hlaw : ∀ n, (M.QM M.η0).map (y n) = multivariateGaussian 0 (CA.Sig n 0 CA.η₀) := fun n => by
    rw [show y n = matCLM (A n)ᵀ ∘ (fun ω => WithLp.toLp 2 (M.data n ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (matCLM (A n)ᵀ).continuous.measurable.aemeasurable (hdm n),
      hCv.map_data n, AsymptoticStats.map_multivariateGaussian_rect _ _ (C.Sig_pd n 0 C.η₀).posSemidef,
      map_zero, transpose_transpose]
    rfl
  have hLy : ∀ n u η ω, M.Lreml n (WithLp.toLp 2 u) η ω = CA.logLik n u η (y n ω) := fun n u η ω =>
    hLreml n (WithLp.toLp 2 u) η ω
  -- (d3), transported and recentred
  have hd3 : UnifQuadApproxOn (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n u η ω => M.Lreml n (WithLp.toLp 2 u) η ω - M.Lreml n 0 η ω)
      (fun n ω => (M.Z n M.η0 ω).ofLp) (fun n => M.Γn n M.η0) H1 := by
    have e : (fun n => Pb CA.toExper CA.toExper.η₀ n) = fun n => (M.QM M.η0).map (y n) :=
      funext fun n => (hlaw n).symm
    have h : UnifQuadApproxOn (fun n => (M.QM M.η0).map (y n))
        (fun n u η w => CA.logLik n u η w - CA.logLik n 0 η w) (fun n w => CA.score n CA.η₀ w)
        (fun n => CA.info n CA.η₀) H1 := by
      rw [← e]; exact hd3E
    have h' := h.comp_of_map hym
    have h'' : UnifQuadApproxOn (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n u η ω => M.Lreml n (WithLp.toLp 2 u) η ω - M.Lreml n 0 η ω)
        (fun n ω => CA.score n CA.η₀ (y n ω)) (fun n => CA.info n CA.η₀) H1 := by
      have e2 : (fun n u η ω => M.Lreml n (WithLp.toLp 2 u) η ω - M.Lreml n 0 η ω) =
          fun n u η ω => CA.logLik n u η (y n ω) - CA.logLik n 0 η (y n ω) := by
        funext n u η ω
        rw [hLy n u η ω, show (0 : P3Vec q) = WithLp.toLp 2 (0 : Fin q → ℝ) from rfl, hLy n 0 η ω]
      rw [e2]; exact h'
    refine h''.recenter ?_ hΓA
    exact hCv.convP_remlScore_sub hAinj hk hop
  -- (d2) for the contrast experiment on `Uₙ × H₁`, transported
  have hkl1 : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n,
      ∀ η ∈ H1, c * ‖u‖ ^ 2 - C₀ ≤ CA.klM n u η :=
    ⟨cL, CL, hcL, hevL.mono fun n hn u hu η hη => hn u hu η (hP.H1_sub hη)⟩
  have hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop, M.QM M.η0
      {ω | ¬ ∀ u ∈ (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n, T₀ ≤ ‖u‖ → ∀ η ∈ H1,
        M.Lreml n (WithLp.toLp 2 u) η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε := by
    obtain ⟨c', hc', h⟩ := MLEJets.MeanE.CovDataTail.d2_of_kl_tailHSBody CA hkl1 ht
    refine ⟨c', hc', fun ε hε => ?_⟩
    obtain ⟨T₀, hT⟩ := h ε hε
    refine ⟨T₀, hT.mono fun n hn => le_trans ?_ hn⟩
    rw [← hlaw n]
    refine le_trans (measure_mono fun ω hω => ?_) (Measure.le_map_apply (hym n) _)
    simp only [mem_ofPred_eq, mem_preimage] at hω ⊢
    exact fun hall => hω fun u hu hT η hη => by rw [hLy]; exact hall u hu hT η hη
  -- the nuisance bound, transported
  have hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M₀ : ℝ, ∀ᶠ n in atTop,
      M.QM M.η0 {ω | ∃ η ∈ H1, M₀ < |M.Lreml n (WithLp.toLp 2 0) η ω|} ≤ ε := by
    have hU0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n :=
      (hP.U_ball 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
    have h := MLEJets.MeanE.CovDataTail.nuisBdd_of_tailHSBody CA ht hU0
      ⟨KZ, hKZ.mono fun n hn η hη => hn η (hP.H1_sub hη)⟩
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := h ε hε
    refine ⟨M₀, hM₀.mono fun n hn => le_trans ?_ hn⟩
    rw [← hlaw n]
    refine le_trans (measure_mono fun ω hω => ?_) (Measure.le_map_apply (hym n) _)
    simp only [mem_ofPred_eq, mem_preimage] at hω ⊢
    obtain ⟨η, hη, h'⟩ := hω
    exact ⟨η, hη, by rw [hLy] at h'; exact h'⟩
  -- eigenvalues, symmetry, `Zₙ = O_P(1)`
  obtain ⟨cΓ, CΓ, hcΓ, hΓev⟩ := hEig
  have hX := C.isCovExper_toExper
  have hsymm : ∀ᶠ n in atTop, (M.Γn n M.η0).IsSymm := Eventually.of_forall fun n => by
    rw [hCv.Γ_eq n, show C.info n C.η₀ = C.toExper.Γ n C.toExper.η₀ from rfl,
      show C.toExper.Γ n C.toExper.η₀ = _ from hX.isGaussianExper.Γ_eq n]
    exact AsymptoticStats.gInfo_transpose _ n
  have hZC := bddP_score_of_cov_p23 hX (K := CΓ) (hΓev.mono fun n hn x => by
    have h : quad (M.Γn n M.η0) x ≤ CΓ * (x ⬝ᵥ x) := (hn x).2
    rw [hCv.Γ_eq n] at h
    exact h)
  have hZ : AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => ‖(M.Z n M.η0 ω).ofLp‖) := by
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := hZC ε hε
    refine ⟨M₀, hM₀.mono fun n hn => le_trans ?_ hn⟩
    have hle := measure_le_map_of_ae (hdm n) (s := {ω | M₀ < |‖(M.Z n M.η0 ω).ofLp‖|})
      (A := {w | M₀ < |‖C.toExper.Z n C.toExper.η₀ w‖|}) ((hCv.Z_eq n).mono fun ω hω h => by
        simp only [mem_ofPred_eq] at h ⊢
        show M₀ < |‖C.score n C.η₀ (WithLp.toLp 2 (M.data n ω))‖|
        rw [← hω]; exact h)
    rw [hCv.map_data n] at hle
    exact hle
  exact bvmLik_of_parts hd3 hd2 hnuis hcΓ hsymm hΓev hZ

end Generic

namespace P3FoldModelAB

open P3FoldModelAB (InBox)

variable {M : P3FoldModelAB q r d} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`thm:bvm` for the restricted likelihood on grids with a nuisance, model of `P3AssNJHg`**: the hypotheses of
`P3_thm_reml_of_NJHg`. The REML criterion is unchanged by a mean `Xₙξ`, and for `H₁ ⊆ H` closed nonempty (nuisance
prior a point mass, `H₁ = {η*}`, or any probability on `H₁ = H`) the posterior built from it on the box `Uₙ` is, in
total variation in `P₀`-probability, asymptotically `N(Γₙ⁻¹Zₙ(η₀),Γₙ⁻¹)` (known-mean score and information), with
posterior mean `Γₙ⁻¹Zₙ + o_P(1)` (`BvMLik`). -/
theorem P3_thm_bvm_reml_of_NJHg (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
    (hd : 1 ≤ d) (hconv : Convex ℝ M.Θ')
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    (heven : ∀ p ∈ M.Θ', ∀ η, M.fθ p (-η) = M.fθ p η)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ')
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : P3AssNJHg M M.Uθ H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H) (hHi : (interior H).Nonempty)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A')
    (∀ n u η (y : Fin (M.N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
    BvMLik (Ω := fun _ => P.Ω) (fun _ => P.QM P.η0) (fun n u η ω => P.Lreml n (WithLp.toLp 2 u) η ω)
      (fun n ω => (P.Z n P.η0 ω).ofLp) (fun n => P.Γn n P.η0)
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ M'.boxU lo hi n}) H1 := by
  intro M' A' P
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n =>
    contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  refine ⟨fun n u η y ξ => P3Atoms.withReml_shift A _ Ac hAinj X hspan n u η y ξ, ?_⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  have hfω := fun η => hB2.hf _ M.mem0 η
  have hfω' := fun η => hB2.hf' _ M.mem0 η
  obtain ⟨hΓn0, -, -, -, -, -, -, hclt0⟩ := P3_thm_lan_paper_AB M hq hN (M'.nuisAtomsH M'.Uθ H A') hB hd hDm
    hDd hDd0 hDf hgrid hB2.Aω_nonneg hfω hfω' (heven _ M.mem0) (fun a η => P3FoldModelAB.dθ_even heven M.mem0 a η)
    (fun a η _ => hB2.hd _ M.mem0 a η) (fun a η _ => hB2.hd' _ M.mem0 a η) hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hJ' : P3AssNJHg M' M'.Uθ H H' γ' CN g gd dηfJ dηdJ := { hJ with }
  set Cs := max (max M'.CbAB 1) (M'.KN CN) with hCsdef
  have hCs : max M'.CbAB 1 ≤ Cs := le_max_left _ _
  have hCsN : M'.KN CN ≤ Cs := le_max_right _ _
  have hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := hΓn0
  have hclt : TendstoInDistribution (fun n => P.Z n P.η0) atTop id (fun _ => P.QM P.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) := hclt0
  have hLM : (M'.l2RepN Cs).LocalM :=
    l2RepN_localM (M'.l2RepEnvC_localM hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' hCs hES) hΔs
  obtain ⟨C₀, h5R⟩ := l2RepN_hF5 (M := M') hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' Cs
  obtain ⟨hL, h5, -⟩ := P3CovData.l2Local_of_localM ((M'.nuisAtomsH M'.Uθ H A').withL2Spec (M'.l2RepN Cs)) rfl
    hnoise (l2RepN_whitens _) hLM (l2RepN_reg _)
    (fun n a => (measurable_const.mul (measurable_const.mul (M'.measurable_l2Env M'.γ n a))).aestronglyMeasurable)
    h5R nobs hΓ hΓn
  have hP : P.HypP M'.calUΘ (M'.boxU lo hi) H H1 :=
    hypP_box_H (M := M') P rfl hconv hlo hhi hΘ hΔs hJ.H_compact hHv hJ.η0_memH hH1 hH1c hH1n
  have hF1 : P.HypF1 M'.calUΘ H := hypF1_l2Spec_H (M := M') hN (M'.nuisAtomsH M'.Uθ H A') _ d _ _ H
  have hF2 : P.HypF2 H := hypF2_l2AtomsH_HG (M := M') hJ' hB hCs A' hP.calU_ball hΔs
  have hE : P.HypE M'.calUΘ H := hypE_l2AtomsH_HG (M := M') hJ' hB hCs A'
  have hmem : ∀ n (u : P3Vec q), u ∈ M'.calUΘ n →
      WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp) ∈ M'.Uθ := fun n u hu => by
    show (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp), M'.η0) ∈ M'.Θ'
    rw [← M'.pt_toLp, WithLp.toLp_ofLp]; exact hu
  have hNh : P.HypN M'.calUΘ H := Eventually.of_forall fun n u hu η hη => by
    have h := nRegionH_of_mem_G hJ' (n := n) (u := u.ofLp) (hmem n u hu) hη
    exact ⟨h, h⟩
  have hK : P.HypK (M'.boxU lo hi) :=
    P3_lem_pc_K_box (M := M') (M'.l2AtomsH M'.Uθ H Cs A') { hB2 with } heven hΘ
      (fun b => ⟨(hlo b).le, (hhi b).le⟩) hDm hDd (volume_ne_zero_of_closure hDd0 hDf) hDf
      (fun n k hk => (hgrid n k).1 hk) hd hh0 hγd (withJNorm_Δ hcD hC1) hC1 hAssD
  have hbH : ∀ η ∈ H, P.baseB η := fun η hη =>
    baseB_paper (M := M') ((M'.nuisAtomsH M'.Uθ H A').withL2Spec (M'.l2RepN Cs))
      (M'.l2RepN Cs) d hB hDd hDd0 hgrid' hES (hJ.AB _ hJ.ϑ0_mem η hη) hB2.Aω_nonneg
      (hB2.hf _ (hJ.AB _ hJ.ϑ0_mem η hη)) (hB2.hf' _ (hJ.AB _ hJ.ϑ0_mem η hη))
  have hAll : P.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    ⟨hP, hF1, hF2, hL.2.1, hL.2.2.1, h5, hE, hNh, hK, hbH⟩
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ H Cs A')
  have hS := l2RepN_remlSide (M := M') hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' hΔs hLM
  exact P3_reml_bvm_l2 hc.covLik
    (l2RepN_repMatchesL2H (M := M') hLM (A'.withL2Spec (M'.l2RepN Cs)) M'.Uθ H nobs)
    (l2RepN_allMatchesL2Hg hJ' hHv hHi Cs A')
    (l2RepN_regMatchesL2Hg hJ' hHv hHi hB hCs hCsN (A'.withL2Spec (M'.l2RepN Cs)))
    hS Ac hAinj hk (fun _ _ _ _ => rfl) hAll

end P3FoldModelAB

namespace P3FoldModelABH

open P3FoldModelAB (InBox)

variable {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`thm:bvm` for the restricted likelihood on grids with a nuisance, the paper's assumptions** (those of
`P3_thm_reml_H`): `P3_thm_bvm_reml_of_NJHg` through `toAB`. -/
theorem P3_thm_bvm_reml_H (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) (hHi : (interior M.H).Nonempty)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ M.H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A')
    (∀ n u η (y : Fin (M.N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
    BvMLik (Ω := fun _ => P.Ω) (fun _ => P.QM P.η0) (fun n u η ω => P.Lreml n (WithLp.toLp 2 u) η ω)
      (fun n ω => (P.Z n P.η0 ω).ofLp) (fun n => P.Γn n P.η0)
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ M'.boxU lo hi n}) H1 := by
  have hAssD' : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.toAB.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.toAB.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2 := by
    obtain ⟨c, C, hc, hev⟩ := hAssD
    refine ⟨c, C, hc, hev.mono fun n hn u hu => ?_⟩
    rw [M.toAB_fθ (p := (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0) M.η0_mem,
      M.toAB_fθ (p := (M.ϑ0, M.η0)) M.η0_mem]
    exact hn u hu
  exact P3FoldModelAB.P3_thm_bvm_reml_of_NJHg (M := M.toAB) hq hN A (toAB_assBC2 hB) hd
    (M.toAB_convex hJ.U_convex) hDm hDd hDd0 hDf hgrid (toAB_B2 hB2) (toAB_even heven) hlo hhi
    (fun ϑ h => hΘ ϑ h) hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD' hJ.toG hHv hHi hH1 hH1c hH1n X hX Ac hspan hk

end P3FoldModelABH

namespace MaternGrid.MaternParams

variable (P : MaternParams d)

/-- **`thm:bvm`, restricted-likelihood clause (known `ν`, unknown mean `Xₙξ`, no noise), on the Matérn grid model
(`1 ≤ d ≤ 3`)**: every hypothesis of `P3_thm_bvm_reml_H` on `f` is derived. The REML criterion does not see the
mean; with the prior on `ϑ = log(C_νφ)` a density on the box bounded, continuous and positive at `ϑ₀`, and the prior
on the range a point mass at any `α* ∈ H` or any probability on `H`, the posterior built from the REML criterion is
asymptotically `N(Γₙ⁻¹Zₙ(α₀),Γₙ⁻¹)` in total variation in `P₀`-probability, with posterior mean
`Γₙ⁻¹Zₙ + o_P(1)`. Kept: the design, the box, the regressors/contrasts. -/
theorem matern_grid_bvm_reml (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 1 1 P.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {lo hi : Fin 1 → ℝ} (hlo : ∀ b, lo b < P.ϑ0.ofLp b) (hhi : ∀ b, P.ϑ0.ofLp b < hi b)
    (hL : P.L < lo 0) (hR : hi 0 < P.R) (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (P.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (P.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = P.N n) :
    let M := P.model
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN P.CN)) A')
    (∀ n u η (y : Fin (P.N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
    ∀ ηs ∈ M.H, ∀ H₁ ∈ ({{ηs}, M.H} : Set (Set (P3Vec 1))),
      BvMLik (Ω := fun _ => Pm.Ω) (fun _ => Pm.QM Pm.η0) (fun n u η ω => Pm.Lreml n (WithLp.toLp 2 u) η ω)
        (fun n ω => (Pm.Z n Pm.η0 ω).ofLp) (fun n => Pm.Γn n Pm.η0)
        (fun n => {u : Fin 1 → ℝ | WithLp.toLp 2 u ∈ M'.boxU lo hi n}) H₁ := by
  intro M M' A' Pm
  have hcD := cD_pos hDd0
  refine ⟨?_, fun ηs hηs H₁ hH₁ => ?_⟩
  · exact (P3FoldModelABH.P3_thm_bvm_reml_H (M := P.model) one_pos hN A P.assBC2H hd hDm hDd hDd0 hDf
      hgrid P.assB2 P.evenH hlo hhi (P.hΘ hL hR) hh0 (fun _ => by simp [model]) (P.hC1 hcD) rfl nobs
      (P.hC2 hcD) Matrix.PosDef.one (P.hAssD hcD) (P.assHi hd3) (convex_closedBall _ _) P.interior_H_nonempty
      (le_refl P.model.H) Metric.isClosed_closedBall ⟨_, P.model.η0_mem⟩ X hX Ac hspan hk).1
  · have hsub : H₁ ⊆ P.model.H ∧ IsClosed H₁ ∧ H₁.Nonempty := by
      rcases hH₁ with h | h
      · rw [h]; exact ⟨singleton_subset_iff.2 hηs, isClosed_singleton, singleton_nonempty _⟩
      · rw [mem_singleton_iff.1 h]; exact ⟨subset_rfl, Metric.isClosed_closedBall, ⟨_, P.model.η0_mem⟩⟩
    exact (P3FoldModelABH.P3_thm_bvm_reml_H (M := P.model) one_pos hN A P.assBC2H hd hDm hDd hDd0 hDf
      hgrid P.assB2 P.evenH hlo hhi (P.hΘ hL hR) hh0 (fun _ => by simp [model]) (P.hC1 hcD) rfl nobs
      (P.hC2 hcD) Matrix.PosDef.one (P.hAssD hcD) (P.assHi hd3) (convex_closedBall _ _) P.interior_H_nonempty
      hsub.1 hsub.2.1 hsub.2.2 X hX Ac hspan hk).2

end MaternGrid.MaternParams

end MLEJets.Bridge
