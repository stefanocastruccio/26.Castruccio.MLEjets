import MLEJets.Bridge.MeanContrInputs
import MLEJets.Bridge.P2NoisyMle

/-!
# REML and profile likelihood from the `L²` hypotheses of the contrasts, without a skeleton model

`cor:reml` with measurement error (`thm:part2`(b), `ass:identeps`) concerns the noisy model of Part 2, which has no
skeleton `Model` (no `AllHyp`): its maximum-likelihood results go through `mle_conv_of_l2` (covariance data with an
`L²` representation). `likThmMean_of_contrInputs` (the REML/profile reduction used for Part 1) is stated under
`AllHyp`. Here the same reduction is stated for covariance data directly:

* `MeanData.reml_conv_of_l2`: for unknown-mean Gaussian data `D` (regressors `M`, contrasts `A`), every REML and every
  profile maximiser over `Uₙ × H₁` satisfies `ûₙ = Γₙ⁻¹Zₙ(η₀)(y - Mξ) + o_P(1)` under every `P_ξ`, from
  - the hypotheses of `mle_conv_of_l2` for an `L²` representation `Rᴬ` of the **contrast** data `Cᴬ = AᵀΣA`
    (as produced by `L2Rep.contr`, `L2Rep.whitens_contr`, `specOn_contr`, `hF2_contr`, `hF4_contr`, `hF5_contr`),
    and the KL lower bound of the contrast data on `Uₙ × H`;
  - `RemlOpCond` (`lem:remlfin`: `Zᴬ - Z = o_P(1)`, `Γᴬ - Γ → 0`), `EigBdd Γₙ(η₀)`;
  - contiguity of the full-data laws at one point of `H₁`;
  - for the profile likelihood, the eventual admissibility of `Dpr` (`dAdm_Dpr_ev_l2`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Bridge MLEJets.DeriveSup MLEJets.HSAnalysis
open AsymptoticStats (UnifQuadApproxOn matCLM)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MeanData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N] {m : ℕ → ℕ} {r₀ : ℕ} (D : MeanData m q N r₀) {Y : Type*} [MeasurableSpace Y]

/-- **The rate of REML(+ correction) maximisers under `P_ξ` from contrast-data bounds** (the argument of
`hrate_of_contrInputs`, with `AllHyp` replaced by the facts it used: `H₁ ⊆ H`, `0 ∈ Uₙ` eventually, the KL lower bound
and the Hilbert–Schmidt far bound of the contrast data). -/
theorem hrate_of_contrBounds {U : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hH₁H : H₁ ⊆ H)
    (h0U : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n) {η₁ : N} (hη₁ : η₁ ∈ H₁)
    (hcf : Contig (Pb D.C.toExper η₁) (Pb D.C.toExper D.C.toExper.η₀))
    (hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov D.C D.A D.A_inj).klM n u η)
    (htailA : TailHSBody (contrCov D.C D.A D.A_inj) U H₁)
    (ξ : Fin r₀ → ℝ) {D' : ℕ → (Fin q → ℝ) → N → ℝ} (hD : DAdm D' U H)
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N}
    (hS : MaxSel (fun n u η ω => D.LA n u η ω + D' n u η) (fun n => D.Pξ n ξ) U H₁ S) :
    AsymptoticStats.BddP (fun n => D.Pξ n ξ) (fun n ω => ‖(S n ω).1‖) := by
  set X := D.C.toExper with hXdef
  have hX : IsCovExper X D.C := D.C.isCovExper_toExper
  set CA := contrCov D.C D.A D.A_inj with hCA
  have hXA : IsCovExper CA.toExper CA := CA.isCovExper_toExper
  have hmeas : ∀ n, Measurable (D.contr n) := fun n => (D.contr n).continuous.measurable
  have hle : ∀ n (s : Set (EuclideanSpace ℝ (Fin (D.k n)))),
      D.Pξ n ξ (D.contr n ⁻¹' s) ≤ multivariateGaussian 0 (CA.Sig n 0 CA.η₀) s := fun n s => by
    have h := Measure.le_map_apply (hmeas n).aemeasurable (μ := D.Pξ n ξ) s
    rwa [D.law_contrast n ξ] at h
  have hLA : ∀ n u η y, D.LA n u η y = CA.logLik n u η (D.contr n y) := fun _ _ _ _ => rfl
  have hmapη : ∀ η n, (Pb X η n).map (D.contr n) = multivariateGaussian 0 (CA.Sig n 0 η) := fun η n => by
    simp only [Pb, hX.P_eq]
    rw [show D.contr n = matCLM (D.A n)ᵀ from rfl,
      AsymptoticStats.map_multivariateGaussian_rect _ _ (D.C.Sig_pd n 0 η).posSemidef, map_zero,
      transpose_transpose]
    rfl
  have hcA : Contig (Pb CA.toExper η₁) (Pb CA.toExper CA.toExper.η₀) := by
    have h := Contig.map hcf hmeas
    have e1 : (fun n => (Pb X η₁ n).map (D.contr n)) = Pb CA.toExper η₁ := funext fun n => hmapη η₁ n
    have e2 : (fun n => (Pb X X.η₀ n).map (D.contr n)) = Pb CA.toExper CA.toExper.η₀ := funext fun n => by
      rw [hmapη, hX.η₀_eq]; rfl
    rwa [e1, e2] at h
  have hfeasA : BddBelowP (Pb CA.toExper CA.toExper.η₀) (fun n w => CA.toExper.L n 0 η₁ w) :=
    bddBelowP_of_contig hcA (pb_logLik_lt_le hXA η₁)
  obtain ⟨CD, hCD⟩ := hD.1
  refine bddP_of_maxSel_far h0U hη₁ ?_ ?_ hS
  · intro ε hε
    obtain ⟨M, hM'⟩ := hfeasA ε hε
    refine ⟨M + CD, ?_⟩
    filter_upwards [hM', h0U] with n hn hn0
    refine le_trans ?_ hn
    refine le_trans ?_ (hle n _)
    refine measure_mono fun y hy => ?_
    simp only [mem_ofPred_eq, mem_preimage] at hy ⊢
    have := (abs_le.1 (hCD n 0 hn0 η₁ (hH₁H hη₁))).1
    rw [hLA] at hy
    show CA.logLik n 0 η₁ (D.contr n y) < -M
    linarith
  · intro M ε hε
    obtain ⟨cL, CL, hcL, hevL⟩ := hklA
    obtain ⟨T, hT⟩ := farChaos_of_tailHSBody htailA (half_pos hcL) hε
    refine ⟨max T (Real.sqrt (2 * (M + CD + CL) / cL)), ?_⟩
    filter_upwards [hT, hevL] with n hn hkn
    refine le_trans ?_ hn
    refine le_trans ?_ (hle n _)
    refine measure_mono fun y hy => ?_
    obtain ⟨u, hu, hTu, η, hη, hMu⟩ := hy
    refine ⟨u, hu, (le_max_left _ _).trans_lt hTu, η, hη, ?_⟩
    have hsq := (le_max_right _ _).trans_lt hTu
    have hu0 : 0 < ‖u‖ := (Real.sqrt_nonneg _).trans_lt hsq
    have hsq' : 2 * (M + CD + CL) / cL < ‖u‖ ^ 2 := (Real.sqrt_lt' hu0).1 hsq
    have hsq'' : 2 * (M + CD + CL) < cL * ‖u‖ ^ 2 := by
      rw [div_lt_iff₀ hcL] at hsq'; linarith
    have hL := CA.logLik_eq_chaos_sub_kl n u η (D.contr n y)
    rw [hLA] at hMu
    have hk := hkn u hu η (hH₁H hη)
    have hDb' := (abs_le.1 (hCD n u hu η (hH₁H hη))).2
    refine le_trans ?_ (le_abs_self _)
    nlinarith

/-- **REML and profile likelihood from the `L²` hypotheses of the contrast data** (see the module docstring). -/
theorem reml_conv_of_l2 {RA : L2Rep q N D.k Y} {VA : ∀ n, Matrix (Fin (D.k n)) (Fin (D.k n)) ℝ}
    (hW : RA.WhitensCov (contrCov D.C D.A D.A_inj).Sig VA) (hη : RA.η₀ = D.C.η₀)
    (hdv : (contrCov D.C D.A D.A_inj).IsDeriv) (h2 : RA.HF2 {RA.η₀})
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (h𝒰c : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n) (hconv : Convex ℝ H) (hcpt : IsCompact H) (hη₀ : D.C.η₀ ∈ H)
    (hsub : H₁ ⊆ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hspec : RA.SpecOn 𝒰 H c₁ C₁)
    (h4 : RA.HF4) {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ} (h5 : RA.HF5 C₀ d') (hw : RA.HW w) (hreg : RA.RegEnv w)
    (hbdd : RA.BddOn 𝒰 H) (hN1 : RA.HN1on w 𝒰 H) (hE : RA.HE 𝒰 H) (hC1 : RA.HC1on 𝒰 H)
    {Lη : ℕ → (Fin q → ℝ) → N → Y → N →L[ℝ] ℝ} (hmix : RA.HNmixOn w 𝒰 H Lη) (hder : RA.RegDer 𝒰 H Lη)
    (hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov D.C D.A D.A_inj).klM n u η)
    (hop : MLEJets.RemlFin.RemlOpCond D.C) (hEig : EigBdd (fun n => D.C.toExper.Γ n D.C.toExper.η₀))
    {η₁ : N} (hη₁ : η₁ ∈ H₁) (hcf : Contig (Pb D.C.toExper η₁) (Pb D.C.toExper D.C.toExper.η₀))
    (hdadm : ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({D.meanExt.LA, D.meanExt.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
        MaxSel G (fun n => D.meanExt.Pξ n ξ) U H₁ S →
        ConvP (fun n => D.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (D.C.toExper.Γ n D.C.toExper.η₀)⁻¹ *ᵥ
            D.C.toExper.Z n D.C.toExper.η₀ (D.meanExt.noise n ξ ω)‖) := by
  set X := D.C.toExper with hXdef
  have hX : IsCovExper X D.C := D.C.isCovExper_toExper
  set CA := contrCov D.C D.A D.A_inj with hCA
  have hXA : IsCovExper CA.toExper CA := CA.isCovExper_toExper
  have hηA : RA.η₀ = CA.η₀ := hη
  -- (d3) of the contrast experiment, then under `P₀` on the data space
  obtain ⟨r, L, H₁', Hc, s, M', c', hH, hc⟩ := lkSupMatWithin_l2 hW hηA hdv h2 h𝒰c hball hconv hcpt hη₀ hsub hc₁
    hspec h4 h5 hw hreg hbdd hN1 hE hC1 hmix hder
  have hd3A := unifQuadApproxOn_of_lkSupMatCondWithin_comp hXA _ (by simp) hH hc
  have hmeas : ∀ n, AEMeasurable (D.contr n) (D.Pξ n 0) := fun n =>
    (D.contr n).continuous.measurable.aemeasurable
  have hlaw : (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀)) =
      fun n => (D.Pξ n 0).map (D.contr n) := funext fun n => (D.law_contrast n 0).symm
  have hd3 : UnifQuadApproxOn (fun n => D.Pξ n 0) (fun n u η y => D.LA n u η y - D.LA n 0 η y)
      (fun n y => D.contrastCov.score n D.contrastCov.η₀ (D.contr n y))
      (fun n => D.contrastCov.info n D.contrastCov.η₀) H₁ := by
    have h : UnifQuadApproxOn (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
        (fun n u η w => D.contrastCov.logLik n u η w - D.contrastCov.logLik n 0 η w)
        (fun n => D.contrastCov.score n D.contrastCov.η₀) (fun n => D.contrastCov.info n D.contrastCov.η₀) H₁ :=
      hd3A
    rw [hlaw] at h
    exact h.comp_of_map hmeas
  -- the information and the score (`lem:remlfin`)
  have hinfo := D.hinfo_of_opCond hX hop
  have hscore := D.hscore0_of_opCond hX hop
  have hZA : AsymptoticStats.BddP (fun n => D.Pξ n 0)
      (fun n y => ‖D.contrastCov.score n D.contrastCov.η₀ (D.contr n y)‖) := by
    have hEigA := eigBdd_of_tendsto_sub hEig hinfo
    obtain ⟨c, K, _, hev⟩ := hEigA
    have h := bddP_score_of_cov (X := D.contrastCov.toExper) D.contrastCov.isCovExper_toExper (K := K)
      (hev.mono fun n hn x => (hn x).2)
    have h' : AsymptoticStats.BddP (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
        (fun n w => ‖D.contrastCov.score n D.contrastCov.η₀ w‖) := h
    rw [hlaw] at h'
    exact h'.comp_of_map hmeas
  -- the far bound of the contrast data
  have htail := lkTailHS_l2 hW hηA h𝒰c hball hhull hcpt hconv hη₀ hsub hc₁ hspec h4 h5 hw hreg hbdd hN1 hE hC1
  have h0U : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n :=
    (hUball 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
  -- the expansion at `ξ = 0` for `LA + D'`, `D'` admissible
  have key : ∀ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel (fun n u η ω => D.LA n u η ω + D' n u η) (fun n => D.Pξ n 0) U H₁ S →
      ConvP (fun n => D.Pξ n 0) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) := by
    intro D' hD' S hS
    have hrate := D.hrate_of_contrBounds hsub h0U hη₁ hcf hklA htail 0 hD' hS
    exact expand_of_contrast (Z := fun n ω => X.Z n X.η₀ ω) X.η₀ hsub hUball hD' hS hd3 hZA hrate
      (Eventually.of_forall fun n => D.info_symm n) hEig hinfo hscore
  -- REML and profile at `ξ = 0`
  have key0 : ∀ G ∈ ({D.LA, D.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel G (fun n => D.Pξ n 0) U H₁ S →
      ConvP (fun n => D.Pξ n 0) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) := by
    intro G hG S hS
    rcases hG with rfl | hG
    · exact key _ (dAdm_zero U H) S (by simpa using hS)
    · rw [Set.mem_singleton_iff] at hG
      subst hG
      obtain ⟨D', hD', hev⟩ := hdadm
      refine key D' hD' S ?_
      unfold MaxSel at hS ⊢
      refine hS.congr' ?_
      filter_upwards [hev] with n hn
      simp only [hn, D.Lpr_eq]
  -- every `ξ`, by translation
  intro ξ G hG S hS
  replace hS : MaxSel G (fun n => D.Pξ n ξ) U H₁ S := hS
  replace hG : G ∈ ({D.LA, D.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)) := hG
  have hS' : MaxSel G (fun n => D.Pξ n 0) U H₁ (fun n Y => S n (D.shift n ξ Y)) := by
    refine hS.congr fun n => ?_
    simp only
    rw [D.Pξ_eq_map n ξ, MeasurableEquiv.map_apply]
    congr 1
    ext Y
    simp only [mem_ofPred_eq, mem_preimage]
    have e : (fun u η => G n u η (D.shift n ξ Y)) = fun u η => G n u η Y :=
      funext fun u => funext fun η => D.crit_shift hG n u η ξ Y
    rw [e]
  have hc := key0 G hG _ hS'
  refine D.convP_of_zero (fun n Y => ?_) hc
  show ‖_ - _ *ᵥ X.Z n X.η₀ (D.shift n ξ Y - D.meanVec n ξ)‖ = ‖_ - _ *ᵥ X.Z n X.η₀ Y‖
  rw [shift_apply, add_sub_cancel_left]

end MeanData

end MLEJets.MeanE
