import MLEJets.Bridge.NoisyBvm_52d
import MLEJets.Bridge.NoisyReml51t
import MLEJets.Bridge.FlatPriorReml_52d

/-!
# `thm:bvm` / `prop:bvm`: the restricted posterior with measurement error

`prop:bvm`: "The same holds for the posterior based on the restricted likelihood, which is also the marginal posterior
under a flat prior on the mean coefficients, under the hypotheses of Proposition `prop:reml`" (which include the noisy
case: `thm:part2`(b) with `ass:identeps`).

* **`MeanData.reml_bvm_of_l2`** (general): for Gaussian data with an unknown mean `Mξ + Y` and covariance data `C`,
  from the `L²` hypotheses of the **contrast** data (those of `MeanData.reml_conv_of_l2` without contiguity, the
  maximiser and the profile correction), `RemlOpCond C` (`lem:remlfin`) and `EigBdd Γₙ(η₀)`: for every `ξ`, the REML
  posterior is `BvMLik` under `P_ξ`, centred at the known-mean score `Zₙ(y - Mξ)` and information `Γₙ` of the full
  data. (d3) of the contrast experiment is transported by `y ↦ Aᵀy` and recentred (`lem:remlfin`); (d2) and the
  nuisance bound of the contrast data (`CovDataTail`, `klM_zero_abs_le_of_l2`) are transported by
  `Measure.le_map_apply`.
* **`noisy_reml_bvm_fixed`**, **`noisy_reml_bvm_joint`**: the noisy model (hypotheses of `noisy_reml_fixed`,
  resp. `noisy_reml_joint`, without the maximiser), every `ξ`, nuisance prior the point mass at `η₀`, resp. carried
  by any `H₁ ⊆ H`; also for the flat prior on `ξ` (`MeanData.LFlat`).
* **`noisy_reml_bvm_paper_52d`**: from the paper's conditions (`ass:infoeps`, natural norming), any local parameter
  set `Uₙ` (balls inside, `cubeHull Uₙ ⊆ noisyU`), `ass:identeps` on it; REML and flat-prior posteriors.

No `sorry`, no `axiom`.
-/

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Bridge MLEJets.DeriveSup MLEJets.HSAnalysis
open AsymptoticStats (UnifQuadApproxOn matCLM)
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MeanData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N] {m : ℕ → ℕ} {r₀ : ℕ} (D : MeanData m q N r₀) {Y : Type*} [MeasurableSpace Y]

/-- **The restricted posterior from the `L²` hypotheses of the contrast data** (see the module docstring). -/
theorem reml_bvm_of_l2 {RA : L2Rep q N D.k Y} {VA : ∀ n, Matrix (Fin (D.k n)) (Fin (D.k n)) ℝ}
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
    (hop : MLEJets.RemlFin.RemlOpCond D.C) (hEig : EigBdd (fun n => D.C.toExper.Γ n D.C.toExper.η₀)) :
    ∀ ξ : Fin r₀ → ℝ,
      BvMLik (fun n => D.meanExt.Pξ n ξ) D.meanExt.LA
        (fun n ω => D.C.toExper.Z n D.C.toExper.η₀ (D.meanExt.noise n ξ ω))
        (fun n => D.C.toExper.Γ n D.C.toExper.η₀) U H₁ := by
  intro ξ
  set X := D.C.toExper with hXdef
  have hX : IsCovExper X D.C := D.C.isCovExper_toExper
  set CA := contrCov D.C D.A D.A_inj with hCA
  have hXA : IsCovExper CA.toExper CA := CA.isCovExper_toExper
  have hηA : RA.η₀ = CA.η₀ := hη
  have hmeas : ∀ n, AEMeasurable (D.contr n) (D.Pξ n ξ) := fun n =>
    (D.contr n).continuous.measurable.aemeasurable
  have hlaw : (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀)) =
      fun n => (D.Pξ n ξ).map (D.contr n) := funext fun n => (D.law_contrast n ξ).symm
  -- (d3), transported and recentred
  obtain ⟨r, L, H₁', Hc, s, M', c', hH, hc⟩ := lkSupMatWithin_l2 hW hηA hdv h2 h𝒰c hball hconv hcpt hη₀ hsub hc₁
    hspec h4 h5 hw hreg hbdd hN1 hE hC1 hmix hder
  have hd3A := unifQuadApproxOn_of_lkSupMatCondWithin_comp hXA _ (by simp) hH hc
  have hd3 : UnifQuadApproxOn (fun n => D.meanExt.Pξ n ξ)
      (fun n u η y => D.meanExt.LA n u η y - D.meanExt.LA n 0 η y)
      (fun n y => X.Z n X.η₀ (D.meanExt.noise n ξ y)) (fun n => X.Γ n X.η₀) H₁ := by
    have h : UnifQuadApproxOn (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
        (fun n u η w => D.contrastCov.logLik n u η w - D.contrastCov.logLik n 0 η w)
        (fun n => D.contrastCov.score n D.contrastCov.η₀) (fun n => D.contrastCov.info n D.contrastCov.η₀) H₁ :=
      hd3A
    rw [hlaw] at h
    have h' := h.comp_of_map hmeas
    refine h'.recenter ?_ (fun i j => D.hinfo_of_opCond hX hop i j)
    refine D.convP_of_zero (f := fun n y => ‖D.contrastCov.score n D.contrastCov.η₀ (D.contr n y) - X.Z n X.η₀ y‖)
      (fun n Y => ?_) (D.hscore0_of_opCond hX hop)
    have hc : D.contr n (D.meanVec n ξ + Y) = D.contr n Y := by
      ext i
      simp only [contr, AsymptoticStats.matCLM_ofLp, meanVec]
      exact congrFun (AsymptoticStats.contrast_add_mean (D.AM n) ξ Y.ofLp) i
    simp only [meanExt_noise, shift_apply, add_sub_cancel_left]
    rw [hc]
  -- the tail body and `|𝒦ᴬₙ(0,η)| ≤ K` of the contrast data
  have htail : TailHSBody CA U H₁ :=
    lkTailHS_l2 hW hηA h𝒰c hball hhull hcpt hconv hη₀ hsub hc₁ hspec h4 h5 hw hreg hbdd hN1 hE hC1
  have h0U : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n :=
    (hUball 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
  have h𝒰0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n :=
    (hball 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
  obtain ⟨ρ, hρ⟩ := hcpt.isBounded.subset_closedBall RA.η₀
  have hK0 := klM_zero_abs_le_of_l2 hW hηA h𝒰0 hconv (hηA ▸ hη₀) (D := ρ)
    (fun η hη' => by have := hρ hη'; rwa [Metric.mem_closedBall, dist_eq_norm] at this) hc₁ hspec h5 hw hreg hbdd
    hN1
  have hK0₁ : ∃ K : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H₁, |CA.klM n 0 η| ≤ K := by
    obtain ⟨K, hK⟩ := hK0
    exact ⟨K, hK.mono fun n hn η hη' => hn η (hsub hη')⟩
  have hklA₁ : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H₁, c * ‖u‖ ^ 2 - C₀ ≤ CA.klM n u η := by
    obtain ⟨c, C', hc, hev⟩ := hklA
    exact ⟨c, C', hc, hev.mono fun n hn u hu η hη' => hn u hu η (hsub hη')⟩
  -- (d2), transported
  have hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      D.meanExt.Pξ n ξ {y | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, D.meanExt.LA n u η y ≤ -c' * ‖u‖ ^ 2} ≤ ε := by
    obtain ⟨c', hc', h⟩ := CovDataTail.d2_of_kl_tailHSBody CA hklA₁ htail
    refine ⟨c', hc', fun ε hε => ?_⟩
    obtain ⟨T₀, hT⟩ := h ε hε
    refine ⟨T₀, hT.mono fun n hn => le_trans ?_ hn⟩
    have hl : multivariateGaussian 0 (CA.Sig n 0 CA.η₀) = (D.Pξ n ξ).map (D.contr n) := congrFun hlaw n
    rw [hl]
    refine le_trans (measure_mono fun y hy => ?_) (Measure.le_map_apply (hmeas n) _)
    simp only [mem_ofPred_eq, mem_preimage] at hy ⊢
    exact hy
  -- the nuisance bound, transported
  have hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop,
      D.meanExt.Pξ n ξ {y | ∃ η ∈ H₁, M < |D.meanExt.LA n 0 η y|} ≤ ε := by
    have h := CovDataTail.nuisBdd_of_tailHSBody CA htail h0U hK0₁
    intro ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨M, hM.mono fun n hn => le_trans ?_ hn⟩
    have hl : multivariateGaussian 0 (CA.Sig n 0 CA.η₀) = (D.Pξ n ξ).map (D.contr n) := congrFun hlaw n
    rw [hl]
    refine le_trans (measure_mono fun y hy => ?_) (Measure.le_map_apply (hmeas n) _)
    simp only [mem_ofPred_eq, mem_preimage] at hy ⊢
    exact hy
  -- the information and the score of the full data
  have hsymm : ∀ᶠ n in atTop, (X.Γ n X.η₀).IsSymm := Eventually.of_forall fun n => by
    rw [show X.Γ n X.η₀ = _ from hX.isGaussianExper.Γ_eq n]
    exact AsymptoticStats.gInfo_transpose _ n
  have hZ : AsymptoticStats.BddP (fun n => D.meanExt.Pξ n ξ)
      (fun n y => ‖X.Z n X.η₀ (D.meanExt.noise n ξ y)‖) := by
    refine D.bddP_noise_of_zero (f := fun n y => ‖X.Z n X.η₀ y‖) ?_
    have e : (fun n => D.Pξ n 0) = Pb X X.η₀ := funext fun n => by
      rw [D.Pξ_zero]; simp only [Pb, hX.P_eq, hX.η₀_eq]
    rw [e]
    obtain ⟨c, K, _, hev⟩ := hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  obtain ⟨c, C', hc, hev⟩ := hEig
  exact bvmLik_of_parts hd3 hd2 hnuis hc hsymm hev hZ

/-- `reml_bvm_of_l2` for the **flat prior on `ξ`** (`MeanData.LFlat = LA`). -/
theorem flat_bvm_of_l2 {RA : L2Rep q N D.k Y} {VA : ∀ n, Matrix (Fin (D.k n)) (Fin (D.k n)) ℝ}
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
    (hop : MLEJets.RemlFin.RemlOpCond D.C) (hEig : EigBdd (fun n => D.C.toExper.Γ n D.C.toExper.η₀)) :
    ∀ ξ : Fin r₀ → ℝ,
      BvMLik (fun n => D.meanExt.Pξ n ξ) D.LFlat
        (fun n ω => D.C.toExper.Z n D.C.toExper.η₀ (D.meanExt.noise n ξ ω))
        (fun n => D.C.toExper.Γ n D.C.toExper.η₀) U H₁ := by
  intro ξ
  rw [D.bvmLik_LFlat_iff]
  exact D.reml_bvm_of_l2 hW hη hdv h2 h𝒰c hball hUball hhull hconv hcpt hη₀ hsub hc₁ hspec h4 h5 hw hreg hbdd hN1
    hE hC1 hmix hder hklA hop hEig ξ

end MeanData

end MLEJets.MeanE

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK

set_option linter.unusedVariables false

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`thm:bvm` with measurement error and an unknown mean, nuisance prior the point mass at `η₀`**: under the
hypotheses of `noisy_reml_fixed` (without a maximiser), for every `ξ`, the restricted posterior and the flat-prior
(`dξ`) marginal posterior of the local parameter `(ϑ, σ_ε²)` are `BvMLik` under `P_ξ`, centred at `Zₙ(y - Xξ)`. -/
theorem noisy_reml_bvm_fixed [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU Δ σ0sq n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x Δ hΔ σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      BvMLik (fun n => Dm.meanExt.Pξ n ξ) Dm.meanExt.LA
        (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
        (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) U {P.η0} ∧
      BvMLik (fun n => Dm.meanExt.Pξ n ξ) Dm.LFlat
        (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
        (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) U {P.η0} := by
  intro Dm
  have hL := P.noisyRepM_localM K x Δ hΔ σ0sq hσ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyU Δ σ0sq n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hUsub : ∀ᶠ n in atTop, U n ⊆ P.noisyU Δ σ0sq n := hhull.mono fun n hn => (subset_cubeHull _).trans hn
  have hc₁ : 0 < min (Real.exp (-P.Kr)) (Real.exp (-1)) := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hint : ∀ n u η, (P.noisyRepM K x Δ hΔ σ0sq hσ).IntSymb n ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η) :=
    fun n u η => P2CovData.l2Rep_intSymb (C := P.noisyCov K x Δ hΔ σ0sq hσ) (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
      (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) n u η
  have hWf := P.noisyRepM_whitens K x Δ hΔ σ0sq hσ
  -- `Reg` of the full representation (as in `P2NoisyEta`)
  have hdm : ∀ n a, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).dF n (P.noisyCov K x Δ hΔ σ0sq hσ).η0 a) :=
    fun n a => by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  have hFm : ∀ n u, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).F n u (P.noisyCov K x Δ hΔ σ0sq hσ).η0) :=
    fun n u => Real.measurable_exp.comp (P.meas _ _)
  have hR : (P.noisyRepM K x Δ hΔ σ0sq hσ).Reg := P2CovData.l2Rep_Reg (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) _
    (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      show |P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)| ≤ _
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  have hWA : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).WhitensCov
      (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).Sig
      (contrW (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj) :=
    L2Rep.whitens_contr (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl hint
  have hdv : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).IsDeriv :=
    contrCov_isDeriv _ Ac hAinj (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv
  have h2A : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).HF2
      {(P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).η₀} :=
    (P.noisyRepM K x Δ hΔ σ0sq hσ).hF2_contr hL.1 hL.2.2 (hR.2.2.mono fun n hn a => (hn a).1)
      (fun n a u => (P.measurable_noisyDr Δ σ0sq n a u _).aestronglyMeasurable)
  have h4A : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).HF4 :=
    (P.noisyRepM K x Δ hΔ σ0sq hσ).hF4_contr hL.2.1 hR
  -- (F5): the Christoffel weight is bounded (as in `noisyRepM_hF5`)
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  have hchr : ∃ Cv : ℝ, ∀ᶠ n in atTop, ∀ z, chrW ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n) z ≤ Cv := by
    classical
    obtain ⟨Cc, hCc, hch⟩ := GaussianLean.Christoffel.christDens_le hD (P.C0 / P.c0) P.s
      (div_nonneg P.C0_pos.le P.c0_pos.le)
    have hf0 : ∀ ω, 0 < (P.noisyBase K x Δ hΔ σ0sq hσ).f0 ω := (P.noisyBase K x Δ hΔ σ0sq hσ).f0_pos
    have hWW := fun n => (P.noisyBase K x Δ hΔ σ0sq hσ).eq' n
    refine ⟨max Cc 1, Eventually.of_forall fun n z => ?_⟩
    show chrW (noisyBasisN (P.noisyBase K x Δ hΔ σ0sq hσ).f0 (x n) ((P.noisyBase K x Δ hΔ σ0sq hσ).W n)⁻¹ σ0sq) z ≤ _
    cases z with
    | inl p =>
      refine (chrW_noisyBasisN_inl_le (fun ω => (hf0 ω).le) (x n) _ (hWW n) p).trans ?_
      refine le_max_of_le_left ((ENNReal.ofReal_le_ofReal_iff hCc).1 ?_)
      refine (gramDensEps_le_christDens (x n) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (fun ω => (hf0 ω).le)
        (fun ω => show Real.exp _ = Real.exp _ by rw [P.even]) hσ p.1).trans ?_
      refine hch _ hf0 (P.noisyBase K x Δ hΔ σ0sq hσ).f0_meas (fun ω ζ => P.ratio0 ω ζ) _ (fun t ht => ?_) p.1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j
    | inr j =>
      exact (chrW_noisyBasisN_inr_le (fun ω => (hf0 ω).le) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (x n) _ hσ
        (hWW n) j).trans (le_max_right _ _)
  obtain ⟨Cv, hchr⟩ := hchr
  have h5A : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).HF5 C₀ d :=
    (P.noisyRepM K x Δ hΔ σ0sq hσ).hF5_contr h5 (fun n => measurable_radius _) hchr
  -- (F1) for the full and the contrast data
  have hspecF := P.noisyRepM_specOn K x Δ hΔ σ0sq hσ
  have hspecA := (P.noisyRepM K x Δ hΔ σ0sq hσ).specOn_contr
    (Q := contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W)
    (hQ := contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl) hint hspecF
  -- the KL lower bound of the contrast data at `η₀` (`klPart_compress_ge`)
  have hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ ({P.η0} : Set (P2Vec r)),
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η := by
    obtain ⟨ck, Ck, hck, hKev⟩ := hkl
    refine ⟨ck, Ck + r₀ * ((min (min (Real.exp (-P.Kr)) (Real.exp (-1))) 1)⁻¹ +
      max (max (Real.exp P.Kr) (Real.exp 1)) 1), hck, ?_⟩
    filter_upwards [hKev, hspecF, hUsub] with n hKn hspn hUn u hu η hη
    rw [mem_singleton_iff.1 hη]
    have hfull := hKn u hu
    have hS0 := l2Mat_isHermitian (ν := (P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n)
      ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u (P.noisyRepM K x Δ hΔ σ0sq hσ).η₀)
    have hcmp := klPart_compress_ge (hk n) hS0 (contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac
      hAinj hWf rfl n) hc₁ fun i => ⟨(hspn _ (hUn hu) _ rfl i).1, (hspn _ (hUn hu) _ rfl i).2⟩
    have e1 : (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0 =
        klPart (l2Mat ((P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n)
          ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u (P.noisyRepM K x Δ hΔ σ0sq hσ).η₀)) :=
      (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM_eq_klPart_l2Mat hWf rfl n u _
    have e2 : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u P.η0 =
        klPart (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n *
          (l2Mat ((P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n)
            ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u (P.noisyRepM K x Δ hΔ σ0sq hσ).η₀) :
            Matrix (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) ℝ) *
          (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n)ᵀ) := by
      rw [(contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM_eq_klPart_l2Mat hWA rfl]
      exact congrArg klPart ((P.noisyRepM K x Δ hΔ σ0sq hσ).contr_l2Mat (hint n u _))
    rw [e2]
    rw [e1] at hfull
    refine le_trans ?_ hcmp
    exact (le_of_eq (by ring)).trans (sub_le_sub_right hfull _)
  -- `lem:remlfin` and the profile correction
  have hMm : ∀ n a, AEStronglyMeasurable ((P.noisyRepM K x Δ hΔ σ0sq hσ).M n a)
      ((P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) := fun n a =>
    (((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _).aestronglyMeasurable
  have hop := remlOpCond_of_l2 hWf rfl (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv hL hR hMm
  have key := Dm.reml_bvm_of_l2 hWA rfl hdv h2A (P.noisyU_convex Δ σ0sq hσ) hball hUball hhull (convex_singleton _)
    isCompact_singleton rfl subset_rfl hc₁ hspecA h4A h5A
    (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).hW_zero (P.noisyRepM_regEnv K x Δ hΔ σ0sq hσ)
    (P.noisyRepM_bddOn K x Δ hΔ σ0sq hσ) ((P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).hN1on_singleton _ _)
    (P.noisyRepM_hE K x Δ hΔ σ0sq hσ) (P.noisyRepM_hC1on K x Δ hΔ σ0sq hσ)
    ((P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).hNmixOn_singleton _ _)
    (P.noisyRepM_regDer K x Δ hΔ σ0sq hσ) hklA hop hEig
  intro ξ
  exact ⟨key ξ, by rw [Dm.bvmLik_LFlat_iff]; exact key ξ⟩

/-- **`thm:bvm` with measurement error and an unknown mean, any nuisance prior on `H`**: under the hypotheses of
`noisy_reml_joint` (without a maximiser: `ass:score`(a), `H ⊆ H'` compact convex with `η₀ ∈ H`, `ass:identeps` on
`Uₙ × H`), for every `H₁ ⊆ H` and every `ξ`, the restricted posterior and the flat-prior marginal posterior are
`BvMLik` under `P_ξ`, centred at `Zₙ(y - Xξ)`. -/
theorem noisy_reml_bvm_joint [Nontrivial E] {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU Δ σ0sq n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u η)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x Δ hΔ σ0sq hσ).covData X hX Ac hspan hk
    ∀ H₁ ⊆ H, ∀ ξ : Fin r₀ → ℝ,
      BvMLik (fun n => Dm.meanExt.Pξ n ξ) Dm.meanExt.LA
        (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
        (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) U H₁ ∧
      BvMLik (fun n => Dm.meanExt.Pξ n ξ) Dm.LFlat
        (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
        (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) U H₁ := by
  intro Dm
  have hL := P.noisyRepM_localM K x Δ hΔ σ0sq hσ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyU Δ σ0sq n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hUsub : ∀ᶠ n in atTop, U n ⊆ P.noisyU Δ σ0sq n := hhull.mono fun n hn => (subset_cubeHull _).trans hn
  have hc₁ : 0 < min (Real.exp (-P.Kr)) (Real.exp (-1)) := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hint : ∀ n u η, (P.noisyRepM K x Δ hΔ σ0sq hσ).IntSymb n ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η) :=
    fun n u η => P2CovData.l2Rep_intSymb (C := P.noisyCov K x Δ hΔ σ0sq hσ) (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
      (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) n u η
  have hWf := P.noisyRepM_whitens K x Δ hΔ σ0sq hσ
  -- `Reg` of the full representation (as in `P2NoisyEta`)
  have hdm : ∀ n a, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).dF n (P.noisyCov K x Δ hΔ σ0sq hσ).η0 a) :=
    fun n a => by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  have hFm : ∀ n u, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).F n u (P.noisyCov K x Δ hΔ σ0sq hσ).η0) :=
    fun n u => Real.measurable_exp.comp (P.meas _ _)
  have hR : (P.noisyRepM K x Δ hΔ σ0sq hσ).Reg := P2CovData.l2Rep_Reg (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) _
    (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      show |P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)| ≤ _
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  have hWA : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).WhitensCov
      (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).Sig
      (contrW (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj) :=
    L2Rep.whitens_contr (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl hint
  have hdv : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).IsDeriv :=
    contrCov_isDeriv _ Ac hAinj (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv
  have h2A : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).HF2
      {(P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).η₀} :=
    (P.noisyRepM K x Δ hΔ σ0sq hσ).hF2_contr hL.1 hL.2.2 (hR.2.2.mono fun n hn a => (hn a).1)
      (fun n a u => (P.measurable_noisyDr Δ σ0sq n a u _).aestronglyMeasurable)
  have h4A : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).HF4 :=
    (P.noisyRepM K x Δ hΔ σ0sq hσ).hF4_contr hL.2.1 hR
  -- (F5): the Christoffel weight is bounded (as in `noisyRepM_hF5`)
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  have hchr : ∃ Cv : ℝ, ∀ᶠ n in atTop, ∀ z, chrW ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n) z ≤ Cv := by
    classical
    obtain ⟨Cc, hCc, hch⟩ := GaussianLean.Christoffel.christDens_le hD (P.C0 / P.c0) P.s
      (div_nonneg P.C0_pos.le P.c0_pos.le)
    have hf0 : ∀ ω, 0 < (P.noisyBase K x Δ hΔ σ0sq hσ).f0 ω := (P.noisyBase K x Δ hΔ σ0sq hσ).f0_pos
    have hWW := fun n => (P.noisyBase K x Δ hΔ σ0sq hσ).eq' n
    refine ⟨max Cc 1, Eventually.of_forall fun n z => ?_⟩
    show chrW (noisyBasisN (P.noisyBase K x Δ hΔ σ0sq hσ).f0 (x n) ((P.noisyBase K x Δ hΔ σ0sq hσ).W n)⁻¹ σ0sq) z ≤ _
    cases z with
    | inl p =>
      refine (chrW_noisyBasisN_inl_le (fun ω => (hf0 ω).le) (x n) _ (hWW n) p).trans ?_
      refine le_max_of_le_left ((ENNReal.ofReal_le_ofReal_iff hCc).1 ?_)
      refine (gramDensEps_le_christDens (x n) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (fun ω => (hf0 ω).le)
        (fun ω => show Real.exp _ = Real.exp _ by rw [P.even]) hσ p.1).trans ?_
      refine hch _ hf0 (P.noisyBase K x Δ hΔ σ0sq hσ).f0_meas (fun ω ζ => P.ratio0 ω ζ) _ (fun t ht => ?_) p.1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j
    | inr j =>
      exact (chrW_noisyBasisN_inr_le (fun ω => (hf0 ω).le) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (x n) _ hσ
        (hWW n) j).trans (le_max_right _ _)
  obtain ⟨Cv, hchr⟩ := hchr
  have h5A : (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).HF5 C₀ d :=
    (P.noisyRepM K x Δ hΔ σ0sq hσ).hF5_contr h5 (fun n => measurable_radius _) hchr
  -- (F1) for the full and the contrast data
  have hspecF := P.noisyRepM_specOn_H K x Δ hΔ σ0sq hσ hH
  have hspecA := (P.noisyRepM K x Δ hΔ σ0sq hσ).specOn_contr
    (Q := contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W)
    (hQ := contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl) hint hspecF
  -- the KL lower bound of the contrast data at `η₀` (`klPart_compress_ge`)
  have hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η := by
    obtain ⟨ck, Ck, hck, hKev⟩ := hkl
    refine ⟨ck, Ck + r₀ * ((min (min (Real.exp (-P.Kr)) (Real.exp (-1))) 1)⁻¹ +
      max (max (Real.exp P.Kr) (Real.exp 1)) 1), hck, ?_⟩
    filter_upwards [hKev, hspecF, hUsub] with n hKn hspn hUn u hu η hη
    have hfull := hKn u hu η hη
    have hS0 := l2Mat_isHermitian (ν := (P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n)
      ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η)
    have hcmp := klPart_compress_ge (hk n) hS0 (contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac
      hAinj hWf rfl n) hc₁ fun i => ⟨(hspn _ (hUn hu) _ hη i).1, (hspn _ (hUn hu) _ hη i).2⟩
    have e1 : (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u η =
        klPart (l2Mat ((P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n)
          ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η)) :=
      (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM_eq_klPart_l2Mat hWf rfl n u _
    have e2 : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η =
        klPart (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n *
          (l2Mat ((P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) ((P.noisyRepM K x Δ hΔ σ0sq hσ).φ n)
            ((P.noisyRepM K x Δ hΔ σ0sq hσ).r n u η) :
            Matrix (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) ℝ) *
          (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n)ᵀ) := by
      rw [(contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM_eq_klPart_l2Mat hWA rfl]
      exact congrArg klPart ((P.noisyRepM K x Δ hΔ σ0sq hσ).contr_l2Mat (hint n u _))
    rw [e2]
    rw [e1] at hfull
    refine le_trans ?_ hcmp
    exact (le_of_eq (by ring)).trans (sub_le_sub_right hfull _)
  -- `lem:remlfin` and the profile correction
  have hMm : ∀ n a, AEStronglyMeasurable ((P.noisyRepM K x Δ hΔ σ0sq hσ).M n a)
      ((P.noisyRepM K x Δ hΔ σ0sq hσ).ν n) := fun n a =>
    (((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _).aestronglyMeasurable
  have hop := remlOpCond_of_l2 hWf rfl (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv hL hR hMm
  intro H₁ hH₁ ξ
  have key := Dm.reml_bvm_of_l2 hWA rfl hdv h2A (P.noisyU_convex Δ σ0sq hσ) hball hUball hhull hHv hHc hη₀ hH₁
    hc₁ hspecA h4A h5A (P.noisyRepM_hW K x Δ hΔ σ0sq hσ hd) (P.noisyRepM_regEnvN K x Δ hΔ σ0sq hσ)
    (P.noisyRepM_bddOn_H K x Δ hΔ σ0sq hσ hH) (P.noisyRepM_hN1on K x Δ hΔ σ0sq hσ hH)
    (P.noisyRepM_hE_H K x Δ hΔ σ0sq hσ hH) (P.noisyRepM_hC1on_H K x Δ hΔ σ0sq hσ hJ hH)
    (P.noisyRepM_hNmixOn K x Δ hΔ σ0sq hσ hJ hH) (P.noisyRepM_regDer_H K x Δ hΔ σ0sq hσ hH) hklA hop hEig
  exact ⟨key ξ, by rw [Dm.bvmLik_LFlat_iff]; exact key ξ⟩

/-! ### From the paper's conditions -/

section Paper

open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module

include hσ in
/-- **`thm:bvm` / `prop:bvm` with measurement error and an unknown mean, restricted likelihood or flat prior on `ξ`,
from the paper's conditions** (those of `part2_b_infoeps_paper_51m`: `ass:infoeps` at the truth and at every
`η ∈ H'`, natural norming of the truth, locations in a bounded set, `Kₙ → ∞`, `2γ_j ≤ d`), for regressors `X`
(injective) and contrasts `A` spanning `ker Xᵀ`, and **any** local parameter set `Uₙ` of `(ϑ, σ_ε²)` that eventually
contains every ball and whose cube hull lies in `noisyU`, with `ass:identeps` on it (`hkl`): for every `ξ`,

* nuisance prior the point mass at `η₀`: the REML posterior and the flat-prior marginal posterior are `BvMLik` on
  `Uₙ × {η₀}` under `P_ξ`, centred at `Γₙ⁻¹Zₙ(y - Xξ)`;
* with `ass:score`(a), `H ⊆ H'` compact convex with `η₀ ∈ H`, `ass:identeps` on `Uₙ × H`: the same on `Uₙ × H₁`
  for every `H₁ ⊆ H`. -/
theorem noisy_reml_bvm_paper_52d (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hjet : P.InfoEpsJet K x σ0sq) (hjetη : ∀ η (hη : η ∈ P.H'), (P.rebase hη).InfoEpsJet K x σ0sq)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    (∀ U : ℕ → Set (Fin (q + 1) → ℝ),
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n) →
      (∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU (P.natΔ K x σ0sq) σ0sq n) →
      (∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C₀ ≤
        (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0) →
      ∀ ξ : Fin r₀ → ℝ,
        BvMLik (fun n => Dm.meanExt.Pξ n ξ) Dm.meanExt.LA
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) U {P.η0} ∧
        BvMLik (fun n => Dm.meanExt.Pξ n ξ) Dm.LFlat
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) U {P.η0}) ∧
    (P.JointC2 → ∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → P.η0 ∈ H → H ⊆ P.H' →
      ∀ U : ℕ → Set (Fin (q + 1) → ℝ),
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n) →
      (∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU (P.natΔ K x σ0sq) σ0sq n) →
      (∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤
        (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η) →
      ∀ H₁ ⊆ H, ∀ ξ : Fin r₀ → ℝ,
        BvMLik (fun n => Dm.meanExt.Pξ n ξ) Dm.meanExt.LA
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) U H₁ ∧
        BvMLik (fun n => Dm.meanExt.Pξ n ξ) Dm.LFlat
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) U H₁) := by
  intro Dm
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  have hjetη' := fun η (hη : η ∈ P.H') => (P.rebase hη).jetInfoLower_of_infoEpsJet hK hγd (hjetη η hη)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet')
  have hEig := P.noisy_eigBdd_eta_IE K x σ0sq hσ hd hγd hK hjet' hjetη' hD hxD P.η0_mem
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  refine ⟨fun U hUball hhull hkl => ?_, fun hJ H hHc hHv hη₀ hH U hUball hhull hkl => ?_⟩
  · exact P.noisy_reml_bvm_fixed K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hd hD hxD hK1 hΔ0 hnJ
      hnE hUball hhull hkl hEig X hX Ac hspan hk
  · exact P.noisy_reml_bvm_joint K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hJ hHc hHv hη₀ hH hU hd hD
      hxD hK1 hΔ0 hnJ hnE hUball hhull hkl hEig X hX Ac hspan hk

end Paper

end P1ScoreFamily

end MLEJets.Bridge
