import MLEJets.Bridge.NoisyBvmS_52g
import MLEJets.Bridge.BvmReparam_52g

/-!
# `thm:bvm` with measurement error in the paper's local coordinates (generic part)

The noisy covariance data parametrise the noise variance as `σ_ε² = σ₀²exp(Δₙ,ε uₑ/σ₀²)`; the paper's local
parameter is linear, `vₑ = Δₙ,ε⁻¹(σ_ε² - σ₀²)`. The posterior of `v` is that of the reparametrised log-likelihood
`v ↦ Lₙ(gₙ(v), η)`. Here: copies of `bvmLik_of_l2` (`thm:lk-main`(f), full likelihood) and
`MeanData.reml_bvm_of_l2` (restricted likelihood) for a reparametrised log-likelihood, through
`bvmLik_comp_of_parts` (the same (d3), (d2) and nuisance bound as the originals, transported by `gₙ`).

* `bvmLik_comp_of_l2`, `MeanE.MeanData.reml_bvm_comp_of_l2`, `MeanE.MeanData.flat_bvm_comp_of_l2`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory Set GaussianLean GaussianLean.Skeleton.LK
open MLEJets.DeriveSup MLEJets.HSAnalysis
open scoped ENNReal

set_option linter.unusedSectionVars false

section Generic

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N] {X : Type*} [MeasurableSpace X]

/-- **`thm:lk-main`(f) from the `L²` hypotheses, reparametrised local coordinates**: `bvmLik_of_l2` for the
log-likelihood `v ↦ Lₙ(gₙ(v), η)` on `Vₙ` (`gₙ(0) = 0`, `gₙ → id` uniformly on balls, `gₙ(Vₙ) ⊆ Uₙ`,
`‖gₙ(v)‖ ≥ a‖v‖` on `Vₙ`). -/
theorem bvmLik_comp_of_l2 {Xp : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
    (hX : IsCovExper Xp C) {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (hdv : C.IsDeriv) (h2 : R.HF2 {R.η₀})
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (h𝒰c : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n) (hconv : Convex ℝ H) (hcpt : IsCompact H) (hη₀ : C.η₀ ∈ H)
    (hsub : H₁ ⊆ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hspec : R.SpecOn 𝒰 H c₁ C₁)
    (h4 : R.HF4) {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d') (hw : R.HW w) (hreg : R.RegEnv w)
    (hbdd : R.BddOn 𝒰 H) (hN1 : R.HN1on w 𝒰 H) (hE : R.HE 𝒰 H) (hC1 : R.HC1on 𝒰 H)
    {Lη : ℕ → (Fin q → ℝ) → N → X → N →L[ℝ] ℝ} (hmix : R.HNmixOn w 𝒰 H Lη) (hder : R.RegDer 𝒰 H Lη)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u η)
    (hEig : EigBdd (fun n => Xp.Γ n Xp.η₀))
    {V : ℕ → Set (Fin q → ℝ)} (g : ℕ → (Fin q → ℝ) → (Fin q → ℝ)) (hg0 : ∀ n, g n 0 = 0)
    (hgc : ∀ T δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, ‖v‖ ≤ T → ‖g n v - v‖ ≤ δ)
    (hgV : ∀ᶠ n in atTop, ∀ v ∈ V n, g n v ∈ U n) {a : ℝ} (ha : 0 < a)
    (hga : ∀ᶠ n in atTop, ∀ v ∈ V n, a * ‖v‖ ≤ ‖g n v‖) :
    BvMLik (Pb Xp Xp.η₀) (fun n v η ω => Xp.L n (g n v) η ω) (fun n => Xp.Z n Xp.η₀) (fun n => Xp.Γ n Xp.η₀) V H₁ := by
  -- (d3)
  obtain ⟨r, L, H₁', Hc, s, M', c', hH, hc⟩ := lkSupMatWithin_l2 hW hη hdv h2 h𝒰c hball hconv hcpt hη₀ hsub hc₁
    hspec h4 h5 hw hreg hbdd hN1 hE hC1 hmix hder
  have hd3 := unifQuadApproxOn_of_lkSupMatCondWithin_comp hX _ (by simp) hH hc
  -- the tail body on `Uₙ × H₁`
  have htail : TailHSBody C U H₁ :=
    lkTailHS_l2 hW hη h𝒰c hball hhull hcpt hconv hη₀ hsub hc₁ hspec h4 h5 hw hreg hbdd hN1 hE hC1
  have h0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n :=
    (hUball 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
  have h𝒰0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n :=
    (hball 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
  -- `|𝒦ₙ(0,η)| ≤ K` on `H`
  obtain ⟨ρ, hρ⟩ := hcpt.isBounded.subset_closedBall R.η₀
  have hK0 := klM_zero_abs_le_of_l2 hW hη h𝒰0 hconv (hη ▸ hη₀) (D := ρ)
    (fun η hη' => by have := hρ hη'; rwa [Metric.mem_closedBall, dist_eq_norm] at this) hc₁ hspec h5 hw hreg hbdd
    hN1
  have hK0₁ : ∃ K : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H₁, |C.klM n 0 η| ≤ K := by
    obtain ⟨K, hK⟩ := hK0
    exact ⟨K, hK.mono fun n hn η hη' => hn η (hsub hη')⟩
  have hkl₁ : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H₁, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u η := by
    obtain ⟨c, C', hc, hev⟩ := hkl
    exact ⟨c, C', hc, hev.mono fun n hn u hu η hη' => hn u hu η (hsub hη')⟩
  -- transport to the experiment `Xp`
  have hP : ∀ n, Pb Xp Xp.η₀ n = multivariateGaussian 0 (C.Sig n 0 C.η₀) := fun n => by
    simp only [Pb, hX.P_eq, hX.η₀_eq]
  have hL : Xp.L = C.logLik := hX.L_eq
  obtain ⟨c'', hc'', hd2c⟩ := MLEJets.MeanE.CovDataTail.d2_of_kl_tailHSBody C hkl₁ htail
  have hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      Pb Xp Xp.η₀ n {ω | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, Xp.L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε := by
    refine ⟨c'', hc'', fun ε hε => ?_⟩
    obtain ⟨T₀, hT⟩ := hd2c ε hε
    exact ⟨T₀, hT.mono fun n hn => by rw [hP, hL]; exact hn⟩
  have hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop,
      Pb Xp Xp.η₀ n {ω | ∃ η ∈ H₁, M < |Xp.L n 0 η ω|} ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := MLEJets.MeanE.CovDataTail.nuisBdd_of_tailHSBody C htail h0 hK0₁ ε hε
    exact ⟨M, hM.mono fun n hn => by rw [hP, hL]; exact hn⟩
  -- the score and the information
  have hZ : AsymptoticStats.BddP (Pb Xp Xp.η₀) (fun n ω => ‖Xp.Z n Xp.η₀ ω‖) := by
    obtain ⟨c, K, _, hev⟩ := hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have hsymm : ∀ᶠ n in atTop, (Xp.Γ n Xp.η₀).IsSymm := Eventually.of_forall fun n => by
    rw [show Xp.Γ n Xp.η₀ = _ from hX.isGaussianExper.Γ_eq n]
    exact AsymptoticStats.gInfo_transpose _ n
  obtain ⟨c, C', hc, hev⟩ := hEig
  exact bvmLik_comp_of_parts g hg0 hgc hgV ha hga hd3 hd2 hnuis hc hsymm hev hZ
end Generic

end MLEJets.Bridge

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Bridge MLEJets.DeriveSup MLEJets.HSAnalysis
open AsymptoticStats (UnifQuadApproxOn matCLM)
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MeanData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N] {m : ℕ → ℕ} {r₀ : ℕ} (D : MeanData m q N r₀) {Y : Type*} [MeasurableSpace Y]

/-- **The restricted posterior, reparametrised local coordinates**: `reml_bvm_of_l2` for `v ↦ L^A_n(gₙ(v), η)`. -/
theorem reml_bvm_comp_of_l2 {RA : L2Rep q N D.k Y} {VA : ∀ n, Matrix (Fin (D.k n)) (Fin (D.k n)) ℝ}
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
    {V : ℕ → Set (Fin q → ℝ)} (g : ℕ → (Fin q → ℝ) → (Fin q → ℝ)) (hg0 : ∀ n, g n 0 = 0)
    (hgc : ∀ T δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, ‖v‖ ≤ T → ‖g n v - v‖ ≤ δ)
    (hgV : ∀ᶠ n in atTop, ∀ v ∈ V n, g n v ∈ U n) {a : ℝ} (ha : 0 < a)
    (hga : ∀ᶠ n in atTop, ∀ v ∈ V n, a * ‖v‖ ≤ ‖g n v‖) :
    ∀ ξ : Fin r₀ → ℝ,
      BvMLik (fun n => D.meanExt.Pξ n ξ) (fun n v η y => D.meanExt.LA n (g n v) η y)
        (fun n ω => D.C.toExper.Z n D.C.toExper.η₀ (D.meanExt.noise n ξ ω))
        (fun n => D.C.toExper.Γ n D.C.toExper.η₀) V H₁ := by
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
  exact bvmLik_comp_of_parts g hg0 hgc hgV ha hga hd3 hd2 hnuis hc hsymm hev hZ
/-- `reml_bvm_comp_of_l2` for the **flat prior on `ξ`** (`MeanData.LFlat = LA`). -/
theorem flat_bvm_comp_of_l2 {RA : L2Rep q N D.k Y} {VA : ∀ n, Matrix (Fin (D.k n)) (Fin (D.k n)) ℝ}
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
    {V : ℕ → Set (Fin q → ℝ)} (g : ℕ → (Fin q → ℝ) → (Fin q → ℝ)) (hg0 : ∀ n, g n 0 = 0)
    (hgc : ∀ T δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, ‖v‖ ≤ T → ‖g n v - v‖ ≤ δ)
    (hgV : ∀ᶠ n in atTop, ∀ v ∈ V n, g n v ∈ U n) {a : ℝ} (ha : 0 < a)
    (hga : ∀ᶠ n in atTop, ∀ v ∈ V n, a * ‖v‖ ≤ ‖g n v‖) :
    ∀ ξ : Fin r₀ → ℝ,
      BvMLik (fun n => D.meanExt.Pξ n ξ) (fun n v η y => D.LFlat n (g n v) η y)
        (fun n ω => D.C.toExper.Z n D.C.toExper.η₀ (D.meanExt.noise n ξ ω))
        (fun n => D.C.toExper.Γ n D.C.toExper.η₀) V H₁ := by
  intro ξ
  rw [D.LFlat_eq_LA]
  exact D.reml_bvm_comp_of_l2 hW hη hdv h2 h𝒰c hball hUball hhull hconv hcpt hη₀ hsub hc₁ hspec h4 h5 hw hreg
    hbdd hN1 hE hC1 hmix hder hklA hop hEig g hg0 hgc hgV ha hga ξ

end MeanData

end MLEJets.MeanE
