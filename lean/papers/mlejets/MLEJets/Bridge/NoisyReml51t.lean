import MLEJets.Bridge.RemlConvL2_51t
import MLEJets.Bridge.P2NoisyF5
import MLEJets.Bridge.P2NoisyJoint
import MLEJets.Bridge.P2NoisyMleEta
import MLEJets.Bridge.L2RemlContr
import MLEJets.Bridge.MeanDprL2
import MLEJets.Bridge.P3ProfGridL2
import MLEJets.Bridge.CorRemlLaw51t
import MLEJets.Bridge.P2NoisyIE_51m

/-!
# `cor:reml` with measurement error (known smoothness, nuisance fixed at the truth)

* `P2CovData.l2Rep_intSymb`: the symbols of the noisy `L²` representation are integrable against `φₐφ_b`
  (side condition of the compression `L2Rep.contr`).
* `P1ScoreFamily.noisy_reml_fixed`: on the noisy model of `thm:part2`(b), for regressors `X` and contrasts `A`
  spanning `ker Xᵀ`, every REML and every profile maximiser over `Uₙ × {η₀}` satisfies
  `Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ⁻¹Zₙ(y - Xξ) + o_P(1)` under every `P_ξ`, from the hypotheses of `noisy_mle_fixed` (with (F5)
  derived as in `noisy_mle_fixed_paper'`), via `MeanData.reml_conv_of_l2` on the compressed representation.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P2CovData

variable {q r d : ℕ} {C : P2CovData q r d}

/-- **Integrable symbols of the noisy `L²` representation**: `r_{u,η}φₐφ_b ∈ L¹(ν)`, since on the field part
`r_{u,η}f₀ = F_{u,η} - f₀` is integrable (`integrable_symb_csBasis`), and the noise part is a finite sum. -/
theorem l2Rep_intSymb (B : C.RepBase)
    (DrE : ℕ → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ) (n : ℕ) (u : Fin q → ℝ) (η : P2Vec r) :
    (C.l2Rep B DrE D2rE Me).IntSymb n ((C.l2Rep B DrE D2rE Me).r n u η) := fun a b => by
  have hgm : AEStronglyMeasurable (fun ω => C.F n (WithLp.toLp 2 u) η ω / B.f0 ω - 1) volume :=
    ((C.F_int n _ η).1.aemeasurable.div B.f0_meas.aemeasurable).aestronglyMeasurable.sub
      aestronglyMeasurable_const
  have hgw : Integrable (fun ω => (C.F n (WithLp.toLp 2 u) η ω / B.f0 ω - 1) * B.f0 ω) volume := by
    have e : (fun ω => (C.F n (WithLp.toLp 2 u) η ω / B.f0 ω - 1) * B.f0 ω) =
        fun ω => C.F n (WithLp.toLp 2 u) η ω - B.f0 ω := by
      funext ω; field_simp [(B.f0_pos ω).ne']
    rw [e]; exact (C.F_int n _ η).sub B.f0_int
  refine integrable_sumMeas ?_ (integrable_natMeas _)
  exact L2Noisy.integrable_symb_csBasis (fun ω => (B.f0_pos ω).le) B.f0_meas hgm hgw _ _ a b

end P2CovData

namespace MeanData

open MLEJets.MeanE ProbabilityTheory

/-- **From the expansion under every `P_ξ` to the limit law under every `P_ξ`** (general): if every sequence with
`Tₙ = Γₙ⁻¹Zₙ + o_P(1)` under `P₀` attains the bound at `η₀` (`AttainsAt`), and `Γₙ` satisfies `EigBdd`, then an
estimator with a measurable `ϑ`-component and `ϑ̂ = Γₙ⁻¹Zₙ(y - Mξ) + o_P(1)` under `P_ξ` has the limit `N(0,Γ⁻¹)`
under `P_ξ` along every subsequence with `Γ_{φk} → Γ` (`Γ ≻ 0` from `EigBdd`). -/
theorem law_of_expand_51t {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {r₀ : ℕ}
    (D : MLEJets.MeanE.MeanData m q N r₀)
    (hatt : ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ,
      ConvP (Pb D.C.toExper D.C.toExper.η₀)
        (fun n ω => ‖T n ω - (D.C.toExper.Γ n D.C.toExper.η₀)⁻¹ *ᵥ D.C.toExper.Z n D.C.toExper.η₀ ω‖) →
      AttainsAt D.C.toExper T D.C.toExper.η₀)
    (hEig : EigBdd fun n => D.C.toExper.Γ n D.C.toExper.η₀) (ξ : Fin r₀ → ℝ)
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N}
    (hexp : ConvP (fun n => D.meanExt.Pξ n ξ)
      (fun n ω => ‖(S n ω).1 - (D.C.toExper.Γ n D.C.toExper.η₀)⁻¹ *ᵥ
        D.C.toExper.Z n D.C.toExper.η₀ (D.meanExt.noise n ξ ω)‖))
    (hSm : ∀ n, Measurable fun ω => (S n ω).1) :
    ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
      Tendsto (fun k => D.C.toExper.Γ (φ k) D.C.toExper.η₀) atTop (𝓝 Γ) →
      TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
        (fun k => D.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹) := by
  intro φ Γ hφ hΓ
  have hΓpd : Γ.PosDef := by
    refine posDef_of_tendsto_coercive (A := fun k => D.C.toExper.Γ (φ k) D.C.toExper.η₀)
      (Eventually.of_forall fun k => ?_) hΓ ?_
    · rw [show D.C.toExper.Γ (φ k) D.C.toExper.η₀ = _ from
        (CovData.isCovExper_toExper _).isGaussianExper.Γ_eq (φ k)]
      exact AsymptoticStats.gInfo_transpose _ (φ k)
    · obtain ⟨c, C, hc, hev⟩ := hEig
      exact ⟨c, hc, hφ.tendsto_atTop.eventually (hev.mono fun n hn x => (hn x).1)⟩
  set T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ := fun n Y => (S n (D.shift n ξ Y)).1 with hTdef
  have hP0 : (fun n => D.C.toExper.P n 0 D.C.toExper.η₀) = fun n => D.Pξ n 0 := by
    funext n; rw [D.Pξ_zero]; rfl
  have hmap : (fun n => D.Pξ n ξ) = fun n => (D.Pξ n 0).map (D.shift n ξ) :=
    funext fun n => D.Pξ_eq_map n ξ
  have hT : ConvP (Pb D.C.toExper D.C.toExper.η₀)
      (fun n ω => ‖T n ω - (D.C.toExper.Γ n D.C.toExper.η₀)⁻¹ *ᵥ D.C.toExper.Z n D.C.toExper.η₀ ω‖) := by
    have h1 : ConvP (fun n => (D.Pξ n 0).map (D.shift n ξ))
        (fun n ω => ‖(S n ω).1 - (D.C.toExper.Γ n D.C.toExper.η₀)⁻¹ *ᵥ
          D.C.toExper.Z n D.C.toExper.η₀ (D.meanExt.noise n ξ ω)‖) := by
      rw [← hmap]; exact hexp
    have h2 := (convP_map_iff (fun n => D.shift n ξ)).1 h1
    show ConvP (fun n => D.C.toExper.P n 0 D.C.toExper.η₀) _
    rw [hP0]
    have e : (fun n ω => ‖(S n (D.shift n ξ ω)).1 - (D.C.toExper.Γ n D.C.toExper.η₀)⁻¹ *ᵥ
        D.C.toExper.Z n D.C.toExper.η₀ (D.meanExt.noise n ξ (D.shift n ξ ω))‖) =
        fun n Y => ‖T n Y - (D.C.toExper.Γ n D.C.toExper.η₀)⁻¹ *ᵥ D.C.toExper.Z n D.C.toExper.η₀ Y‖ := by
      funext n Y
      simp [hTdef, MLEJets.MeanE.MeanData.meanExt_noise, MLEJets.MeanE.MeanData.shift_apply]
    rw [e] at h2
    exact h2
  have hTm : ∀ n, AEMeasurable (T n) (D.C.toExper.P n 0 D.C.toExper.η₀) := fun n =>
    ((hSm n).comp (D.shift n ξ).measurable).aemeasurable
  have hb := hatt T hT (fun n u => (CovData.isCovExper_toExper _).isProbabilityMeasure_all n u _) hTm φ Γ hφ hΓ
    hΓpd 0
  have e2 : (fun k => D.C.toExper.P (φ k) (0 : EuclideanSpace ℝ (Fin q)).ofLp D.C.toExper.η₀) =
      fun k => D.Pξ (φ k) 0 :=
    funext fun k => congrFun hP0 (φ k)
  have h3 : TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
      (fun k => (D.Pξ (φ k) 0).map (D.shift (φ k) ξ)) (multivariateGaussian 0 Γ⁻¹) := by
    refine (tendstoInDistribution_map_equiv_iff (fun k => D.shift (φ k) ξ)).2 ?_
    simp only [e2, sub_zero] at hb
    exact hb
  convert h3 using 1
  exact funext fun k => D.Pξ_eq_map (φ k) ξ

end MeanData

open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module MLEJets.MeanE

noncomputable section

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The compressed noisy representation of the contrast data** `Rᴬ = (noisyRepM).contr Q`,
`Q = (AᵀΣ₀A)^{-1/2}AᵀW` (`QQᵀ = I`). -/
noncomputable abbrev noisyRepA {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ)
    (hX : ∀ n, Function.Injective (X n).mulVec) (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    L2Rep (q + 1) (P2Vec r) k ((E × Fin 2) ⊕ ℕ) :=
  (P.noisyRepM K x Δ hΔ σ0sq hσ).contr
    (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) (P.noisyBase K x Δ hΔ σ0sq hσ).W)
    (contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) (P.noisyRepM_whitens K x Δ hΔ σ0sq hσ) rfl)

/-- **`cor:reml` with measurement error, nuisance fixed at the truth** (see the module docstring). Hypotheses: those
of `noisy_mle_fixed` ((V3) for `Δ`, designs in a bounded set, the parameter sets inside `noisyU`, `ass:identeps` at
`η₀` (`hkl`), `EigBdd Γₙ(η₀)`), `d ≥ 1`, and regressors `X` (injective) with contrasts `A` spanning `ker Xᵀ`
(`kₙ + r₀ = Kₙ`). -/
theorem noisy_reml_fixed [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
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
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U {P.η0} S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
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
  have hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a z, (P.noisyRepM K x Δ hΔ σ0sq hσ).M n a z ≤ ε := by
    intro ε hε
    have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
    have hB : 0 < P.nCs * max 1 σ0sq⁻¹ + 1 := by positivity
    have hev : ∀ a, ∀ᶠ n in atTop, Δ n a < ε / (P.nCs * max 1 σ0sq⁻¹ + 1) := fun a =>
      (hΔ0 a).eventually (gt_mem_nhds (div_pos hε hB))
    filter_upwards [Filter.eventually_all.2 hev] with n hn a z
    show P.nCs * (Δ n a * P.noisyEnv σ0sq n a z) ≤ ε
    have h1 : P.noisyEnv σ0sq n a z ≤ max 1 σ0sq⁻¹ := P.noisyEnv_le σ0sq n a z
    have h2 : 0 ≤ P.noisyEnv σ0sq n a z := P.noisyEnv_nonneg hσ n a z
    have h3 : Δ n a * P.noisyEnv σ0sq n a z ≤ Δ n a * max 1 σ0sq⁻¹ :=
      mul_le_mul_of_nonneg_left h1 (hΔ n a).le
    have h4 : P.nCs * (Δ n a * max 1 σ0sq⁻¹) ≤ (P.nCs * max 1 σ0sq⁻¹ + 1) * Δ n a := by
      nlinarith [(hΔ n a).le, le_max_left (1 : ℝ) σ0sq⁻¹]
    have h5 : (P.nCs * max 1 σ0sq⁻¹ + 1) * Δ n a ≤ ε := by
      have := hn a
      rw [lt_div_iff₀ hB] at this
      linarith
    calc P.nCs * (Δ n a * P.noisyEnv σ0sq n a z) ≤ P.nCs * (Δ n a * max 1 σ0sq⁻¹) :=
          mul_le_mul_of_nonneg_left h3 hCs
      _ ≤ ε := h4.trans h5
  have hdadm := Dm.dAdm_Dpr_ev_l2 hWf rfl hc₁ hspecF (P.noisyRepM_hE K x Δ hΔ σ0sq hσ)
    (P.noisyRepM_bddOn K x Δ hΔ σ0sq hσ) hM hball hUsub
  exact Dm.reml_conv_of_l2 hWA rfl hdv h2A (P.noisyU_convex Δ σ0sq hσ) hball hUball hhull (convex_singleton _)
    isCompact_singleton rfl subset_rfl hc₁ hspecA h4A h5A
    (P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).hW_zero (P.noisyRepM_regEnv K x Δ hΔ σ0sq hσ)
    (P.noisyRepM_bddOn K x Δ hΔ σ0sq hσ) ((P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).hN1on_singleton _ _)
    (P.noisyRepM_hE K x Δ hΔ σ0sq hσ) (P.noisyRepM_hC1on K x Δ hΔ σ0sq hσ)
    ((P.noisyRepA K x Δ hΔ σ0sq hσ X hX Ac hspan hk).hNmixOn_singleton _ _)
    (P.noisyRepM_regDer K x Δ hΔ σ0sq hσ) hklA hop hEig (mem_singleton _) (AsymptoticStats.Contig.refl _) hdadm

/-- **`cor:reml` with measurement error, nuisance maximised jointly over `H`** (`H ⊆ H'` compact convex, `η₀ ∈ H`).
Hypotheses: those of `noisy_mle_joint` (incl. `hJ`, `ass:score`(a) jointly `C²`, and `ass:identeps` on `Uₙ × H`), and
as in `noisy_reml_fixed` otherwise: those of `noisy_mle_fixed` ((V3) for `Δ`, designs in a bounded set, the parameter sets inside `noisyU`, `ass:identeps` at
`η₀` (`hkl`), `EigBdd Γₙ(η₀)`), `d ≥ 1`, and regressors `X` (injective) with contrasts `A` spanning `ker Xᵀ`
(`kₙ + r₀ = Kₙ`). -/
theorem noisy_reml_joint [Nontrivial E] {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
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
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U H S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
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
  have hM : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a z, (P.noisyRepM K x Δ hΔ σ0sq hσ).M n a z ≤ ε := by
    intro ε hε
    have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
    have hB : 0 < P.nCs * max 1 σ0sq⁻¹ + 1 := by positivity
    have hev : ∀ a, ∀ᶠ n in atTop, Δ n a < ε / (P.nCs * max 1 σ0sq⁻¹ + 1) := fun a =>
      (hΔ0 a).eventually (gt_mem_nhds (div_pos hε hB))
    filter_upwards [Filter.eventually_all.2 hev] with n hn a z
    show P.nCs * (Δ n a * P.noisyEnv σ0sq n a z) ≤ ε
    have h1 : P.noisyEnv σ0sq n a z ≤ max 1 σ0sq⁻¹ := P.noisyEnv_le σ0sq n a z
    have h2 : 0 ≤ P.noisyEnv σ0sq n a z := P.noisyEnv_nonneg hσ n a z
    have h3 : Δ n a * P.noisyEnv σ0sq n a z ≤ Δ n a * max 1 σ0sq⁻¹ :=
      mul_le_mul_of_nonneg_left h1 (hΔ n a).le
    have h4 : P.nCs * (Δ n a * max 1 σ0sq⁻¹) ≤ (P.nCs * max 1 σ0sq⁻¹ + 1) * Δ n a := by
      nlinarith [(hΔ n a).le, le_max_left (1 : ℝ) σ0sq⁻¹]
    have h5 : (P.nCs * max 1 σ0sq⁻¹ + 1) * Δ n a ≤ ε := by
      have := hn a
      rw [lt_div_iff₀ hB] at this
      linarith
    calc P.nCs * (Δ n a * P.noisyEnv σ0sq n a z) ≤ P.nCs * (Δ n a * max 1 σ0sq⁻¹) :=
          mul_le_mul_of_nonneg_left h3 hCs
      _ ≤ ε := h4.trans h5
  have hdadm := Dm.dAdm_Dpr_ev_l2 hWf rfl hc₁ hspecF (P.noisyRepM_hE_H K x Δ hΔ σ0sq hσ hH)
    (P.noisyRepM_bddOn_H K x Δ hΔ σ0sq hσ hH) hM hball hUsub
  exact Dm.reml_conv_of_l2 hWA rfl hdv h2A (P.noisyU_convex Δ σ0sq hσ) hball hUball hhull hHv hHc hη₀ subset_rfl
    hc₁ hspecA h4A h5A (P.noisyRepM_hW K x Δ hΔ σ0sq hσ hd) (P.noisyRepM_regEnvN K x Δ hΔ σ0sq hσ)
    (P.noisyRepM_bddOn_H K x Δ hΔ σ0sq hσ hH) (P.noisyRepM_hN1on K x Δ hΔ σ0sq hσ hH)
    (P.noisyRepM_hE_H K x Δ hΔ σ0sq hσ hH) (P.noisyRepM_hC1on_H K x Δ hΔ σ0sq hσ hJ hH)
    (P.noisyRepM_hNmixOn K x Δ hΔ σ0sq hσ hJ hH) (P.noisyRepM_regDer_H K x Δ hΔ σ0sq hσ hH) hklA hop hEig hη₀
    (AsymptoticStats.Contig.refl _) hdadm

section Paper

open Metric

include hσ in
/-- **`cor:reml` with measurement error (`thm:part2`(b), `ass:identeps`), nuisance fixed at the truth, from the paper's
conditions**: the hypotheses of `noisy_mle_fixed_paper'` (natural norming `Δₙ = diag(Iₙ)^{-1/2}` of the truth, the
parameter set `Θ × σ₀²[e^{-1/2},e^{1/2}]` in local coordinates, `ass:identeps` at `η₀`) and regressors/contrasts:
every REML and every profile maximiser over `noisyLocSet Θ × {η₀}` satisfies
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ⁻¹Zₙ(y - Xξ) + o_P(1)` under every `P_ξ`. -/
theorem noisy_reml_fixed_paper (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {P.η0} S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  have hEig := P.noisy_eigBdd_eta K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD P.η0_mem
    hslow hdiff hgrad hbl hgr
  exact P.noisy_reml_fixed K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE
    (P.balls_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ) (P.cubeHull_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU)
    hkl hEig X hX Ac hspan hk

include hσ in
/-- **`cor:reml` with measurement error (`thm:part2`(b), `ass:identeps`), nuisance maximised jointly over `H`, from the
paper's conditions** (`H ⊆ H'` compact convex with `η₀ ∈ H`; `hJ`: `ass:score`(a), `log f` jointly `C²`): the hypotheses of `noisy_mle_fixed_paper'` (natural norming `Δₙ = diag(Iₙ)^{-1/2}` of the truth, the
parameter set `Θ × σ₀²[e^{-1/2},e^{1/2}]` in local coordinates, `ass:identeps` on the parameter set × `H`) and regressors/contrasts:
every REML and every profile maximiser over `noisyLocSet Θ × H` satisfies
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ⁻¹Zₙ(y - Xξ) + o_P(1)` under every `P_ξ`. -/
theorem noisy_reml_joint_paper {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) H S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  have hEig := P.noisy_eigBdd_eta K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD P.η0_mem
    hslow hdiff hgrad hbl hgr
  exact P.noisy_reml_joint K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hJ hHc hHv hη₀ hH hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE
    (P.balls_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ) (P.cubeHull_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU)
    hkl hEig X hX Ac hspan hk

include hσ in
/-- **`cor:reml` with measurement error, limit law "whatever `ξ`"** (nuisance fixed at the truth): with the
hypotheses of `noisy_reml_fixed_paper`, every REML / profile maximiser with a measurable `ϑ^ε`-component satisfies
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) ⇒ N(0,Γ⁻¹)` under every `P_ξ = N(Xξ, Σₙ(ϑ₀,η₀))`, along every subsequence with `Γ_{φk} → Γ` (`Γ ≻ 0` derived). -/
theorem noisy_reml_law_fixed_paper (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {P.η0} S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  intro Dm ξ G hG S hS hSm
  have hexp := P.noisy_reml_fixed_paper K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD
    hΘ hΘU hkl X hX Ac hspan hk ξ G hG S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  have hEig := P.noisy_eigBdd_eta K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD P.η0_mem
    hslow hdiff hgrad hbl hgr
  exact MeanData.law_of_expand_51t Dm (fun T hT => P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq)
    (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn)
    hΔ0 hnJ hnE P.η0_mem hT) hEig ξ hexp hSm

include hσ in
/-- **`cor:reml` with measurement error, limit law "whatever `ξ`"** (nuisance maximised jointly over `H`): with the
hypotheses of `noisy_reml_joint_paper`, every REML / profile maximiser with a measurable `ϑ^ε`-component satisfies
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) ⇒ N(0,Γ⁻¹)` under every `P_ξ = N(Xξ, Σₙ(ϑ₀,η₀))`, along every subsequence with `Γ_{φk} → Γ` (`Γ ≻ 0` derived). -/
theorem noisy_reml_law_joint_paper {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) H S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  intro Dm ξ G hG S hS hSm
  have hexp := P.noisy_reml_joint_paper K x σ0sq hσ hJ hHc hHv hη₀ hH hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD
    hΘ hΘU hkl X hX Ac hspan hk ξ G hG S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  have hEig := P.noisy_eigBdd_eta K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD P.η0_mem
    hslow hdiff hgrad hbl hgr
  exact MeanData.law_of_expand_51t Dm (fun T hT => P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq)
    (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn)
    hΔ0 hnJ hnE P.η0_mem hT) hEig ξ hexp hSm

end Paper

section PaperIE

open Metric

include hσ in
/-- **`cor:reml` with measurement error (`thm:part2`(b), `ass:identeps`), nuisance fixed at the truth, from the paper's
conditions, on every design whose information is as large as the model allows** (`JetInfoLower`, as `part2_b_infoeps_51m`): the hypotheses of `noisy_mle_fixed_paper'` (natural norming `Δₙ = diag(Iₙ)^{-1/2}` of the truth, the
parameter set `Θ × σ₀²[e^{-1/2},e^{1/2}]` in local coordinates, `ass:identeps` at `η₀`) and regressors/contrasts:
every REML and every profile maximiser over `noisyLocSet Θ × {η₀}` satisfies
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ⁻¹Zₙ(y - Xξ) + o_P(1)` under every `P_ξ`. -/
theorem noisy_reml_fixed_paper_IE (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hjetη : ∀ η (hη : η ∈ P.H'), (P.rebase hη).JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {P.η0} S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE K x σ0sq hσ hd hγd hK hjet hjetη hD hxD P.η0_mem
  exact P.noisy_reml_fixed K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE
    (P.balls_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ) (P.cubeHull_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU)
    hkl hEig X hX Ac hspan hk

include hσ in
/-- **`cor:reml` with measurement error (`thm:part2`(b), `ass:identeps`), nuisance maximised jointly over `H`, from the
paper's conditions, on every design whose information is as large as the model allows** (`JetInfoLower`) (`H ⊆ H'` compact convex with `η₀ ∈ H`; `hJ`: `ass:score`(a), `log f` jointly `C²`): the hypotheses of `noisy_mle_fixed_paper'` (natural norming `Δₙ = diag(Iₙ)^{-1/2}` of the truth, the
parameter set `Θ × σ₀²[e^{-1/2},e^{1/2}]` in local coordinates, `ass:identeps` on the parameter set × `H`) and regressors/contrasts:
every REML and every profile maximiser over `noisyLocSet Θ × H` satisfies
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ⁻¹Zₙ(y - Xξ) + o_P(1)` under every `P_ξ`. -/
theorem noisy_reml_joint_paper_IE {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hjetη : ∀ η (hη : η ∈ P.H'), (P.rebase hη).JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) H S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE K x σ0sq hσ hd hγd hK hjet hjetη hD hxD P.η0_mem
  exact P.noisy_reml_joint K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hJ hHc hHv hη₀ hH hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE
    (P.balls_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ) (P.cubeHull_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU)
    hkl hEig X hX Ac hspan hk

include hσ in
/-- **`cor:reml` with measurement error, limit law "whatever `ξ`"** (nuisance fixed at the truth): with the
hypotheses of `noisy_reml_fixed_paper`, every REML / profile maximiser with a measurable `ϑ^ε`-component satisfies
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) ⇒ N(0,Γ⁻¹)` under every `P_ξ = N(Xξ, Σₙ(ϑ₀,η₀))`, along every subsequence with `Γ_{φk} → Γ` (`Γ ≻ 0` derived). -/
theorem noisy_reml_law_fixed_paper_IE (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hjetη : ∀ η (hη : η ∈ P.H'), (P.rebase hη).JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
      (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {P.η0} S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  intro Dm ξ G hG S hS hSm
  have hexp := P.noisy_reml_fixed_paper_IE K x σ0sq hσ hU hd hγd hK hjet hjetη hD hxD
    hΘ hΘU hkl X hX Ac hspan hk ξ G hG S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE K x σ0sq hσ hd hγd hK hjet hjetη hD hxD P.η0_mem
  exact MeanData.law_of_expand_51t Dm (fun T hT => P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq)
    (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn)
    hΔ0 hnJ hnE P.η0_mem hT) hEig ξ hexp hSm

include hσ in
/-- **`cor:reml` with measurement error, limit law "whatever `ξ`"** (nuisance maximised jointly over `H`): with the
hypotheses of `noisy_reml_joint_paper`, every REML / profile maximiser with a measurable `ϑ^ε`-component satisfies
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) ⇒ N(0,Γ⁻¹)` under every `P_ξ = N(Xξ, Σₙ(ϑ₀,η₀))`, along every subsequence with `Γ_{φk} → Γ` (`Γ ≻ 0` derived). -/
theorem noisy_reml_law_joint_paper_IE {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hjetη : ∀ η (hη : η ∈ P.H'), (P.rebase hη).JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) H S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  intro Dm ξ G hG S hS hSm
  have hexp := P.noisy_reml_joint_paper_IE K x σ0sq hσ hJ hHc hHv hη₀ hH hU hd hγd hK hjet hjetη hD hxD
    hΘ hΘU hkl X hX Ac hspan hk ξ G hG S hS
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hEig := P.noisy_eigBdd_eta_IE K x σ0sq hσ hd hγd hK hjet hjetη hD hxD P.η0_mem
  exact MeanData.law_of_expand_51t Dm (fun T hT => P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq)
    (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn)
    hΔ0 hnJ hnE P.η0_mem hT) hEig ξ hexp hSm

end PaperIE

end P1ScoreFamily

end

end MLEJets.Bridge
