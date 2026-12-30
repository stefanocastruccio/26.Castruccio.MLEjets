import MLEJets.NlBetaQuD3
import MLEJets.Bridge.P1TruncTailEta0
import MLEJets.Bridge.L2InfoUnifL4
import MLEJets.Bridge.L2ScoreUnifL4
import MLEJets.DeriveScoreWithin

/-!
# `thm:lk-main` (`LikThm`, all parts) for the noiseless data with unknown smoothness, nuisance known

For the Gaussian experiment of the noiseless data in centred coordinates (`p1CovC`, norming
`Δ = diag(Iₙ)^{-1/2}`, divergence atoms the Gaussian divergences) and the representation `repQ`/51i
with the nuisance set `H = {η₀}`, every part of the library's likelihood theorem `LikThm` is proved:

* (a), (a)-minimax, (c1)–(c5) from `GaussCond0` and `NuisCondEigen` at `η₀`, both obtained from the local hypotheses
  `Local` of the skeleton through the unbounded-envelope `L²` representation (`L2Rep.nuisCondEigen_base_L4`);
* (b) (one-step estimator) from the uniform score expansion `L2Rep.scoreUnifHS_L4` and the uniform information
  approximation `L2Rep.infoField_unif_L4` at `η₀` (`lkB_of_cov_within`);
* (d1) from `likD1Eta0_of_cov` (every admissible `H₁` is `{η₀}`), (d3) `lkD3_repQ_eta0`, Step 1
  `lkKLMat_repQ_eta0`, Step 2 `P1CovData.lkFarChaos_tr_eta0`;
* (f), (f) with a far region (Bernstein–von Mises) from (d3), (d2) (`lkD2_of_cov_far`) and the trivial nuisance
  bound (`Lₙ(0,η₀) = 0`).

* **`likThm_repQ_eta0`**; `likD1_repQ_eta0`, `likNear_repQ_eta0` (the parts used by `prop:qumle`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`NuisCondEigen` and `GaussCond0` at `η₀` from the skeleton's local hypotheses** (`Local`) of `repQ` with
`H = {η₀}`. -/
theorem nuis_gauss_of_local (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (w : Fin q → E → ℝ)
    (hw : ∀ j, Measurable (w j)) (b : ℕ → ℝ) (RΘ CF BH : ℝ) (Θc : Set (Fin q → ℝ))
    (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ)
    (hloc : Local ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
      (P.repQ L Kd x Δ Wh D2ℓ w b RΘ CF BH Θc {P.η0} kl₁ kl₂)) :
    ((P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))).LocalM ∧
    ((P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))).RegL4 ∧
    NuisCondEigen ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) P.η0 ∧
    GaussCond0 ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) := by
  obtain ⟨h2, -, h4, hE⟩ := hloc
  have hMm : ∀ n a, Measurable (P.MeC w L Δ b (CsN RΘ CF BH) n a) := fun n a =>
    P.measurable_MeC w hw L Δ b _ n a
  have hLM : ((P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ)
      (P.MeC w L Δ b (CsN RΘ CF BH))).LocalM :=
    ⟨P1CovData.l2_HF2_of_tr Wh h2, (P1CovData.l2_HF4_of_tr Wh hMm h4).1,
      fun T => P1CovData.l2_HE_of_tr Wh (hE T)⟩
  have hR := P1CovData.l2_regL4_of_tr Wh hMm (fun n a => P.DrC_meas L Δ n P.η0 a) h4
  have hdv := P.isDeriv_p1CovC L Kd x Δ hx
  have hW := L2Rep.whitensAt_of_whitensCov (P1CovData.l2Rep_whitens (C := P.p1CovC L Kd x Δ) (Wh := Wh)
    (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH)))
  have hη := L2Rep.nuisCondEigen_base_L4 (C := (P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ)
    (P.DrC L Δ)) hdv hW rfl hLM hR
  exact ⟨hLM, hR, hη, ⟨hη.lan, hη.hlind⟩⟩

set_option quotPrecheck false in
set_option hygiene false in
local notation "ΔΔ" => NlBetaFamily.ΔP P L Kd x hx
set_option quotPrecheck false in
set_option hygiene false in
local notation "CC" => ((NlBetaFamily.p1CovC P L Kd x ΔΔ).toCovData hx (NlBetaFamily.p1CovC_pos P L Kd x ΔΔ)
  (NlBetaFamily.DrC P L ΔΔ))
set_option quotPrecheck false in
set_option hygiene false in
local notation "XX" => (CC).toExper
set_option quotPrecheck false in
set_option hygiene false in
local notation "WW" => (fun j => GaussianLean.R1.wP (γ j))
set_option quotPrecheck false in
set_option hygiene false in
local notation "RR" => NlBetaFamily.repQ P L Kd x ΔΔ Wh D2ℓ WW (cutP (2 * C0) L) RΘ CF BH Θc {P.η0}
  (NlBetaFamily.klG1 P L Kd x hx) (NlBetaFamily.klG2 P L Kd x hx)

/-- **`thm:lk-main` (`LikThm`, every part) for the noiseless data with the nuisance known** (`H = {η₀}`), for the
representation `repQ` with the paper's norming, cut `2C₀/Lₙ` and the Gaussian divergences. Inputs: measurable
weights, the `C²` clause of Assumption F at `η₀` on `Θ_c` (`hD2`, `hD2c`) and `ϑ(n,u) ∈ Θ_c` on every ball. -/
theorem likThm_repQ_eta0 [MeasurableSpace (P2Vec r)] (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (C0 RΘ CF BH : ℝ)
    (Θc : Set (Fin q → ℝ))
    (hD2 : ∀ θ ∈ Θc, ∀ ω b', HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single b' 1)) (D2ℓ θ P.η0 ω b') θ)
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : Fin q → ℝ) T,
      P.cptN L (P.ΔP L Kd x hx) n u ∈ Θc)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (Kd n))) q (P2Vec r)) :
    LikThm ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc {P.η0}
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)) O := by
  have hX : IsCovExper XX CC := CovData.isCovExper_toExper _
  have hwm : ∀ j, Measurable (fun ω : E => GaussianLean.R1.wP (γ j) ω) := fun j => (measurable_const.add measurable_norm).pow_const _
  have hMm : ∀ n a, Measurable (P.MeC WW L ΔΔ (cutP (2 * C0) L) (CsN RΘ CF BH) n a) := fun n a =>
    P.measurable_MeC WW hwm L ΔΔ _ _ n a
  have hd3 : LkD3 XX RR := P.lkD3_repQ_eta0 L Kd x ΔΔ hx Wh D2ℓ WW hwm (cutP (2 * C0) L) RΘ CF BH Θc
    (P.klG1 L Kd x hx) (P.klG2 L Kd x hx) hD2 hD2c hball
  have hkl : LkKLMat XX RR CC := P.lkKLMat_repQ_eta0 L Kd x hx Wh D2ℓ γ C0 RΘ CF BH Θc
  have hfarC : LkFarChaos XX RR CC := P1CovData.lkFarChaos_tr_eta0 (P.p1CovC L Kd x ΔΔ) hx
    (P.p1CovC_pos L Kd x ΔΔ) Wh (P.DrC L ΔΔ) (P.D2rN D2ℓ L ΔΔ) (P.MeC WW L ΔΔ (cutP (2 * C0) L) (CsN RΘ CF BH))
    (P.calU L ΔΔ Θc (cutP (2 * C0) L)) (P.klG1 L Kd x hx) (P.klG2 L Kd x hx) hMm
  have hd2 : LkD2 XX RR := lkD2_of_cov_far hX hkl hfarC
  have hnuis : LkNuisBdd XX RR := by
    intro U 𝒰 H H₁ hA ε hε
    refine ⟨0, Eventually.of_forall fun n => le_trans (le_of_eq ?_) bot_le⟩
    refine measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun ω hω => ?_)
    obtain ⟨η, hη, hlt⟩ := hω
    have hη0 : η = P.η0 := hA.2.2.2.2.2.2.2.2.2.2 η hη
    subst hη0
    have h0 : (XX).L n 0 P.η0 ω = 0 := (CC).logLik_zero_η₀ n ω
    rw [h0, abs_zero] at hlt
    exact lt_irrefl _ hlt
  -- the local facts at `η₀`
  have hlocal := fun hloc => P.nuis_gauss_of_local L Kd x ΔΔ hx Wh D2ℓ WW hwm (cutP (2 * C0) L) RΘ CF BH Θc
    (P.klG1 L Kd x hx) (P.klG2 L Kd x hx) hloc
  have hcond : ∀ η, HypC XX RR η → NuisCondEigen CC η := fun η hH => by
    have hη0 : η = P.η0 := hH.2.2.2.2
    subst hη0
    exact (hlocal hH.1).2.2.1
  have hdv := P.isDeriv_p1CovC L Kd x ΔΔ hx
  have hW := L2Rep.whitensAt_of_whitensCov (P1CovData.l2Rep_whitens (C := P.p1CovC L Kd x ΔΔ) (Wh := Wh)
    (P.DrC L ΔΔ) (P.D2rN D2ℓ L ΔΔ) (P.MeC WW L ΔΔ (cutP (2 * C0) L) (CsN RΘ CF BH)))
  have hc1 : ∀ i j, Tendsto (fun n => (CC).info n P.η0 i j - (CC).info n (CC).η₀ i j) atTop (𝓝 0) :=
    fun i j => tendsto_const_nhds.congr fun n => (sub_self _).symm
  have hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a y, ContinuousOn
      (fun u => ((P.p1CovC L Kd x ΔΔ).l2Rep Wh (P.DrC L ΔΔ) (P.D2rN D2ℓ L ΔΔ)
        (P.MeC WW L ΔΔ (cutP (2 * C0) L) (CsN RΘ CF BH))).D2r n a u P.η0 y) (closedBall 0 T) := fun T =>
    (hball T).mono fun n hn a y => P.continuousOn_D2rN D2ℓ L ΔΔ n a hn hD2 hD2c y.1
  have hb : LkB XX RR := by
    refine lkB_of_cov_within (s := (q : ℝ) + 2) hX (fun ηs hs => ?_) (fun ηs hs => ?_) (fun η hη T hT => ?_)
    · have hη0 : ηs = P.η0 := hs.2.2.2.2
      subst hη0
      obtain ⟨hLM, hR, hη, -⟩ := hlocal hs.1
      exact (L2Rep.scoreUnifHS_L4 hX hdv hW hLM hR hC2 hη hc1).toWithin
    · have hη0 : ηs = P.η0 := hs.2.2.2.2
      subst hη0
      obtain ⟨hLM, hR, -, -⟩ := hlocal hs.1
      intro T ε hε
      filter_upwards [L2Rep.infoField_unif_L4 hdv hW hLM hR hc1 T ε hε] with n hn u hu i j
      exact hn u hu i j
    · have hη0 : η = P.η0 := hη.2.2.2.2
      subst hη0
      exact hT
  exact
    { a := fun hloc => partA_of_cov hX (hlocal hloc).2.2.2
      a_lam := fun hloc => lamAt_η₀_of_cov hX (hlocal hloc).2.2.2
      b := hb
      c1 := fun η hH => c1_of_cov_eigen hX (hlocal hH.1).2.2.2 (hcond η hH) RR hH
      c2 := fun η hH => c2_of_cov_eigen hX (hcond η hH) RR hH
      c3 := fun η hH => c3_of_cov_eigen hX (hcond η hH)
      c4 := fun η hH => c4_of_cov_eigen hX (hcond η hH) RR hH
      c5 := fun ηs η hHs hH T hT =>
        have hT' := c5_of_cov_eigen hX (hcond ηs hHs) (hcond η hH) RR hHs hH T hT
        ⟨hT', c5_attains_of_cov_eigen hX (hlocal hH.1).2.2.2 (hcond η hH) RR hH hT'⟩
      d1 := fun U 𝒰 H H₁ hA D hD S hS => by
        have hH₁ : H₁ = {P.η0} := hA.1.2.2.2.2.2.2.2.2.2.2.subset_singleton_iff.1
          (hA.1.2.2.2.2.2.2.2.2.1.trans fun η hη => hA.2.2.2.2.2.2.2.2.2.2 η hη)
        exact (likD1Eta0_of_cov (O := O) hX hd3 hkl hfarC).d1 U 𝒰 H H₁ hA (by rw [hH₁]; rfl) D hD S hS
      f := lkF_of_cov hX hd3 hd2 hnuis
      f_far := lkFFar_of_cov hX hd3 hd2 hnuis }

end NlBetaFamily

end MLEJets.NlBeta
