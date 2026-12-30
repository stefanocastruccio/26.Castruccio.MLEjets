import MLEJets.Bridge.CorReml51v
import MLEJets.NlBetaQuTail51o
import MLEJets.Bridge.P1PropQumle51oRem
import MLEJets.Bridge.P1CorVerifyDQumleConcrete
import MLEJets.Bridge.P1RemlContrL2

/-!
# the `L⁴` inputs of `prop_qureml_qu_of_contrL4_51v` for `R = repQ`'s `L²` representation

* `NlBetaFamily.repQL2`: the `L²(f₀dω)` representation `(p1CovC ..).l2Rep Wh DrC D2rN MeC` underlying `repQ`.
* `NlBetaFamily.repQL2_joint`: the joint `(u,η)`-derivative facts of `repQL2` (the field `GηC`, its envelope `KηC`,
  measurability, `∫K_η²Π` bounded, continuity of `D_r`, `Gη`, the nuisance transfer `∫(r_{u,η} − r_{u,η₀})²Π ≤ C`),
  on any `𝒰ₙ × H_a` mapped into `𝒰(Θ_c,bₙ) × H`. These are the facts proved inside `lkTailHS_repQ_nuis` (51o),
  exported as a standalone lemma (same proof).
* `NlBetaFamily.prop_qureml_qu_paper_51x_rem`: `prop:qureml` on quasi-uniform designs with `R := repQL2`; all
  `L⁴` hypotheses of the full-data representation derived from the paper-level data of `nlbetaN_near_paper`
  (`l2_HF4_of_tr`, `l2_HE_of_tr`, `l2_localM_of_tr`, `l2_regL4_of_tr`, `l2Rep_intSymb`, `repQL2_joint`), (K) on
  `𝒰(Θ_n,C₀/Lₙ) × H` from (K) at `η₀` by `lkKLMat_repQ_SB`, `EigBdd` from (F4) and `info_scale`. Named inputs: (K)
  at `η₀` for the full data (`HK` of `repQ`, the conclusion of `prop:kl-ID`), and `ContrNuisRem` on `H₁`.
* `NlBetaFamily.prop_qureml_eta0_paper_51x_K`: the case `H₁ = {η₀}` (`ContrNuisRem` discharged); (K) at `η₀` is
  derived in `QuRemlK51x.lean` (`prop_qureml_eta0_paper_51x`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
  MLEJets.QuClose MLEJets.Part1Lower GaussianLean.Taper MLEJets.FarBlocks MLEJets.MeanE
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The `L²(f₀dω)` representation underlying `repQ`. -/
abbrev repQL2 (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (Wh : (P.p1CovC L Kd x Δ).Whitening) (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (w : Fin q → E → ℝ) (b : ℕ → ℝ) (RΘ CF BH : ℝ) :=
  (P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC w L Δ b (CsN RΘ CF BH))

/-- **The joint-derivative inputs of `L2Rep.tailHSBody_nuis_L4` for `repQL2`** (the facts proved in the body of
`lkTailHS_repQ_nuis`, same proof), on any `𝒰ₙ × H_a` mapped into `𝒰(Θ_c,bₙ) × H` eventually. -/
theorem repQL2_joint (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (b : ℕ → ℝ)
    (RΘ CF BH : ℝ) {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)}
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH)
    {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    {K s bbar : ℝ} (hK : 0 ≤ K)
    (hdec : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (hs : (d : ℝ) < s) (hsb : 4 * bbar ≤ 2 * γ' - s)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.p1CovC L Kd x Δ).DT n ω ≤ ENNReal.ofReal C₀)
    (hb : ∀ᶠ n in atTop, b n ≤ bbar) {𝒰 : ℕ → Set (Fin q → ℝ)} {Ha : Set (P2Vec r)}
    (hmem : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ Ha, u ∈ P.calU L Δ Θc b n ∧ η ∈ H) :
    let R := P.repQL2 L Kd x Δ Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) b RΘ CF BH
    let Gη := P.GηC L Δ Dη
    let Kη := KηC (d := d) ((1 + CF) * RΘ + BH) Cη γ' b
    (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ Ha, ∀ y,
      HasFDerivAt (fun w : (Fin q → ℝ) × P2Vec r => R.r n w.1 w.2 y)
        ((R.Dr n u η y).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) (P2Vec r)) +
          (Gη n u η y).comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (P2Vec r))) (u, η)) ∧
    (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ Ha, AEStronglyMeasurable (Gη n u η) (R.ν n)) ∧
    (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ Ha, ∀ y, ‖Gη n u η y‖ ≤ Kη n y) ∧
    (∀ n, AEStronglyMeasurable (Kη n) (R.ν n)) ∧
    (∃ CK : ℝ, ∀ᶠ n in atTop, Integrable (fun y => Kη n y ^ 2 * chrW (R.φ n) y) (R.ν n) ∧
      ∫ y, Kη n y ^ 2 * chrW (R.φ n) y ∂R.ν n ≤ CK) ∧
    (∀ᶠ n in atTop, ∀ y, ContinuousOn (fun w : (Fin q → ℝ) × P2Vec r => R.Dr n w.1 w.2 y) (𝒰 n ×ˢ Ha)) ∧
    (∀ᶠ n in atTop, ∀ y, ContinuousOn (fun w : (Fin q → ℝ) × P2Vec r => Gη n w.1 w.2 y) (𝒰 n ×ˢ Ha)) ∧
    (∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ Ha,
      Integrable (fun y => (R.r n u η y - R.r n u R.η₀ y) ^ 2 * chrW (R.φ n) y) (R.ν n) ∧
      ∫ y, (R.r n u η y - R.r n u R.η₀ y) ^ 2 * chrW (R.φ n) y ∂R.ν n ≤ Cd) := by
  intro R0 Gη0 Kη0
  have hwm : ∀ j, Measurable (fun ω : E => GaussianLean.R1.wP (γ j) ω) := fun j =>
    (measurable_const.add measurable_norm).pow_const _
  have hMm : ∀ n a, Measurable (P.MeC (fun j => GaussianLean.R1.wP (γ j)) L Δ b (CsN RΘ CF BH) n a) :=
    fun n a => P.measurable_MeC _ hwm L _ _ _ n a
  have hwγ : Measurable (fun ω : E => GaussianLean.R1.wP γ' ω) :=
    (measurable_const.add measurable_norm).pow_const _
  have hγ'0 : 0 ≤ γ' := by have := hSB.γ'_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  obtain ⟨C₀, hC₀, hD⟩ := hdens
  have hgD : ∀ n (ω : E), (P.p1CovC L Kd x Δ).gD n ω ≤ C₀ := fun n ω =>
    (ENNReal.ofReal_le_ofReal_iff hC₀).1 (hD n ω)
  have hint : Integrable fun ω : E => (1 + ‖ω‖) ^ (-s) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact hs)
  set R := (P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC (fun j => GaussianLean.R1.wP (γ j)) L Δ b
    (CsN RΘ CF BH)) with hRdef
  set B0 := (1 + CF) * RΘ + BH with hB0
  -- the joint derivative
  have hj : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ Ha, ∀ p,
      HasFDerivAt (fun v : (Fin q → ℝ) × P2Vec r => R.r n v.1 v.2 p)
        ((R.Dr n u η p).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) (P2Vec r)) +
          (P.GηC L Δ Dη n u η p).comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (P2Vec r))) (u, η) := by
    filter_upwards [hmem] with n hn u hu η hη p
    obtain ⟨hcal, hηH⟩ := hn u hu η hη
    exact P.hasFDerivAt_r_joint L Kd x Δ hSB hcal.1 (hSB.sub' hηH) p
  -- measurability of `Gη`
  have hGm : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ Ha, AEStronglyMeasurable (P.GηC L Δ Dη n u η) (R.ν n) := by
    filter_upwards [hmem] with n hn u hu η hη
    obtain ⟨hcal, hηH⟩ := hn u hu η hη
    have hDη : AEStronglyMeasurable (fun p : E × Fin 2 => Dη (P.cptN L Δ n u) η p.1) (R.ν n) :=
      aestronglyMeasurable_clm_of_apply fun v =>
        aestronglyMeasurable_apply_of_hasFDerivAt (g := fun η' (p : E × Fin 2) => P.ℓ (P.cptN L Δ n u) η' p.1)
          (fun p => hSB.dη _ hcal.1 η (hSB.sub' hηH) p.1)
          (Eventually.of_forall fun η' => ((P.meas _ η').comp measurable_fst).aestronglyMeasurable) v
    have hs : AEStronglyMeasurable (fun p : E × Fin 2 => Real.exp (P.ℓ (P.cptN L Δ n u) η p.1) / P.f0 p.1)
        (R.ν n) :=
      (((Real.measurable_exp.comp (P.meas _ η)).div P.f0_meas).comp measurable_fst).aestronglyMeasurable
    exact hs.smul hDη
  -- the envelope
  have hGb : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ Ha, ∀ p, ‖P.GηC L Δ Dη n u η p‖ ≤ KηC (d := d) B0 Cη γ' b n p := by
    filter_upwards [hmem] with n hn u hu η hη p
    obtain ⟨hcal, hηH⟩ := hn u hu η hη
    obtain ⟨-, hgrow, -⟩ := P.range_calU L Kd x Δ hN b hcal hηH
    have hratio : Real.exp (P.ℓ (P.cptN L Δ n u) η p.1) / P.f0 p.1 = 1 + (P.p1CovC L Kd x Δ).rE n u η p.1 := by
      rw [P.one_add_rE, Real.exp_sub]; rfl
    have hr0 : 0 ≤ Real.exp (P.ℓ (P.cptN L Δ n u) η p.1) / P.f0 p.1 :=
      div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    simp only [GηC, KηC]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    refine mul_le_mul (hratio ▸ hgrow p.1) (hSB.dη_bd _ hcal.1 η (hSB.sub' hηH) p.1) (norm_nonneg _) ?_
    positivity
  have hKm : ∀ n, AEStronglyMeasurable (KηC (d := d) B0 Cη γ' b n) (R.ν n) := fun n => by
    have : Measurable fun ω : E => Real.exp B0 * (1 + ‖ω‖) ^ (2 * b n) * (Cη * GaussianLean.R1.wP γ' ω) :=
      (measurable_const.mul ((measurable_const.add measurable_norm).pow_const _)).mul
        (measurable_const.mul hwγ)
    exact (this.comp measurable_fst).aestronglyMeasurable
  -- `∫ K_η²Π`
  have hKi : ∃ CK : ℝ, ∀ᶠ n in atTop, Integrable (fun p => KηC (d := d) B0 Cη γ' b n p ^ 2 * chrW (R.φ n) p) (R.ν n) ∧
      ∫ p, KηC (d := d) B0 Cη γ' b n p ^ 2 * chrW (R.φ n) p ∂R.ν n ≤ CK := by
    refine ⟨C₀ * ((Real.exp B0 * Cη) ^ 2 * ∫ ω : E, (1 + ‖ω‖) ^ (-s)), ?_⟩
    filter_upwards [hb] with n hbn
    set h : E → ℝ := fun ω => (Real.exp B0 * (1 + ‖ω‖) ^ (2 * b n) * (Cη * GaussianLean.R1.wP γ' ω)) ^ 2
    have hhm : Measurable h :=
      ((measurable_const.mul ((measurable_const.add measurable_norm).pow_const _)).mul
        (measurable_const.mul hwγ)).pow_const 2
    have hgD0 : ∀ ω, 0 ≤ (P.p1CovC L Kd x Δ).gD n ω := fun ω => P1CovData.gramDens_nonneg Wh n ω
    have hpt : ∀ ω : E, h ω ≤ (Real.exp B0 * Cη) ^ 2 * (1 + ‖ω‖) ^ (-s) := fun ω => by
      have hpos : (0 : ℝ) < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
      have hpow : ((1 + ‖ω‖) ^ (2 * b n) * GaussianLean.R1.wP γ' ω) ^ 2 ≤ (1 + ‖ω‖) ^ (-s) := by
        unfold GaussianLean.R1.wP
        rw [← Real.rpow_add hpos, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by push_cast; nlinarith)
      have e : h ω = (Real.exp B0 * Cη) ^ 2 * ((1 + ‖ω‖) ^ (2 * b n) * GaussianLean.R1.wP γ' ω) ^ 2 := by
        simp only [h]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    have hdom : ∀ ω, h ω * (P.p1CovC L Kd x Δ).gD n ω ≤ C₀ * ((Real.exp B0 * Cη) ^ 2 * (1 + ‖ω‖) ^ (-s)) := fun ω => by
      calc _ ≤ ((Real.exp B0 * Cη) ^ 2 * (1 + ‖ω‖) ^ (-s)) * C₀ :=
            mul_le_mul (hpt ω) (hgD n ω) (hgD0 ω) (by positivity)
        _ = _ := by ring
    have hi : Integrable fun ω => h ω * (P.p1CovC L Kd x Δ).gD n ω := by
      refine ((hint.const_mul ((Real.exp B0 * Cη) ^ 2)).const_mul C₀).mono' (hhm.mul ((P.p1CovC L Kd x Δ).measurable_gD n)).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hgD0 ω))]
      exact hdom ω
    have hI1 := P1CovData.integrable_fst_mul_chrW Wh n hhm.aestronglyMeasurable hi
    have hI2 := P1CovData.integral_fst_mul_chrW Wh n hhm.aestronglyMeasurable hi
    refine ⟨hI1, ?_⟩
    calc ∫ p, KηC (d := d) B0 Cη γ' b n p ^ 2 * chrW (R.φ n) p ∂R.ν n
        = ∫ ω, h ω * (P.p1CovC L Kd x Δ).gD n ω := hI2
      _ ≤ ∫ ω : E, C₀ * ((Real.exp B0 * Cη) ^ 2 * (1 + ‖ω‖) ^ (-s)) :=
          integral_mono hi ((hint.const_mul ((Real.exp B0 * Cη) ^ 2)).const_mul C₀) hdom
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  -- continuity of the derivative fields
  have hℓc : ∀ ω, ContinuousOn (fun p' : (Fin q → ℝ) × P2Vec r => P.ℓ p'.1 p'.2 ω) (Θc ×ˢ H') :=
    fun ω p' hp' => (hSB.dj p'.1 hp'.1 p'.2 hp'.2 ω).continuousAt.continuousWithinAt
  have hmaps : ∀ᶠ n in atTop, MapsTo (fun w : (Fin q → ℝ) × P2Vec r => (P.cptN L Δ n w.1, w.2)) (𝒰 n ×ˢ Ha)
      (Θc ×ˢ H') := by
    filter_upwards [hmem] with n hn w hw
    obtain ⟨hcal, hηH⟩ := hn w.1 hw.1 w.2 hw.2
    exact ⟨hcal.1, hSB.sub' hηH⟩
  have hfac : ∀ᶠ n in atTop, ∀ ω : E, ContinuousOn
      (fun w : (Fin q → ℝ) × P2Vec r => Real.exp (P.ℓ (P.cptN L Δ n w.1) w.2 ω) / P.f0 ω) (𝒰 n ×ˢ Ha) := by
    filter_upwards [hmaps] with n hn ω
    exact (Real.continuous_exp.comp_continuousOn
      ((hℓc ω).comp (P.continuous_cptN_prod L Δ n).continuousOn hn)).div_const _
  have hDc : ∀ᶠ n in atTop, ∀ p, ContinuousOn (fun w : (Fin q → ℝ) × P2Vec r => R.Dr n w.1 w.2 p) (𝒰 n ×ˢ Ha) := by
    filter_upwards [hmaps, hfac] with n hn hf p
    exact (hf p.1).smul (((hSB.contD p.1).comp (P.continuous_cptN_prod L Δ n).continuousOn hn).clm_comp
      continuousOn_const)
  have hGc : ∀ᶠ n in atTop, ∀ p, ContinuousOn (fun w : (Fin q → ℝ) × P2Vec r => P.GηC L Δ Dη n w.1 w.2 p)
      (𝒰 n ×ˢ Ha) := by
    filter_upwards [hmaps, hfac] with n hn hf p
    exact (hf p.1).smul ((continuous_fst.comp_continuousOn (hSB.cont p.1)).comp
      (P.continuous_cptN_prod L Δ n).continuousOn hn)
  -- the nuisance transfer
  have hdiff : ∃ Cd : ℝ, ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ Ha,
      Integrable (fun p => (R.r n u η p - R.r n u R.η₀ p) ^ 2 * chrW (R.φ n) p) (R.ν n) ∧
      ∫ p, (R.r n u η p - R.r n u R.η₀ p) ^ 2 * chrW (R.φ n) p ∂R.ν n ≤ Cd := by
    refine ⟨C₀ * ((Real.exp ((1 + CF) * RΘ + BH) * (Real.exp K * K)) ^ 2 * ∫ ω : E, (1 + ‖ω‖) ^ (-s)), ?_⟩
    filter_upwards [hmem, hb] with n hn hbn u hu η hη
    obtain ⟨hcal, hηH⟩ := hn u hu η hη
    obtain ⟨hi, hle⟩ := P.int_rdiff_sq_le L Kd x Δ hN Wh hK hγ'0 hdec hs hsb hC₀ hgD b hbn hcal hηH
    have hm : Measurable fun ω => ((P.p1CovC L Kd x Δ).rE n u η ω - (P.p1CovC L Kd x Δ).rE n u P.η0 ω) ^ 2 :=
      (((P.p1CovC L Kd x Δ).measurable_rE n u η).sub ((P.p1CovC L Kd x Δ).measurable_rE n u P.η0)).pow_const 2
    exact ⟨P1CovData.integrable_fst_mul_chrW Wh n hm.aestronglyMeasurable hi,
      (P1CovData.integral_fst_mul_chrW Wh n hm.aestronglyMeasurable hi).trans_le hle⟩
  exact ⟨hj, hGm, hGb, hKm, hKi, hDc, hGc, hdiff⟩

set_option maxHeartbeats 4000000 in
/-- **`prop:qureml` on quasi-uniform designs at paper level, `R := repQL2`** (see the module docstring): under the
hypotheses of `nlbetaN_near_paper` (`prop:quorders` with unknown smoothness, separated quasi-uniform designs in a
bounded set, `ass:nlbeta`(i)–(ii), `ass:F`(i)–(ii) on `Θ_c × H` with the nuisance bracket, `Δₙ = diag(Iₙ)^{-1/2}`,
`𝒰ₙ = 𝒰(Θ_c,2C₀/Lₙ)`, `Uₙ = 𝒰(Θ_n,C₀/Lₙ)`), the nuisance clauses of `ass:scorebounds` (`QuNuisSB`), the `C²`
clause of Assumption F at `η₀`, the far-region clauses (`QuFarB`, gradient bound) and the design/contrast data: REML
and profile maximisers over `{u : ϑ(n,u) ∈ Θₙ} × H₁` satisfy `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, every `ξ`. Named
inputs: (K) at `η₀` of the full data on `Uₙ` (`HK` of `repQ`), the contrast nuisance remainder on `H₁`. -/
theorem prop_qureml_qu_paper_51x_rem [MeasurableSpace (P2Vec r)] [BorelSpace (P2Vec r)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 1 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    {Ho : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H Ho (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (hKL : HK (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
      (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)) (P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L)))
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (Kd n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = Kd n)
    {Dm : MeanData Kd q (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx
      (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx))) X hX Ac hspan hk)
    (hrem : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper H₁) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (Kd n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (fun n => {u | P.cptN L (P.ΔP L Kd x hx) n u ∈ Θn}) H₁ S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have hd0 : 0 < d := hd
  have hC0p : 0 < C0 := by linarith
  obtain ⟨hP, h1, h2, h3, h4, h5, hE, hN1, hN2', hB⟩ := P.nlbetaN_near_paper hd L Kd x hx Lω hCL hLd hLb γ hγ
    hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0p hHc hHcv
    hHi hH₁ hH₁c hH₁n Wh (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)
  obtain ⟨η₁, hη₁⟩ := hH₁n
  let Δ := P.ΔP L Kd x hx
  let w : Fin q → E → ℝ := fun j => wP (γ j)
  let Unear := P.calU L Δ Θn (cutP C0 L)
  let 𝒰 := P.calU L Δ Θc (cutP (2 * C0) L)
  let R := P.repQL2 L Kd x Δ Wh D2ℓ w (cutP (2 * C0) L) RΘ CF BH
  obtain ⟨h𝒰c, hball, hUball, hhull, -, -, hη0H, -, -, -, -⟩ := hP
  have hwm : ∀ j, Measurable (w j) := fun j => (measurable_const.add measurable_norm).pow_const _
  have hMm : ∀ n a, Measurable (P.MeC w L Δ (cutP (2 * C0) L) (CsN RΘ CF BH) n a) := fun n a =>
    P.measurable_MeC w hwm L Δ _ _ n a
  have hΓf : (fun n => ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper.Γ n
      ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper.η₀) =
      fun n => diagonal (Δ n) * P.Iβ L Kd x hx n * diagonal (Δ n) :=
    funext fun n => P.info_scale L Kd x hx Δ n
  rw [← hΓf] at h4
  -- (K) on the near region over `H` (51o, Step 1)
  have hAll : AllHyp ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
      (P.repQ L Kd x Δ Wh D2ℓ w (cutP (2 * C0) L) RΘ CF BH Θc H (P.klG1 L Kd x hx) (P.klG2 L Kd x hx))
      Unear 𝒰 H H₁ :=
    ⟨⟨h𝒰c, hball, hUball, hhull, hHc, hHcv, hη0H, hHi, hH₁, hH₁c, ⟨η₁, hη₁⟩⟩, h1, h2, h3, h4, h5, hE, hN1, hN2',
      hKL, hB⟩
  have hkl := P.lkKLMat_repQ_SB hd0 L Kd x hx Wh D2ℓ γ C0 hK hL hN hSB hHc hDb hxD Unear 𝒰 H H₁ hAll
  -- the `L⁴` hypotheses of `R`
  have hL4 := P1CovData.l2_HF4_of_tr Wh hMm h4
  have hMm' : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n) :=
    fun n a => ((hMm n a).comp measurable_fst).aestronglyMeasurable
  have hI : ∀ᶠ n in atTop, R.EnvInt n := hL4.2.mono fun n hn => ⟨hMm' n, hn⟩
  have hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n) := fun n u η =>
    (((((P.p1CovC L Kd x Δ).F_meas n u η).div (P.p1CovC L Kd x Δ).f0_meas).sub_const 1).comp
      measurable_fst).aestronglyMeasurable
  have hdm : ∀ n a u η, AEStronglyMeasurable (R.dr n a u η) (R.ν n) := fun n a u η =>
    ((P.DrC_meas_at L Δ n a u η).comp measurable_fst).aestronglyMeasurable
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := h1
  have hSpec : R.SpecOn 𝒰 H c₁ C₁ := hF1ev
  have hE' : R.HE 𝒰 H := P1CovData.l2_HE_of_tr Wh hE
  have hF2H : R.HF2 H := P1CovData.l2_HF2_of_tr Wh h2
  have h2' : HF2 (P.repQ L Kd x Δ Wh D2ℓ w (cutP (2 * C0) L) RΘ CF BH Θc H (P.klG1 L Kd x hx)
      (P.klG2 L Kd x hx)) {P.η0} := fun T ε hε =>
    (h2 T ε hε).mono fun n hn u hu η hη a => hn u hu η (by rw [mem_singleton_iff.1 hη]; exact hη0H) a
  have hLoc : R.LocalM := P1CovData.l2_localM_of_tr Wh hMm hball hη0H h2' h4 hE
  have hR4 : R.RegL4 := P1CovData.l2_regL4_of_tr Wh hMm (fun n a => P.DrC_meas L Δ n P.η0 a) h4
  obtain ⟨CN, hN1'⟩ := hN1
  have hballΘ : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : Fin q → ℝ) T, P.cptN L Δ n u ∈ Θc := fun T => by
    filter_upwards [hball T, hN1'] with n hb hn u hu
    exact (hn u (hb hu) P.η0 hη0H).1.1
  have hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a y, ContinuousOn (fun u => R.D2r n a u R.η₀ y) (closedBall 0 T) :=
    fun T => (hballΘ T).mono fun n hn a y => P.continuousOn_D2rN D2ℓ L Δ n a hn
      (fun θ hθ ω b' => hN2.D2 θ hθ P.η0 hN.η0mem ω b') hD2c y.1
  -- the joint-derivative inputs
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hγ' := hSB.γ'_gt
  obtain ⟨DH, hDH⟩ := (hHc.isBounded.sub (Bornology.isBounded_singleton (x := P.η0))).exists_norm_le
  have hD : ∀ η ∈ H, ‖η - P.η0‖ ≤ max DH 0 := fun η hη =>
    (hDH _ (Set.sub_mem_sub hη rfl)).trans (le_max_left _ _)
  have hCη : 0 ≤ Cη := by
    have h := (norm_nonneg _).trans (hSB.dη_bd P.ϑ0 hN.mem0 P.η0 (hSB.sub' hN.η0mem) 0)
    have : 0 < GaussianLean.R1.wP γ' (0 : E) := by unfold GaussianLean.R1.wP; positivity
    exact nonneg_of_mul_nonneg_left h this
  have hdec := hSB.decay P hN.η0mem hD
  have hbbar0 : 0 < (γ' - d / 2) / 4 := by linarith
  have hb : ∀ᶠ n in atTop, cutP (2 * C0) L n ≤ (γ' - d / 2) / 4 :=
    ((cutP_tendsto_zero hd0 L Kd hK hL (2 * C0)).eventually (gt_mem_nhds hbbar0)).mono fun n hn => hn.le
  obtain ⟨hj, hGm, hGb, hKm, hKi, hDc, hGc, hdiff⟩ := P.repQL2_joint L Kd x Δ Wh D2ℓ γ (cutP (2 * C0) L) RΘ CF BH
    hN hSB (mul_nonneg hCη (le_max_right _ _)) hdec (s := γ' + d / 2) (bbar := (γ' - d / 2) / 4) (by linarith)
    (by linarith) (P.nlbetaN_dens hd0 L Kd x _ hDb hx hxD) hb (𝒰 := 𝒰) (Ha := H) hN1'
  have hW : R.WhitensCov Dm.C.Sig Wh.W := by
    subst hDm; exact P1CovData.l2Rep_whitens _ _ _
  have hη : R.η₀ = Dm.C.η₀ := by subst hDm; rfl
  have hη0D : Dm.C.η₀ ∈ H := by subst hDm; exact hη0H
  have hklD : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ Dm.C.klM n u η := by
    subst hDm; exact hkl
  have hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) := by subst hDm; exact h4.1
  exact P.prop_qureml_qu_of_contrL4_51v hd L Kd x hx Δ hK hK1 hK₂ hfill hcs hsep hL hN hFarB hMη hgradAll hHc hρ
    hΘn0 hη₁ hC0 X hX Ac hspan hk hDm hW hη (fun n u η => P1CovData.l2Rep_intSymb n u η) hLoc hR4 hC2 hrem
    h𝒰c hball hUball hhull hHcv hHc hη0D hH₁ hc₁ hSpec hL4.1 hMm' hI hrm hE' _ _ hj hGm hGb hKm hKi hDc hGc
    hdiff hklD hEig hSB Wh hDb hxD hF2H hdm (fun n u hu => hu.1)
    (fun n u hu hun => lt_of_not_ge fun h => hun ⟨hu, h⟩)

set_option maxHeartbeats 4000000 in
/-- **`prop:qureml` on quasi-uniform designs, nuisance known (`H₁ = {η₀}`), (K) at `η₀` as input**:
`prop_qureml_qu_paper_51x_rem` with `H₁ = {η₀}`, the contrast nuisance remainder discharged
(`contrNuisRem_singleton`). Named input besides the paper's hypotheses: (K) at `η₀` of the full data on
`𝒰(Θ_n,C₀/Lₙ)` (`HK` of `repQ`, the conclusion of `prop:kl-ID`). -/
theorem prop_qureml_eta0_paper_51x_K [MeasurableSpace (P2Vec r)] [BorelSpace (P2Vec r)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 1 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty)
    {Ho : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H Ho (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H ({P.η0} : Set (P2Vec r)) βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (hKL : HK (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
      (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)) (P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L)))
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (Kd n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = Kd n)
    {Dm : MeanData Kd q (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx
      (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx))) X hX Ac hspan hk) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (Kd n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (fun n => {u | P.cptN L (P.ΔP L Kd x hx) n u ∈ Θn}) ({P.η0} : Set (P2Vec r)) S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖)  := by
  have hrem0 : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper ({P.η0} : Set (P2Vec r)) := by
    subst hDm; exact contrNuisRem_singleton _
  exact P.prop_qureml_qu_paper_51x_rem hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi (singleton_subset_iff.2 hN.η0mem)
    isClosed_singleton (singleton_nonempty _) hSB hD2c hFarB hMη hgradAll Wh hKL X hX Ac hspan hk hDm hrem0

end NlBetaFamily

end MLEJets.NlBeta
