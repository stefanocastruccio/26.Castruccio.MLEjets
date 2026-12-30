import MLEJets.Bridge.ChaosEquiC151o

/-!
# The equicontinuity of the chaos field for the noiseless data: `prop:qumle` over a nuisance set without named inputs

`lkChaosEqui_repQ_core` / `lkChaosEqui_repQ_SB`: `LkChaosEqui` for `repQ` (the `C¹` data of the chaos
matrix in affine coordinates, `L2Rep.chaosC1_nuis_L4`, with the inputs verified as in `lkTailHS_repQ_nuis`, and
lem:lk-sup on `ρ`-cells, `chaosEqui_of_C1`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`LkChaosEqui` for `repQ`** (inputs as in `lkTailHS_repQ_nuis`). -/
theorem lkChaosEqui_repQ_core [MeasurableSpace (P2Vec r)] (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (b : ℕ → ℝ)
    (RΘ CF BH : ℝ) {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ)
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH)
    {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    {K s bbar : ℝ} (hK : 0 ≤ K)
    (hdec : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (hs : (d : ℝ) < s) (hsb : 4 * bbar ≤ 2 * γ' - s)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.p1CovC L Kd x Δ).DT n ω ≤ ENNReal.ofReal C₀)
    (hb : ∀ᶠ n in atTop, b n ≤ bbar) :
    LkChaosEqui ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
      (P.repQ L Kd x Δ Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) b RΘ CF BH Θc H kl₁ kl₂)
      ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) := by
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
  intro U 𝒰 Ha H₁ hA T t ε ht hε
  obtain ⟨hP, hF1, -, -, h4, -, hE, hN1, -, -, hB⟩ := hA
  obtain ⟨h𝒰c, h𝒰b, -, -, hHk, hHc, hη0, -, -, -, -⟩ := hP
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨CN, hN1'⟩ := hN1
  set R := (P.p1CovC L Kd x Δ).l2Rep Wh (P.DrC L Δ) (P.D2rN D2ℓ L Δ) (P.MeC (fun j => GaussianLean.R1.wP (γ j)) L Δ b
    (CsN RΘ CF BH)) with hRdef
  set B0 := (1 + CF) * RΘ + BH with hB0
  have hL4 := P1CovData.l2_HF4_of_tr Wh hMm h4
  have hMm' : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n) :=
    fun n a => ((hMm n a).comp measurable_fst).aestronglyMeasurable
  have hI : ∀ᶠ n in atTop, R.EnvInt n := hL4.2.mono fun n hn => ⟨hMm' n, hn⟩
  have hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n) := fun n u η =>
    (((((P.p1CovC L Kd x Δ).F_meas n u η).div (P.p1CovC L Kd x Δ).f0_meas).sub_const 1).comp measurable_fst).aestronglyMeasurable
  have hSpec : R.SpecOn 𝒰 Ha c₁ C₁ := hF1ev
  have hE' : R.HE 𝒰 Ha := P1CovData.l2_HE_of_tr Wh hE
  -- pointwise membership
  have hmem : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ Ha, u ∈ P.calU L Δ Θc b n ∧ η ∈ H := hN1'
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
  have hdata := L2Rep.chaosC1_nuis_L4 (C := (P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ))
    (P1CovData.l2Rep_whitens _ _ _) rfl h𝒰c h𝒰b hHc hHk hη0 hc₁ hSpec hL4.1 hMm' hI hrm hE'
    (P.GηC L Δ Dη) (KηC (d := d) B0 Cη γ' b) hj hGm hGb hKm hKi hDc hGc hdiff
  exact chaosEqui_of_C1 h𝒰b hdata T t ε ht hε

/-- **`LkChaosEqui` for `repQ` from `ass:scorebounds`** (paper norming and cut, as `lkFarChaos_repQ_SB`). -/
theorem lkChaosEqui_repQ_SB [MeasurableSpace (P2Vec r)] (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (C0 : ℝ)
    (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL)
    {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH)
    {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη) (hHc : IsCompact H)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) :
    LkChaosEqui ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx))
      ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hγ' := hSB.γ'_gt
  obtain ⟨Dm, hDm⟩ := (hHc.isBounded.sub (Bornology.isBounded_singleton (x := P.η0))).exists_norm_le
  have hD : ∀ η ∈ H, ‖η - P.η0‖ ≤ max Dm 0 := fun η hη =>
    (hDm _ (Set.sub_mem_sub hη rfl)).trans (le_max_left _ _)
  have hCη : 0 ≤ Cη := by
    have h := (norm_nonneg _).trans (hSB.dη_bd P.ϑ0 hN.mem0 P.η0 (hSB.sub' hN.η0mem) 0)
    have : 0 < GaussianLean.R1.wP γ' (0 : E) := by unfold GaussianLean.R1.wP; positivity
    exact nonneg_of_mul_nonneg_left h this
  have hdec := hSB.decay P hN.η0mem hD
  have hbbar0 : 0 < (γ' - d / 2) / 4 := by linarith
  have hb : ∀ᶠ n in atTop, cutP (2 * C0) L n ≤ (γ' - d / 2) / 4 :=
    ((cutP_tendsto_zero hd L Kd hK hL (2 * C0)).eventually (gt_mem_nhds hbbar0)).mono fun n hn => hn.le
  exact P.lkChaosEqui_repQ_core L Kd x (P.ΔP L Kd x hx) hx Wh D2ℓ γ (cutP (2 * C0) L) RΘ CF BH
    (P.klG1 L Kd x hx) (P.klG2 L Kd x hx) hN hSB (mul_nonneg hCη (le_max_right _ _)) hdec
    (s := γ' + d / 2) (bbar := (γ' - d / 2) / 4) (by linarith) (by linarith)
    (P.nlbetaN_dens hd L Kd x _ hDb hx hxD) hb


end NlBetaFamily

end MLEJets.NlBeta
