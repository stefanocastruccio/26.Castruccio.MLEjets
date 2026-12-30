import MLEJets.NlBetaQuNuis51o
import MLEJets.Bridge.L2TailHSNuisL4

/-!
# Step 2 of the proof of `thm:lk-main`(d) over the nuisance set for the noiseless data

With the paper's nuisance clauses (`QuNuisSB`, `ass:scorebounds`), the inputs of
`L2Rep.tailHSBody_nuis_L4` are verified for the representation `repQ` (truncated case of `thm:lk-verify`) with any
compact convex nuisance set `H`:

* `GηC`: the `η`-derivative `∂_ηr_{u,η} = (f_{ϑ(n,u),η}/f₀)·∂_ηℓ_{ϑ(n,u),η}`; `KηC`: its envelope
  `e^{B₀}(1+|ω|)^{2bₙ}C_ηw_{γ'}`;
* `hasFDerivAt_r_joint`: the joint derivative of `(u,η) ↦ r_{u,η}(ω)`;
* **`lkTailHS_repQ_nuis`**, **`lkFarChaos_repQ_nuis`**: Step 2 (`LkTailHS`, hence the far chaos bound `LkFarChaos`)
  for `repQ` with the nuisance set `H`.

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

/-- The `η`-derivative of `r_{u,η}` on `E × Fin 2`: `(f_{ϑ(n,u),η}/f₀)·D_ηℓ_{ϑ(n,u),η}`. -/
def GηC (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)) :
    ℕ → (Fin q → ℝ) → P2Vec r → E × Fin 2 → (P2Vec r →L[ℝ] ℝ) :=
  fun n u η p => (Real.exp (P.ℓ (P.cptN L Δ n u) η p.1) / P.f0 p.1) • Dη (P.cptN L Δ n u) η p.1

/-- The envelope of `GηC`: `e^{B₀}(1+|ω|)^{2bₙ}C_ηw_{γ'}`. -/
def KηC (B0 Cη γ' : ℝ) (b : ℕ → ℝ) : ℕ → E × Fin 2 → ℝ :=
  fun n p => Real.exp B0 * (1 + ‖p.1‖) ^ (2 * b n) * (Cη * GaussianLean.R1.wP γ' p.1)

lemma continuous_cptN_prod (L : ℕ → ℝ) (Δ : ℕ → Fin q → ℝ) (n : ℕ) :
    Continuous fun w : (Fin q → ℝ) × P2Vec r => (P.cptN L Δ n w.1, w.2) :=
  (continuous_const.add ((P.cclm (L n) (Δ n)).continuous.comp continuous_fst)).prodMk continuous_snd

/-- **The joint derivative of `(u,η) ↦ r_{u,η}(ω)`** at `(u,η)` with `ϑ(n,u) ∈ Θ_c`, `η ∈ H'`. -/
theorem hasFDerivAt_r_joint (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
    {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {w : Fin q → E → ℝ} {γ' Cη : ℝ}
    {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' w γ' Cη Dη D2η Dθη) {n : ℕ} {u : Fin q → ℝ} {η : P2Vec r}
    (hθ : P.cptN L Δ n u ∈ Θc) (hη : η ∈ H') (p : E × Fin 2) :
    HasFDerivAt (fun v : (Fin q → ℝ) × P2Vec r =>
        (P.p1CovC L Kd x Δ).F n v.1 v.2 p.1 / (P.p1CovC L Kd x Δ).f0 p.1 - 1)
      ((P.DrC L Δ n u η p.1).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) (P2Vec r)) +
        (P.GηC L Δ Dη n u η p).comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (P2Vec r))) (u, η) := by
  have h1 : HasFDerivAt (fun v : (Fin q → ℝ) × P2Vec r => P.cptN L Δ n v.1)
      ((P.cclm (L n) (Δ n)).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) (P2Vec r))) (u, η) :=
    (((P.cclm (L n) (Δ n)).hasFDerivAt.comp (u, η) hasFDerivAt_fst).const_add P.ϑ0 : _)
  have hmap : HasFDerivAt (fun v : (Fin q → ℝ) × P2Vec r => (P.cptN L Δ n v.1, v.2))
      (((P.cclm (L n) (Δ n)).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) (P2Vec r))).prod
        (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (P2Vec r))) (u, η) := h1.prodMk hasFDerivAt_snd
  have hg := (hSB.dj (P.cptN L Δ n u) hθ η hη p.1).comp (u, η) hmap
  have he := (hg.exp.mul_const (P.f0 p.1)⁻¹).sub_const 1
  have hfun : (fun v : (Fin q → ℝ) × P2Vec r =>
      (P.p1CovC L Kd x Δ).F n v.1 v.2 p.1 / (P.p1CovC L Kd x Δ).f0 p.1 - 1) =
      fun v => Real.exp (((fun p' : (Fin q → ℝ) × P2Vec r => P.ℓ p'.1 p'.2 p.1) ∘
        (fun v : (Fin q → ℝ) × P2Vec r => (P.cptN L Δ n v.1, v.2))) v) * (P.f0 p.1)⁻¹ - 1 := by
    funext v; simp [p1CovC, div_eq_mul_inv]
  rw [hfun]
  refine he.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [DrC, GηC, div_eq_mul_inv]
  ring

/-- **Step 2 of the proof of `thm:lk-main`(d) over the nuisance set** (`LkTailHS` for `repQ` with any compact convex
`H`): from (F1), (F4), (E), (N) of `AllHyp`, the nuisance clauses `QuNuisSB`, the decaying bound
`|ℓ_{ϑ,η} − ℓ_{ϑ,η₀}| ≤ Kw_{γ'}` on `Θ_c × H`, the density bound and `bₙ ≤ b̄` with `4b̄ ≤ 2γ' − s`, `s > d`. -/
theorem lkTailHS_repQ_nuis (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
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
    LkTailHS ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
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
  intro U 𝒰 Ha H₁ hA
  obtain ⟨hP, hF1, -, -, h4, -, hE, hN1, -, -, hB⟩ := hA
  obtain ⟨h𝒰c, h𝒰b, -, hhull, hHk, hHc, hη0, -, hH₁, -, -⟩ := hP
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
  exact L2Rep.tailHSBody_nuis_L4 (C := (P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ))
    (P1CovData.l2Rep_whitens _ _ _) rfl h𝒰c h𝒰b hhull hHc hHk hη0 hH₁ hc₁ hSpec hL4.1 hMm' hI hrm hE'
    (P.GηC L Δ Dη) (KηC (d := d) B0 Cη γ' b) hj hGm hGb hKm hKi hDc hGc hdiff

/-- **Step 2 of the proof of `thm:lk-main`(d) over the nuisance set, far chaos bound** (`LkFarChaos` for `repQ`
with any compact convex `H`), from `lkTailHS_repQ_nuis`. -/
theorem lkFarChaos_repQ_nuis (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E) (Δ : ℕ → Fin q → ℝ)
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
    LkFarChaos ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
      (P.repQ L Kd x Δ Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) b RΘ CF BH Θc H kl₁ kl₂)
      ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) :=
  lkFarChaos_of_lkTailHS (P.lkTailHS_repQ_nuis L Kd x Δ hx Wh D2ℓ γ b RΘ CF BH kl₁ kl₂ hN hSB hK hdec hs hsb
    hdens hb)

end NlBetaFamily

end MLEJets.NlBeta
