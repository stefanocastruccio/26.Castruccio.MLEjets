import MLEJets.Bridge.CorMaternRangeTaper_52p
import MLEJets.Bridge.CorMaternRawPilotMatern_52r
import MLEJets.Bridge.P3MaternRangeSharp
import MLEJets.Bridge.GridCoverage50c

/-!
# `cor:onestepmatern`(a), review 53z defect M1: the scalar limit `√log(1/h)(α̂² − α²) ⇒ N(0, 16π²/(|D|β²))`

* `scalar_clt_53z`: generic Slutsky step — `T ⇒ N(0,S)`, deterministic `Δₙ > 0`, `ℓₙ > 0` eventually with
  `Δₙ² S_aa / (K/ℓₙ) → 1` give `√ℓₙ (Δₙ T_{n,a}) ⇒ N(0,K)`.
* **`range_onestep_d4_alpha2_scalar_53z`** (`ν` known, from `range_onestep_d4_companion_52p` + `J11_sharp_paper`).
* **`matern_d4_companion5b_alpha2_scalar_53z`** (`ν` unknown, from `matern_d4_companion5b_U_52r` +
  `matern_d4_alpha2_bound`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.OneStepMaternR53z

open Real MeasureTheory Filter Topology ProbabilityTheory Matrix
open AsymptoticStats MLEJets.Bridge GaussianLean GaussianLean.Skeleton

/-- **Generic scalar Slutsky step.** -/
theorem scalar_clt_53z {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ → Ω → EuclideanSpace ℝ (Fin q)} {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.PosSemidef) (a : Fin q)
    (hSa : 0 < S a a)
    (hT : TendstoInDistribution T atTop id (fun _ => μ) (multivariateGaussian 0 S))
    {Δ ℓ : ℕ → ℝ} {K : ℝ} (hK : 0 < K) (hΔ : ∀ n, 0 < Δ n) (hℓ : ∀ᶠ n in atTop, 0 < ℓ n)
    (hlim : Tendsto (fun n => Δ n ^ 2 * S a a / (K / ℓ n)) atTop (𝓝 1)) :
    TendstoInDistribution (fun n ω => Real.sqrt (ℓ n) * (Δ n * T n ω a)) atTop id (fun _ => μ)
      (gaussianReal 0 K.toNNReal) := by
  set c : ℕ → ℝ := fun n => Real.sqrt (ℓ n) * Δ n
  have hc2 : Tendsto (fun n => c n ^ 2) atTop (𝓝 (K / S a a)) := by
    have h1 := hlim.mul_const (K / S a a)
    rw [one_mul] at h1
    refine h1.congr' (hℓ.mono fun n hn => ?_)
    simp only [c, mul_pow, Real.sq_sqrt hn.le]
    field_simp
  have hc : Tendsto c atTop (𝓝 (Real.sqrt (K / S a a))) := by
    have := (Real.continuous_sqrt.tendsto _).comp hc2
    refine this.congr fun n => ?_
    simp only [Function.comp, c]
    rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (hΔ n).le)]
  have hXa : TendstoInDistribution (fun n ω => T n ω a) atTop (fun x : EuclideanSpace ℝ (Fin q) => x a)
      (fun _ => μ) (multivariateGaussian 0 S) :=
    AsymptoticStats.TendstoInDistribution.continuous_comp' (g := fun x : EuclideanSpace ℝ (Fin q) => x a)
      (by fun_prop) hT
  have hmul := AsymptoticStats.TendstoInDistribution.mul_tendstoInProb hXa
    (A := fun n _ => c n) (tendstoInProb_of_tendsto hc) (fun n => aemeasurable_const)
  have hlaw : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) S).map
      (fun x : EuclideanSpace ℝ (Fin q) => Real.sqrt (K / S a a) * x a) = gaussianReal 0 K.toNNReal := by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin q) => x a) := by fun_prop
    have h1 := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin q))) hS
      (i := a)).map_eq
    have : (fun x : EuclideanSpace ℝ (Fin q) => Real.sqrt (K / S a a) * x a) =
        (fun y : ℝ => Real.sqrt (K / S a a) * y) ∘ (fun x : EuclideanSpace ℝ (Fin q) => x a) := rfl
    rw [this, ← Measure.map_map (by fun_prop) hm, h1, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hSa.le, Real.coe_toNNReal _ hK.le,
        Real.sq_sqrt (div_pos hK hSa).le]
      exact div_mul_cancel₀ K hSa.ne'
  have h2 := MLEJets.Bridge.P3Model.tendstoInDistribution_id_of_map hmul hlaw
  refine (show (fun n ω => Real.sqrt (ℓ n) * (Δ n * T n ω a)) = fun n ω => c n * T n ω a from ?_) ▸ h2
  funext n ω; simp only [c]; ring


open MLEJets.Bridge.MaternRange MLEJets.Bridge.MaternRangeR52p MLEJets.Bridge.MaternRangeR52n GaussianLean.TaperGrid GaussianLean.Poisson Microergodic
open MLEJets.Partials19b

/-- The `α²` coordinate of `(ϑ₀ + Δₙu, η)` is `α₀² + Δₙ,₁u₁`. -/
lemma pt_coord_sub_53z {q r d : ℕ} (M : P3FoldModelAB q r d) (n : ℕ) (u : P3Vec q) (η : P3Vec r) (a : Fin q) :
    (M.pt n u η).1 a - M.ϑ0 a = M.Δ n a * u a := by
  simp [P3FoldModelAB.pt]

/-- **`cor:onestepmatern`(a), `ν` known, `d = 4`: the scalar limit of the range.** On the range-as-jet Matérn
model of `range_onestep_d4_companion_52p` (same estimator: one step from the spectral-moment pilot, exact or Whittle
information, any admissible taper), with `α̂² = (ϑ₀ + Δₙ T)₁` the range coordinate of the one-step estimate,
`√log(1/h)(α̂² − α₀²) ⇒ N(0, 16π²/(|D̄|β²))`, `β = ν + 2`. -/
theorem range_onestep_d4_alpha2_scalar_53z (P : RangeParams 4) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 2 0 P.N)
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) {ar : ℝ} (har : 0 < ar)
    {χ : Freq 4 → ℝ} {Lc K₀ c : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) (hχne : ∃ x₀, χ x₀ ≠ 0) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ 4
    let M' := P.model.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    let ut := rangePilot_52n P ar Lc K₀ c χ cD
    ∀ (Ihat : ℕ → Pm.Ω → Matrix (Fin 2) (Fin 2) ℝ) (T : ℕ → Pm.Ω → P3Vec 2),
      (Ihat = (fun n ω => Pm.Info n (ut n ω) Pm.η0) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) M'.η0)) →
      Pm.IsOneStep Pm.η0 M'.calUΘ ut Ihat T → (∀ n, AEMeasurable (T n) (Pm.QM Pm.η0)) →
        TendstoInDistribution
          (fun n ω => Real.sqrt (Real.log (1 / P.h n)) * ((M'.pt n (T n ω) M'.η0).1 1 - M'.ϑ0 1))
          atTop id (fun _ => Pm.QM Pm.η0)
          (gaussianReal 0 (16 * π ^ 2 / ((volume (closure Dd)).toReal * P.pw ^ 2)).toNNReal) := by
  intro cD M' Pm ut Ihat T hI hT hmeas
  have hmain := (range_onestep_d4_companion_52p P hN A hDm hDd hDd0 hDf hgrid hh0 nobs har hLc hK₀ hc0 hc1
    hχs hχc hcube hχD hχne Ihat T hI hT).2 hmeas
  set V := (volume (closure Dd)).toReal
  have hpw : 0 < P.pw := by have := P.ν_pos; unfold RangeParams.pw; positivity
  have hK : 0 < 16 * π ^ 2 / (V * P.pw ^ 2) := by have := pi_pos; positivity
  have hJ := RangeParams.J11_sharp_paper P hDd0 hh0
  have hlt1 : ∀ᶠ n in atTop, P.h n < 1 := hh0.eventually (gt_mem_nhds one_pos)
  have hℓ : ∀ᶠ n in atTop, 0 < Real.log (1 / P.h n) := hlt1.mono fun n hn =>
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ (P.hh n)).2 hn)
  have hJpos : ∀ᶠ n in atTop, 0 < P.model.Jmat (V / (2 * π) ^ 4) n 1 1 := by
    have h1 : ∀ᶠ n in atTop, 0 < P.model.Jmat (V / (2 * π) ^ 4) n 1 1 /
        (V * P.pw ^ 2 * Real.log (1 / P.h n) / (16 * π ^ 2)) := hJ.eventually (lt_mem_nhds one_pos)
    filter_upwards [h1, hℓ] with n hn hl
    have hd : 0 < V * P.pw ^ 2 * Real.log (1 / P.h n) / (16 * π ^ 2) := by have := pi_pos; positivity
    exact (div_pos_iff_of_pos_right hd).1 hn
  have hlim : Tendsto (fun n => Pm.Δ n 1 ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 /
      (16 * π ^ 2 / (V * P.pw ^ 2) / Real.log (1 / P.h n))) atTop (𝓝 1) := by
    have h2 := hJ.inv₀ one_ne_zero
    rw [inv_one] at h2
    refine h2.congr' ?_
    filter_upwards [hJpos, hℓ] with n hn hl
    have hD : Pm.Δ n 1 = (P.model.Jmat (V / (2 * π) ^ 4) n 1 1) ^ (-(1 : ℝ) / 2) := by
      show P.model.normD cD n 1 = _
      unfold P3FoldModelAB.normD; rw [ite_eq_left hn]
    have hsq : ((P.model.Jmat (V / (2 * π) ^ 4) n 1 1) ^ (-(1 : ℝ) / 2)) ^ 2 =
        (P.model.Jmat (V / (2 * π) ^ 4) n 1 1)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le,
        show (-(1 : ℝ) / 2 * ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    rw [hD, hsq, Matrix.one_apply_eq]
    have := pi_pos
    field_simp
  have hS := scalar_clt_53z (Matrix.PosSemidef.one) (1 : Fin 2) (by simp) hmain hK
    (fun n => M'.Δ_pos n 1) hℓ hlim
  refine (show (fun n ω => Real.sqrt (Real.log (1 / P.h n)) * ((M'.pt n (T n ω) M'.η0).1 1 - M'.ϑ0 1)) =
    (fun n ω => Real.sqrt (Real.log (1 / P.h n)) * (Pm.Δ n 1 * T n ω 1)) from ?_) ▸ hS
  funext n ω
  rw [pt_coord_sub_53z]
  rfl


open MLEJets.Bridge.RawPilotR52r MLEJets.Bridge.MaternNuisD3 MLEJets.Bridge.MaternD4U MLEJets.Bridge.MaternInfoS
open MLEJets.Bridge.MaternC5bD4 MLEJets.Bridge.MaternC5bD4R52k MLEJets.Bridge.MaternC5bD4R52r MaternC5b

/-- The raw `α²` coordinate `(A_h(ϑ₀^c + Δu))_{α²}` of the centred model is `α₀² + Δ₁u₁` (centring moves only `τ`). -/
lemma cent_alpha2_sub_53z (τ₀ a₀ β₀ β h : ℝ) (Δ : Fin (1 + 2) → ℝ) (u : P3Vec (1 + 2)) :
    (cent β h (ofJet (matX0 τ₀ a₀ β₀) + WithLp.toLp 2 (fun b => Δ b * u b))).2.1 0 - a₀ = Δ 1 * u 1 := by
  simp [cent, jetOf, ofJet, matX0]

set_option maxHeartbeats 12800000 in
/-- **`cor:onestepmatern`(a), `ν` unknown, `d = 4`: the scalar limit of the range.** On the model of
`matern_d4_companion5b_U_52r` (unknown `(τ, α², β)`, raw Theorem 5(b) ratio pilot, any admissible taper, any
admissible stage-statistic information `Î` or the exact information), with `α̂²` the raw range coordinate
`(A_h(ϑ₀^c + Δₙ T))_{α²}` of the one-step estimate, `√log(1/h)(α̂² − α₀²) ⇒ N(0, 16π²/(|D̄|β₀²))`. -/
theorem matern_d4_companion5b_alpha2_scalar_53z {τ₀ a₀ β₀ τl τu βl : ℝ} (ha : 0 < a₀)
    (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (hβl : ((4 : ℕ) : ℝ) < 2 * βl) (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβlo : βl < β₀)
    (N : ℕ → ℕ) (noise : Option (Fin (1 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (1 + 2) 0 (centNuisCovU (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ) (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) => matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) N (centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h) noise h m
      (centDelta_pos ((matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).F 0 (matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ).η0_mem) (by omega) hh hh1 hDd0 (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {ar : ℝ} (har : 0 < ar) {hi : ℝ} (hhi : β₀ < hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo (((4 : ℕ) : ℝ) / 2) hi) {η : ℝ}
    (hη1 : ((4 : ℕ) : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (C5b.gam1 mG1 4) 2)))
    {χ : Freq 4 → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0) :
    let hH := matAssHS (d := 4) (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (le_refl 4) ha hβ
    let Δ := centDelta Dd (matLN (d := 4) 0) (matX0 τ₀ a₀ β₀) h
    let hΔ := centDelta_pos (hH.F 0 hH.η0_mem) (by omega) hh hh1 hDd0
      (matern_hG_seq_all (τ₀ := τ₀) (le_refl 4) ha hβ hDd0 hh hh1 htend)
    let D := (centNuisCovU hH (fun (e : P3Vec 0) (_ : e ∈ ({0} : Set (P3Vec 0))) =>
      matCentAssKi (d := 4) (τl := τl) (τu := τu) (β₀ := β₀) ha hβl) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_mem ha hτl hτu hβlo) N Δ noise h m hΔ hh hh1 hm).toCovData
    let P := D.toModel A
    let ut := centPilotRaw5bFB_52r (matX0 τ₀ a₀ β₀) N Δ h m Lc K₀ cc χ (mB1 (d := 4) ar b₀) (mB1 (d := 4) ar) η
      (((4 : ℕ) : ℝ) / 2) hi b₀ (rawLinkD4_52r ar β₀ h)
    let calU := centCalU (hH.E 0 hH.η0_mem) (hH.F 0 hH.η0_mem) (mU4_isOpen τl τu βl a₀ β₀)
      (mU4_convex τl τu βl a₀ β₀) (mU4_mem ha hτl hτu hβlo) (hH.logScale 0 hH.η0_mem) N (0 : P3Vec 0) Δ noise h m hΔ hh hh1 hm
    ∀ (Ihat : ℕ → P.Ω → Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ) (T : ℕ → P.Ω → P3Vec (1 + 2)),
      ((D.IsStageStat Ihat ∧ P.AdmissibleI 0 ut Ihat) ∨ Ihat = (fun n ω => P.Info n (ut n ω) 0)) →
      P.IsOneStep 0 calU ut Ihat T → (∀ n, AEMeasurable (T n) (P.QM 0)) →
        TendstoInDistribution
          (fun n ω => Real.sqrt (Real.log (1 / h n)) *
            ((cent β₀ (h n) (ofJet (matX0 τ₀ a₀ β₀) + WithLp.toLp 2 (fun b => Δ n b * T n ω b))).2.1 0 - a₀))
          atTop id (fun _ => P.QM 0)
          (gaussianReal 0 (16 * π ^ 2 / ((volume (closure Dd)).toReal * β₀ ^ 2)).toNNReal) := by
  intro hH Δ hΔ D P ut calU Ihat T hI hT hmeas
  obtain ⟨-, -, hall⟩ := matern_d4_companion5b_U_52r ha hβ hβl hτl hτu hβlo N noise h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid A har hhi hb₀ hη1 hη2 hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀
  have hmain : TendstoInDistribution T atTop id (fun _ => P.QM 0)
      (multivariateGaussian 0 (gamma4 (rho0 4 β₀))⁻¹) := by
    rcases hI with ⟨hIs, hadm⟩ | hIe
    · exact (((hall 0 (Set.mem_singleton 0)).1 Ihat T hIs hadm hT 0 (Set.mem_singleton 0)).2 hmeas)
    · subst hIe
      exact (((hall 0 (Set.mem_singleton 0)).2 T hT 0 (Set.mem_singleton 0)).2 hmeas)
  have hβ' : (4 : ℝ) < 2 * β₀ := by exact_mod_cast hβ
  have hΓ := (gammaS_b_d4_full (Dv := (volume (closure Dd)).toReal) (τ₀ := τ₀) hDd0 hβ' ha).2.2.2.2.2.1.posDef
  have hΓi := hΓ.inv
  have hS1 : 0 < (gamma4 (rho0 4 β₀))⁻¹ 1 1 := hΓi.diag_pos
  have hb0 : 0 < β₀ := by linarith
  have hK : 0 < 16 * π ^ 2 / ((volume (closure Dd)).toReal * β₀ ^ 2) := by have := pi_pos; positivity
  have hlt1 : ∀ᶠ n in atTop, h n < 1 := htend.eventually (gt_mem_nhds one_pos)
  have hℓ : ∀ᶠ n in atTop, 0 < Real.log (1 / h n) := hlt1.mono fun n hn =>
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ (hh n)).2 hn)
  have hlim : Tendsto (fun n => Δ n 1 ^ 2 * (gamma4 (rho0 4 β₀))⁻¹ 1 1 /
      (16 * π ^ 2 / ((volume (closure Dd)).toReal * β₀ ^ 2) / Real.log (1 / h n))) atTop (𝓝 1) := by
    refine (matern_d4_alpha2_bound (τ₀ := τ₀) ha hβ' hDd0 hh htend).congr fun n => ?_
    rw [div_div]
    rfl
  have hS := scalar_clt_53z hΓi.posSemidef (1 : Fin (1 + 2)) hS1 hmain hK (fun n => hΔ n 1) hℓ hlim
  refine (show (fun n ω => Real.sqrt (Real.log (1 / h n)) *
      ((cent β₀ (h n) (ofJet (matX0 τ₀ a₀ β₀) + WithLp.toLp 2 (fun b => Δ n b * T n ω b))).2.1 0 - a₀)) =
    (fun n ω => Real.sqrt (Real.log (1 / h n)) * (Δ n 1 * T n ω 1)) from ?_) ▸ hS
  funext n ω
  rw [cent_alpha2_sub_53z]

end MLEJets.Bridge.OneStepMaternR53z
