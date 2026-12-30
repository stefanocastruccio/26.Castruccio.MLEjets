import MLEJets.Bridge.SemiparGlobalOneStepTruth_52i

/-!
# `thm:semipar`, branch (vi) (grids, unknown smoothness): the working family's one-step estimator

`supp/semipar.tex`, proof of `thm:semipar`(c): "For the one-step estimator, Theorem `lk-main`(b) applies with the
nuisance held at `(η*,0)`." On the slice `t = 0` the augmented unclipped grid model has the working score, information
and one-step guard, so the working family's one-step estimator from `η*` is the augmented one from `(η*,0)`; with
`semipar_globalmle_onestep_truth_52i` (pilot and `Î` under the truth) this gives the working one-step estimator under
`f_⋆`.

* `HStar.aug_centNuisU_score_slice`, `HStar.aug_centNuisU_infoU_slice`, `HStar.aug_centNuisU_Info_slice`:
  score, information on the slice;
* `centCalU_congr`: the one-step guard depends only on the norming;
* **`HStar.semipar_globalmle_working_onestep_52i`**: the **working** one-step estimator from `η* ∈ H` (working score,
  working norming, working guard), with a stage-statistic pilot `O_P(1)` under any `e₁ ∈ H × [0,1]` (e.g. the truth)
  and a stage-statistic `Î` admissible for the working information under `e₁`, satisfies `T = Γₙ⁻¹Zₙ + o_P(1)` and
  `T ⇒ N(0,Γ⁻¹)` under every `(η,t) ∈ H × [0,1]`, in particular under the truth.

No `sorry`, no `axiom`.
-/

noncomputable section

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The one-step guard of the centred model depends only on the norming.** -/
theorem centCalU_congr {r₁ r₂ : ℕ} {L₁ L₂ : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p}
    {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE₁ : AssE L₁ x₀ U) (hF₁ : AssF L₁ x₀ U γ) (hLS₁ : ∀ x ω, L₁ x ω = x.1 + L₁ (0, x.2) ω)
    (hE₂ : AssE L₂ x₀ U) (hF₂ : AssF L₂ x₀ U γ) (hLS₂ : ∀ x ω, L₂ x ω = x.1 + L₂ (0, x.2) ω)
    (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (η₁ : P3Vec r₁) (η₂ : P3Vec r₂)
    {Δ₁ Δ₂ : ℕ → Fin (p + 2) → ℝ} (eΔ : Δ₁ = Δ₂) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ₁ : ∀ n a, 0 < Δ₁ n a) (hΔ₂ : ∀ n a, 0 < Δ₂ n a) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n)) :
    centCalU hE₁ hF₁ hU hUc hx₀ hLS₁ N η₁ Δ₁ noise h m hΔ₁ hh hh1 hm =
      centCalU hE₂ hF₂ hU hUc hx₀ hLS₂ N η₂ Δ₂ noise h m hΔ₂ hh hh1 hm := by
  subst eΔ; rfl

section slice

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {hs : (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
  {γ : Fin p → ℝ} {H H' : Set (P3Vec r)} {Ha Ha' : Set (P3Vec (r + 1))} {η0 : P3Vec r} {γ' CN CNa : ℝ}
  {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηLa : P3Vec (r + 1) → Jet p → (Fin d → ℝ) → P3Vec (r + 1) →L[ℝ] ℝ}
  {dηpda : P3Vec (r + 1) → Jet p → Jet p → (Fin d → ℝ) → P3Vec (r + 1) →L[ℝ] ℝ}
  (hA : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
  (hAa : AssHS (augLS L hs) x₀ U γ Ha Ha' (augJ η0 0) γ' CNa dηLa dηpda)
  (hKa : ∀ e ∈ Ha, centAssKi (augLS L hs e) U γ)
  (hU : IsOpen U) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))
  {Δ Δa : ℕ → Fin (p + 2) → ℝ} (hΔ : ∀ n a, 0 < Δ n a) (hΔa : ∀ n a, 0 < Δa n a)
  (A : P3Atoms (p + 2) (r + 1) N) (Aw : P3Atoms (p + 2) r N)

/-- The augmented score on the slice `t = 0` is the working score. -/
theorem aug_centNuisU_score_slice (eΔ : Δa = Δ) {η : P3Vec r} (hη : η ∈ H) (hηa : augJ η 0 ∈ Ha) (n : ℕ) (u : P3Vec (p + 2))
    (ω : ∀ k, Fin (N k) → ℝ) :
    ((centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).toCovData.toModel A).score n u (augJ η 0) ω =
      ((centNuisCovU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel Aw).score n u η ω := by
  show WithLp.toLp 2 (fun a => _root_.deriv (fun t : ℝ =>
      (centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).toCovData.logLikY n
        (u + t • EuclideanSpace.single a 1) (augJ η 0) (WithLp.toLp 2 (ω n))) 0) =
    WithLp.toLp 2 (fun a => _root_.deriv (fun t : ℝ =>
      (centNuisCovU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.logLikY n
        (u + t • EuclideanSpace.single a 1) η (WithLp.toLp 2 (ω n))) 0)
  have key : ∀ (v : P3Vec (p + 2)) (y : EuclideanSpace ℝ (Fin
      ((centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).toCovData.N n))),
      (centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).toCovData.logLikY n v (augJ η 0) y =
        (centNuisCovU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.logLikY n v η y := fun v y =>
    aug_centNuisCovU_logLikY_slice hA hKη hAa hKa hU hx₀ N noise h m hh hh1 hm eΔ hΔ hΔa hη hηa n v y
  simp only [key]
  rfl

/-- The augmented information on the slice `t = 0` is the working information (unnormalised). -/
theorem aug_centNuisU_infoU_slice (eΔ : Δa = Δ) {η : P3Vec r} (hη : η ∈ H) (hηa : augJ η 0 ∈ Ha) (n : ℕ) (u : P3Vec (p + 2)) :
    (centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).toCovData.infoU n u (augJ η 0) =
      (centNuisCovU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.infoU n u η := by
  unfold P3CovData.infoU
  rw [aug_centNuisCovU_Sig_slice hA hKη hAa hKa hU hx₀ N noise h m hh hh1 hm eΔ hΔ hΔa hη hηa]
  have key : ∀ (v : P3Vec (p + 2)) (y : EuclideanSpace ℝ (Fin
      ((centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).toCovData.N n))),
      (centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).toCovData.logLikY n v (augJ η 0) y =
        (centNuisCovU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.logLikY n v η y := fun v y =>
    aug_centNuisCovU_logLikY_slice hA hKη hAa hKa hU hx₀ N noise h m hh hh1 hm eΔ hΔ hΔa hη hηa n v y
  simp only [key]
  rfl

/-- The augmented normalised information on the slice `t = 0` is the working one. -/
theorem aug_centNuisU_Info_slice (eΔ : Δa = Δ) {η : P3Vec r} (hη : η ∈ H) (hηa : augJ η 0 ∈ Ha) (n : ℕ) (u : P3Vec (p + 2)) :
    ((centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).toCovData.toModel A).Info n u (augJ η 0) =
      ((centNuisCovU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel Aw).Info n u η := by
  show Matrix.of (fun a b => (centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).toCovData.infoU n u
      (augJ η 0) a b / (Δa n a * Δa n b)) =
    Matrix.of (fun a b => (centNuisCovU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.infoU n u η a b /
      (Δ n a * Δ n b))
  rw [aug_centNuisU_infoU_slice hA hKη hAa hKa hU hx₀ N noise h m hh hh1 hm hΔ hΔa eΔ hη hηa, eΔ]

end slice

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch) (hs1 : ContDiff ℝ 1 hs)
  {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
  {γ : Fin p → ℝ} {H H' : Set (P3Vec r)} {η0 : P3Vec r} {CN : ℝ}
  {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  (hA : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
  (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

set_option maxHeartbeats 3200000 in
/-- **`thm:semipar`(c), branch (vi) (grids, unknown smoothness): the working family's one-step estimator under
`f_⋆`.** Hypotheses of `semipar_globalmle_onestep_52e` (the working family's Assumption H, `ass:K`(i) at every
`η ∈ H`, G at `η*`, the grid setting, `h_⋆` `C¹`). `Pw`: the working unclipped grid model with norming `Δ_h(η*)` (any
atoms); `P`: the augmented one. For a pilot `ũₙ` that is a statistic of the stage-`n` data and `O_P(1)` under some
`e₁ ∈ H × [0,1]` (e.g. the truth `(η₀,1)`), and a stage-statistic `Î` admissible for the **working** information
`Iₙ(ũ,η*)` under `e₁`, the **working** one-step estimator `T` from `η*` (working score, norming and guard) satisfies
`T = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable, `T ⇒ N(0,Γ⁻¹)` under every `(η,t) ∈ H × [0,1]`, in particular the truth. -/
theorem semipar_globalmle_working_onestep_52i (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2)))
    (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (A : P3Atoms (p + 2) (r + 1) N) (Aw : P3Atoms (p + 2) r N) :
    let hAa := hH.aug_AssHS hs1 hA
    let hKa := hH.augLS_centAssKi_all hs1 hKη
    let hGa := slice_transfer (hs := hs) (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0,
        centEnv γ (h n) a ω ^ 2 ≤ C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG
    let D := (centNuisCovU hAa hKa hU hx₀ N (centDelta Dd (augLS L hs (augJ ηs 0)) x₀ h) noise h m
      (centDelta_pos (hAa.F _ (slice_mem hηs)) hd hh hh1 hDd0 hGa) hh hh1 hm).toCovData
    let P := D.toModel A
    let Pw := (centNuisCovU hA hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hA.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.toModel Aw
    ∀ e₁ ∈ augSet H (Icc 0 1), ∀ (ut : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2))
      (Ihat : ℕ → (∀ k, Fin (N k) → ℝ) → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ)
      (T : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)),
      P3OP (P.QM e₁) ut → D.IsStageStat ut → D.IsStageStat Ihat →
      (∀ i j, TendstoInMeasure (P.QM e₁)
        (fun n ω => P3norm (Pw.Δ n) (Ihat n ω - Pw.Info n (ut n ω) ηs) i j) atTop 0) →
      Pw.IsOneStep ηs (centCalU (hA.E ηs hηs) (hA.F ηs hηs) hU hUc hx₀ (hA.logScale ηs hηs) N ηs
        (centDelta Dd (L ηs) x₀ h) noise h m (centDelta_pos (hA.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm) ut Ihat T →
      ∀ e ∈ augSet H (Icc 0 1), P.Expand T e ∧ ((∀ n, AEMeasurable (fun ω : P.Ω => T n ω) (P.QM e)) →
        TendstoInDistribution (fun n (ω : P.Ω) => T n ω) atTop id (fun _ => P.QM e)
          (multivariateGaussian 0 Γ⁻¹)) := by
  intro hAa hKa hGa D P Pw e₁ he₁ ut Ihat T hpilot hst hIs hadm hT
  have eΔ : centDelta Dd (augLS L hs (augJ ηs 0)) x₀ h = centDelta Dd (L ηs) x₀ h := by rw [augLS_slice]
  have hΔw := centDelta_pos (hA.F ηs hηs) hd hh hh1 hDd0 hG
  have hΔa := centDelta_pos (hAa.F _ (slice_mem hηs)) hd hh hh1 hDd0 hGa
  have hInfo : ∀ n u, P.Info n u (augJ ηs 0) = Pw.Info n u ηs := fun n u =>
    aug_centNuisU_Info_slice hA hKη hAa hKa hU hx₀ N noise h m hh hh1 hm hΔw hΔa A Aw eΔ hηs (slice_mem hηs) n u
  have hscore : ∀ n u (ω : ∀ k, Fin (N k) → ℝ), P.score n u (augJ ηs 0) ω = Pw.score n u ηs ω := fun n u ω =>
    aug_centNuisU_score_slice hA hKη hAa hKa hU hx₀ N noise h m hh hh1 hm hΔw hΔa A Aw eΔ hηs (slice_mem hηs) n u ω
  have hΔP : P.Δ = Pw.Δ := eΔ
  have hcal := centCalU_congr (hAa.E _ (slice_mem hηs)) (hAa.F _ (slice_mem hηs)) (hAa.logScale _ (slice_mem hηs))
    (hA.E ηs hηs) (hA.F ηs hηs) (hA.logScale ηs hηs) hU hUc hx₀ N (augJ ηs 0) ηs eΔ noise h m hΔa hΔw hh hh1 hm
  have hadm' : ∀ i j, TendstoInMeasure (P.QM e₁)
      (fun n (ω : P.Ω) => P3norm (P.Δ n) (Ihat n ω - P.Info n (ut n ω) (augJ ηs 0)) i j) atTop 0 := by
    intro i j
    have e : (fun n (ω : P.Ω) => P3norm (P.Δ n) (Ihat n ω - P.Info n (ut n ω) (augJ ηs 0)) i j) =
        fun n (ω : P.Ω) => P3norm (Pw.Δ n) (Ihat n ω - Pw.Info n (ut n ω) ηs) i j := by
      funext n ω; rw [hΔP, hInfo]
    rw [e]
    exact hadm i j
  have hT' : P.IsOneStep (augJ ηs 0) (centCalU (hAa.E _ (slice_mem hηs)) (hAa.F _ (slice_mem hηs)) hU hUc hx₀
      (hAa.logScale _ (slice_mem hηs)) N (augJ ηs 0) (centDelta Dd (augLS L hs (augJ ηs 0)) x₀ h) noise h m
      hΔa hh hh1 hm) ut Ihat T := by
    rintro n (ω : ∀ k, Fin (N k) → ℝ)
    rw [hcal, hΔP, hscore]
    exact hT n ω
  exact hH.semipar_globalmle_onestep_truth_52i hs1 hA hKη hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0
    hDf hgrid hηs hG hG2 hΓ A (augJ ηs 0) (slice_mem hηs) e₁ he₁ ut Ihat T hpilot hst hIs hadm' hT'

end HStar

end SemiparGrid52e

end MLEJets.Bridge
