import MLEJets.Bridge.SemiparGlobalWorking_52i
import MLEJets.Bridge.P3StageOPTransfer

/-!
# `thm:semipar`, branch (vi) (grids, unknown smoothness): the one-step estimator with pilot and `Î` under the truth

`semipar_globalmle_onestep_52e` takes the pilot `ũₙ = O_P(1)` and the admissibility of `Î` under the reference law
`(η₀,0)` of the augmented model (the working family's law, the base point of `grid_paper_F_unknown_onestep_U_51m`).
The paper's hypotheses are under the truth `f_⋆`, i.e. `(η₀,1)`. Both transfer: the stage laws at `(η,t)` and at
`(η₀,0)` are mutually contiguous (`centNuisS_ingredientsU`), and a pilot / an `Î` that are statistics of the stage-`n`
data keep `O_P(1)` (`P3CovData.op_stage_transfer`) and admissibility (`stage_transfer_52e`).

* `admissibleI_stage_transfer_52i`: admissibility of a stage-statistic `Î` (with a stage-statistic pilot) under one
  stage law moves along contiguity to the base law;
* **`HStar.semipar_globalmle_onestep_truth_52i`**: for any one-step centre `es ∈ H × [0,1]` (e.g. `(η*,0)`: the working
  family's one-step), any stage-statistic pilot `O_P(1)` under any `e₁ ∈ H × [0,1]` (e.g. the truth `(η₀,1)`), and any
  `Î` admissible under `e₁`, the one-step estimator satisfies `T = Γₙ⁻¹Zₙ + o_P(1)` and `T ⇒ N(0,Γ⁻¹)` under every
  `(η,t) ∈ H × [0,1]`.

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

/-- **Admissibility of a stage-statistic `Î` moves along contiguous stage laws.** -/
theorem admissibleI_stage_transfer_52i {q r' : ℕ} (D : P3CovData q r') (A : P3Atoms q r' D.N) {η₁ η₂ : P3Vec r'}
    (hc : P3Contig (fun n => (D.toModel A).Pn n 0 η₁) (fun n => (D.toModel A).Pn n 0 η₂))
    (es : P3Vec r') {ut : ℕ → D.Ω → P3Vec q} {Ihat : ℕ → D.Ω → Matrix (Fin q) (Fin q) ℝ}
    (hut : D.IsStageStat ut) (hIs : D.IsStageStat Ihat)
    (h : ∀ i j, TendstoInMeasure ((D.toModel A).QM η₁)
      (fun n ω => P3norm ((D.toModel A).Δ n) (Ihat n ω - (D.toModel A).Info n (ut n ω) es) i j) atTop 0) :
    ∀ i j, TendstoInMeasure ((D.toModel A).QM η₂)
      (fun n ω => P3norm ((D.toModel A).Δ n) (Ihat n ω - (D.toModel A).Info n (ut n ω) es) i j) atTop 0 := by
  intro i j ε hε
  refine stage_transfer_52e D A hc (Ev := fun n => {ω | ε ≤ edist
    (P3norm ((D.toModel A).Δ n) (Ihat n ω - (D.toModel A).Info n (ut n ω) es) i j) ((0 : D.Ω → ℝ) ω)}) ?_ (h i j ε hε)
  intro n ω ω' hω
  simp only [Set.mem_ofPred_eq, hut n ω ω' hω, hIs n ω ω' hω, Pi.zero_apply]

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
/-- **`thm:semipar`(c), branch (vi) (grids, unknown smoothness), the one-step estimator with the pilot and `Î` under
the truth.** Hypotheses of `semipar_globalmle_onestep_52e` (Assumption H, `ass:K`(i) at every `η ∈ H`, G at `η*`, the
grid setting, `h_⋆` `C¹`). For every one-step centre `es ∈ H × [0,1]` (e.g. `(η*,0)`), every pilot `ũₙ` that is a
statistic of the stage-`n` data and `O_P(1)` under some `e₁ ∈ H × [0,1]` (e.g. the truth `(η₀,1)`), and every
stage-statistic `Î` admissible under `e₁`, the one-step estimator `T` satisfies `T = Γₙ⁻¹Zₙ + o_P(1)` and, when
measurable, `T ⇒ N(0,Γ⁻¹)` under every `(η,t) ∈ H × [0,1]`, in particular under the truth. -/
theorem semipar_globalmle_onestep_truth_52i (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2)))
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
    (hΓ : Γ.PosDef) (A : P3Atoms (p + 2) (r + 1) N) :
    let hAa := hH.aug_AssHS hs1 hA
    let hKa := hH.augLS_centAssKi_all hs1 hKη
    let hGa := slice_transfer (hs := hs) (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0,
        centEnv γ (h n) a ω ^ 2 ≤ C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG
    let D := (centNuisCovU hAa hKa hU hx₀ N (centDelta Dd (augLS L hs (augJ ηs 0)) x₀ h) noise h m
      (centDelta_pos (hAa.F _ (slice_mem hηs)) hd hh hh1 hDd0 hGa) hh hh1 hm).toCovData
    let P := D.toModel A
    ∀ es ∈ augSet H (Icc 0 1), ∀ e₁ ∈ augSet H (Icc 0 1), ∀ (ut : ℕ → P.Ω → P3Vec (p + 2))
      (Ihat : ℕ → P.Ω → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ) (T : ℕ → P.Ω → P3Vec (p + 2)),
      P3OP (P.QM e₁) ut → D.IsStageStat ut → D.IsStageStat Ihat →
      (∀ i j, TendstoInMeasure (P.QM e₁)
        (fun n ω => P3norm (P.Δ n) (Ihat n ω - P.Info n (ut n ω) es) i j) atTop 0) →
      P.IsOneStep es (centCalU (hAa.E _ (slice_mem hηs)) (hAa.F _ (slice_mem hηs)) hU hUc hx₀
        (hAa.logScale _ (slice_mem hηs)) N (augJ ηs 0) (centDelta Dd (augLS L hs (augJ ηs 0)) x₀ h) noise h m
        (centDelta_pos (hAa.F _ (slice_mem hηs)) hd hh hh1 hDd0 hGa) hh hh1 hm) ut Ihat T →
      ∀ e ∈ augSet H (Icc 0 1), P.Expand T e ∧ ((∀ n, AEMeasurable (T n) (P.QM e)) →
        TendstoInDistribution T atTop id (fun _ => P.QM e) (multivariateGaussian 0 Γ⁻¹)) := by
  intro hAa hKa hGa D P es hes e₁ he₁ ut Ihat T hpilot hst hIs hadm hT
  have hG2a := slice_transfer (hs := hs) (P := fun F => Tendsto (fun n => P3norm (fun a => centDelta Dd F x₀ h n a)
    (p3JmatS h (fun n a => centSym F x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) hG2
  obtain ⟨-, -, -, hcondH⟩ := centNuisS_ingredientsU hAa hKa hU hx₀ hd N noise h m hh hh1 hm htend hDm
    hDd hDd0 hDf hgrid (slice_mem hηs) hGa hG2a hΓ A
  have hc := (hcondH e₁ he₁).1.1
  have hpilot0 : P3OP (P.QM P.η0) ut := D.op_stage_transfer A hc hst hpilot
  have hadm0 : P.AdmissibleI es ut Ihat := admissibleI_stage_transfer_52i D A hc es hst hIs hadm
  exact hH.semipar_globalmle_onestep_52e hs1 hA hKη hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ A es hes ut Ihat T hpilot0 hst hIs hadm0 hT

end HStar

end SemiparGrid52e

end MLEJets.Bridge
