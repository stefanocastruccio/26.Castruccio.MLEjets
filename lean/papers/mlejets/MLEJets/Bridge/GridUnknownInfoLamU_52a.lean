import MLEJets.Bridge.GridPaperF
import MLEJets.Bridge.GridCentNuisPaperU_51j
import MLEJets.Bridge.GridCentNuisCondU_51j
import MLEJets.Bridge.GridUnknownOneStepU_51m

/-!
# `thm:grid`(c)(a) and the minimax bound on the unclipped model

`grid_paper_F_unknown` states the information clause (a) and the minimax bound on the clipped model `centNuisCov`.
Here both are restated on the true (unclipped) model `centNuisCovU` (`centModelU`: parameter set `A_h⁻¹U`), which is
the model of the unclipped one-step and ML clauses:

* **`grid_paper_F_unknown_infoLam_U_52a`**: (a) `Δ_hĨ_h(ϑ₀,η*)Δ_h → Γ` and `Δ_h{I_h(η) - Ĩ_h(ϑ₀,η*)}Δ_h → 0` for
  every `η ∈ H`, and `LamMinimaxAt` with `Γₙ(η) → Γ` at every `η ∈ H`, for the experiment of the unclipped model
  (information from `centNuisS_ingredientsU`, the Whittle limit from `grid_paper_F_unknown` (model-free), the
  minimax part from `centNuis_condsU`, as `gridS_lamMinimax_nuis`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section unknownU

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 1600000 in
/-- **Main-text `thm:grid`(c)(a) and the minimax bound, smoothness unknown, on the unclipped model**: with the norming
`Δ_h(η*)`, (a) `Δ_hĨ_h(ϑ₀,η*)Δ_h → Γ` and `Δ_h{I_h(η) - Ĩ_h(ϑ₀,η*)}Δ_h → 0` for every `η ∈ H` (information of the
true model `centNuisCovU`); no estimator does better than `N(0,Γ⁻¹)` at any `η ∈ H` (`LamMinimaxAt` for the
Gaussian experiment of the true model, `Γₙ(η) → Γ`). -/
theorem grid_paper_F_unknown_infoLam_U_52a (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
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
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let D := (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    let Mw := centModel (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs (centDelta Dd (L ηs) x₀ h)
      noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm
    -- (a) information
    (Tendsto (fun n => P3norm (P.Δ n) (Mw.JwS cD n 0)) atTop (𝓝 Γ) ∧
      ∀ η ∈ H, Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 η - Mw.JwS cD n 0)) atTop (𝓝 0)) ∧
    -- no estimator does better
    (∀ η ∈ H, LamMinimaxAt D.covData.toExper η ∧ Tendsto (fun n => D.covData.toExper.Γ n η) atTop (𝓝 Γ)) := by
  intro cD D P Mw
  have hΔpos := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  -- the clipped statement (for the Whittle part, which does not involve the model)
  have A' : P3Atoms (p + 2) r N := A
  obtain ⟨⟨hJc, -⟩, -, -⟩ := grid_paper_F_unknown hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ A'
  have eU : P.Δ = centDelta Dd (L ηs) x₀ h := rfl
  have ec : ((centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m hΔpos hh hh1 hm).toCovData.toModel
      A').Δ = centDelta Dd (L ηs) x₀ h := rfl
  rw [ec] at hJc
  have hJ : Tendsto (fun n => P3norm (P.Δ n) (Mw.JwS cD n 0)) atTop (𝓝 Γ) := by rw [eU]; exact hJc
  -- the unclipped ingredients
  obtain ⟨-, -, -, hcondH⟩ := centNuisS_ingredientsU hH hKη hU hx₀ hd N noise h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  refine ⟨⟨hJ, fun η hη => ?_⟩, fun η hη => ?_⟩
  · obtain ⟨-, -, hΓη, -⟩ := hcondH η hη
    have := hΓη.sub hJ
    rw [sub_self] at this
    refine this.congr fun n => ?_
    rw [P3norm_sub]; rfl
  · -- minimax on the unclipped model (as `gridS_lamMinimax_nuis`, with `centNuis_condsU`)
    obtain ⟨CG, hCG⟩ := hG
    have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
    have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔpos hcD (fun n a => rfl) hCG
    have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
    obtain ⟨-, hcond⟩ := centNuis_condsU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m hΔpos hh hh1 hm hDd
      hDd0 hgrid' hES A
    have hcm := D.isCovModel_toModel A
    obtain ⟨hE, -⟩ := hcond η hη
    obtain ⟨-, -, hΓη, -⟩ := hcondH η hη
    refine ⟨lamMinimaxAt_of_nuisCondEigen hcm.cov.isCovExper_toExper hE, ?_⟩
    exact hΓη.congr fun n => (D.covData_info_eq_Γn A n η).symm

end unknownU

end MLEJets.Bridge
