import MLEJets.Bridge.P3OneStepNuisPaperH
import MLEJets.Bridge.P3StageOPTransfer

/-!
# `thm:onestep` and `prop:uniform` with nuisance, known smoothness, with the norming at `η*` (the paper's form)

`supp/part3.tex`, `thm:onestep`, `prop:uniform` (known smoothness, with nuisance): Assumptions A–C for the model
`ϑ ↦ f_{ϑ,η*}` and Assumption H; `Δ_h = Δ_h(η*) = diag(J_h(η*))^{-1/2}` and `Γ = Γ(η*)` (the paper's remark after
`thm:onestep`), the pilot `O_P(1)` under `P₀ = P_{ϑ₀,η₀}`.

* `P3FoldModelABH.rebaseH`: the same model with base nuisance `η*` (`η* ∈ H`); every field but `η₀` is unchanged,
  so A–B on `U × H`, `AssBC2H`, `ass:H`(i) (`P3AssHi`) transfer definitionally;
* **`P3FoldModelABH.P3_thm_onestep_nuis_paper_star`**: `P3_thm_onestep_nuis_paper` (38l) for `rebaseH η*` (A–C at
  `η*`), with the pilot condition moved from `P_{ϑ₀,η*}` to `P₀` by `P3CovData.op_stage_transfer` (contiguity of
  the grid-data laws at `η₀` and `η*`, from the (c)-conditions of the rebased model at `η₀ ∈ H`);
* **`P3FoldModelABH.P3_prop_uniform_nuis_paper_star`**: `P3_prop_uniform_nuis_paper` for `rebaseH η*`.

No change of norming (`lem:pc-norm`) is used: the model is normed at `η*` from the start; Assumption C at `η₀`
(part of `ass:H`(ii) in the paper) is not needed.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelABH

/-- The model with base nuisance `η* ∈ H` (all other fields unchanged). -/
def rebaseH (M : P3FoldModelABH q r d) (ηs : P3Vec r) (hηs : ηs ∈ M.H) : P3FoldModelABH q r d :=
  { M with η0 := ηs, η0_mem := hηs }

/-- `ass:H`(i) does not involve the base nuisance. -/
theorem P3AssHi_rebaseH {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
    {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
    {ηs : P3Vec r} (hηs : ηs ∈ M.H) : (M.rebaseH ηs hηs).P3AssHi H' γ' CN dηfJ dηdJ where
  isOpen := hJ.isOpen
  convex := hJ.convex
  γ'_gt := hJ.γ'_gt
  CN_nonneg := hJ.CN_nonneg
  U_convex := hJ.U_convex
  H_compact := hJ.H_compact
  H_sub := hJ.H_sub
  pos := hJ.pos
  C2 := hJ.C2
  hasDeriv_a := hJ.hasDeriv_a
  hasDeriv_fJ := hJ.hasDeriv_fJ
  hasDeriv_dJ := hJ.hasDeriv_dJ
  bd_fJ := hJ.bd_fJ
  bd_dJ := hJ.bd_dJ

/-- **`thm:onestep` (known smoothness, with nuisance), the paper's form.** Assumptions A–B and the `C²`-in-`ϑ`
clause on `U × H` (`hB`, `hfH`, `hfH'`), Assumptions A–C for the model at `η* ∈ H` (`hfω`, `hfω'`, `hgω`, `hgω'`,
evenness `hfe`, `hde` at `(ϑ₀,η*)`, `hC1`, `hC2`, `Γ ≻ 0` with `J_h(η*)`), `ass:H`(i) on `U × H'` (`hJ`), the grid
design in a bounded `D` with `|D̄| > 0`, `|∂D| = 0`, `h → 0`, no noise coordinate; norming `Δ_h(η*)`, limit `Γ(η*)`.
For a pilot `ũ = Δ_h(η*)⁻¹(θ̃-θ₀) = O_P(1)` under `P₀`, computed from the grid data, `Î ∈ {Iₙ(θ̃,η*), J_h(θ̃,η*)}`,
the one-step estimator `T = ũ + (ΔÎΔ)⁻¹Δ∇ℓₙ(θ̃,η*)` (`T = ũ` if `θ̃ ∉ U` or `Î` singular) satisfies, for every
`η ∈ H`, `T = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` (`Γₙ → Γ(η*)`) and, when measurable, `T ⇒ N(0,Γ(η*)⁻¹)`. -/
theorem P3_thm_onestep_nuis_paper_star (M : P3FoldModelABH q r d) {ηs : P3Vec r} (hηs : ηs ∈ M.H) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q r M.N) (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, ηs)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, ηs) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, ηs) (-η) = M.fθ (M.ϑ0, ηs) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, ηs) a (-η) = M.dθ (M.ϑ0, ηs) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, ηs) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, ηs) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * (M.rebaseH ηs hηs).toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm (((M.rebaseH ηs hηs).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      ((M.rebaseH ηs hηs).toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
:
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let Ms := M.rebaseH ηs hηs
    let M' := Ms.toAB.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    ∀ (ut : ℕ → P.Ω → P3Vec q) (Ihat : ℕ → P.Ω → Matrix (Fin q) (Fin q) ℝ) (T : ℕ → P.Ω → P3Vec q),
      P3OP (P.QM M.η0) ut → M'.toFoldCov.toCovData.IsStageStat ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) ηs)) →
      P.IsOneStep ηs M'.calUΘ ut Ihat T →
      ∀ η ∈ M.H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro cD Ms M' P ut Ihat T hpilot hstat hIh hT
  obtain ⟨-, -, -, -, -, hHc⟩ := onestep_ingredients_nuis_H Ms hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1 hnoise nobs hC2 hΓ (P3AssHi_rebaseH hJ hηs) hfH hfH' hηs
  obtain ⟨hcont, -, -⟩ := hHc M.η0 M.η0_mem
  have hpilot' : P3OP (P.QM P.η0) ut := M'.toFoldCov.toCovData.op_stage_transfer _ hcont.1 hstat hpilot
  exact P3_thm_onestep_nuis_paper Ms hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1 hnoise nobs hC2 hΓ (P3AssHi_rebaseH hJ hηs) hfH hfH' hηs ut Ihat T hpilot' hstat hIh hT

/-- **`prop:uniform` (known smoothness, with nuisance), the paper's form** (assumptions of
`P3_thm_onestep_nuis_paper_star`): with `θ_u = (ϑ₀ + Δ_h(η*)u, η*)`, for every `T`, under `P_{ϑ₀,η*}`,
`sup_{|u|≤T}|Δ∇ℓₙ(θ_u) - Zₙ(η*) + Γu| → 0` in probability, and `sup_{|u|≤T}` of the entries of `ΔIₙ(θ_u)Δ - Γ` and of
`ΔJ_h(θ_u)Δ - Γ` tends to `0` (`Δ = Δ_h(η*)`, `Γ = Γ(η*)`). -/
theorem P3_prop_uniform_nuis_paper_star (M : P3FoldModelABH q r d) {ηs : P3Vec r} (hηs : ηs ∈ M.H) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q r M.N) (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, ηs)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, ηs) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, ηs) (-η) = M.fθ (M.ϑ0, ηs) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, ηs) a (-η) = M.dθ (M.ϑ0, ηs) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, ηs) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, ηs) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * (M.rebaseH ηs hηs).toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm (((M.rebaseH ηs hηs).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      ((M.rebaseH ηs hηs).toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
:
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let Ms := M.rebaseH ηs hηs
    let M' := Ms.toAB.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    (∀ T ε : ℝ, 0 < ε → Tendsto (fun n => P.QM ηs {ω | ∃ u : P3Vec q, ‖u‖ ≤ T ∧
      ε ≤ ‖P.score n u ηs ω - P.Z n ηs ω + P3act Γ u‖}) atTop (𝓝 0)) ∧
    (∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P3norm (P.Δ n) (P.Info n u ηs) - Γ) i j| ≤ ε ∧ |(P3norm (P.Δ n) (M'.JwU cD n u ηs) - Γ) i j| ≤ ε) :=
  P3_prop_uniform_nuis_paper (M.rebaseH ηs hηs) hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1 hnoise nobs hC2 hΓ (P3AssHi_rebaseH hJ hηs) hfH hfH' hηs

end P3FoldModelABH

end MLEJets.Bridge
