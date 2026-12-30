import MLEJets.Bridge.SemiparGridPaper_52e
import MLEJets.Bridge.P3GridLam
import MLEJets.Bridge.P3StageOPTransfer

/-!
# `thm:semipar`, branch (v) (grids, known smoothness): LAN and minimax at the truth, one-step estimator

`supp/semipar.tex`, `thm:semipar`, branch "Theorem `main1`(b) on grids":

* (a)–(b) **`semipar_grid_lam_52e`**: for the augmented grid model (`hH.aug M`, nuisance `(η,t) ∈ H × [0,1]`), at
  every `(η,t)`, in particular the truth `(η₀,1)` (`f_⋆`), the Gaussian experiment of the grid data satisfies the local
  asymptotic minimax bound `LamMinimaxAt` (Hájek–Le Cam, scale `Δ_h`, the working family's norming) and
  `Γₙ(η,t) → Γ`, the working family's limit: the minimax bound in the model with `h_⋆` (and `η₀`) known is `Γ⁻¹`
  on the scale `Δ_h`, the working family's (the paper's (b); attainment: `semipar_grid_ML_52e` and the one-step
  estimator below). (`thm:nuislan`(a) applied to the augmented family with reference nuisance `(η₀,0)`: Assumption C
  at the truth from the same assumption for the working family at `η₀`.)
* (c) **`semipar_grid_onestep_52e`**: the one-step estimator from `(η*,0)` (the working family with nuisance `η*`)
  and any pilot `O_P(1)` under any `(η₁,t₁)` (e.g. the truth), computed from the grid data, satisfies
  `T = Γₙ⁻¹Zₙ + o_P(1)` and `T ⇒ N(0,Γ⁻¹)` under every `(η,t) ∈ H × [0,1]`, in particular under `f_⋆`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

open P3FoldModelAB (InBox)

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Cs : ℝ}
  (hH : HStar hs hs' γ' ch Cs) (M : P3FoldModelABH q r d)
  {H' : Set (P3Vec r)} {CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- Evenness of the score symbols at the base point of the augmented model. -/
lemma aug_dθ_even0 (heven : M.EvenH) (a : Fin q) (η : Fin d → ℝ) :
    (hH.aug M).dθ ((hH.aug M).ϑ0, (hH.aug M).η0) a (-η) = (hH.aug M).dθ ((hH.aug M).ϑ0, (hH.aug M).η0) a η := by
  have h := P3FoldModelAB.dθ_even (M := (hH.aug M).toAB) (P3FoldModelABH.toAB_even (hH.aug_even M heven))
    (p := ((hH.aug M).ϑ0, (hH.aug M).η0)) (hH.aug M).ϑ0_mem a η
  rwa [(hH.aug M).toAB_dθ (p := ((hH.aug M).ϑ0, (hH.aug M).η0)) (hH.aug M).η0_mem] at h

/-- **`thm:semipar`(a)–(b), grid branch (v)**: at every `(η,t) ∈ H × [0,1]` (in particular the truth `(η₀,1)`), the
local asymptotic minimax bound holds for the Gaussian experiment of the grid data of the augmented model, and
`Γₙ(η,t) → Γ` (the working family's limit, on the working family's scale `Δ_h`). Hypotheses: those of
`semipar_grid_ML_52e` without the box `Θ` and Assumption D. -/
theorem semipar_grid_lam_52e (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q (r + 1) M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) :
    let M' := (hH.aug M).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    ∀ e ∈ (hH.aug M).H, LamMinimaxAt M'.toFoldCov.toCovData.covData.toExper e ∧
      Tendsto (fun n => M'.toFoldCov.toCovData.covData.toExper.Γ n e) atTop (𝓝 Γ) := by
  intro M' e he
  obtain ⟨H'', CN'', hJa⟩ := hH.aug_Hi M hJ
  have hB2a := hH.aug_B2 M hB2
  have hevena := hH.aug_even M heven
  have hm0 : ((hH.aug M).ϑ0, (hH.aug M).η0) ∈ (hH.aug M).U ×ˢ (hH.aug M).H :=
    ⟨(hH.aug M).ϑ0_mem, (hH.aug M).η0_mem⟩
  exact P3FoldModelABH.grid_lamMinimax_nuis_H (hH.aug M) hq hN A (hH.aug_assBC2H M hB) hd hDm hDd hDd0 hDf hgrid
    hB2a.Aω_nonneg (fun η => hB2a.hf _ hm0 η) (fun η => hB2a.hf' _ hm0 η) (hevena _ hm0)
    (hH.aug_dθ_even0 M heven) (fun a η _ => hB2a.hd _ hm0 a η) (fun a η _ => hB2a.hd' _ hm0 a η) hh0 hγd
    (hH.aug_hC1 M hC1) hnoise nobs (hH.aug_hC2 M hC2) hΓ hJa
    (fH := fun e ω => augF' hs hs' M f' ((hH.aug M).ϑ0, e) ω)
    (fun e he ω => hB2a.hf _ ⟨(hH.aug M).ϑ0_mem, he⟩ ω) (fun e he ω => hB2a.hf' _ ⟨(hH.aug M).ϑ0_mem, he⟩ ω) he

/-- **`thm:semipar`(a)–(b) at the truth**: `semipar_grid_lam_52e` at `(η₀,1)`, the law with spectral density
`f_⋆ = f_{ϑ₀,η₀}(1+h_⋆)`. -/
theorem semipar_grid_lam_truth_52e (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q (r + 1) M.N)
    (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) :
    let M' := (hH.aug M).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    LamMinimaxAt M'.toFoldCov.toCovData.covData.toExper (augJ M.η0 1) ∧
      Tendsto (fun n => M'.toFoldCov.toCovData.covData.toExper.Γ n (augJ M.η0 1)) atTop (𝓝 Γ) :=
  hH.semipar_grid_lam_52e M hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hh0 hγd hC1 hnoise nobs hC2 hΓ hJ _
    (hH.aug_truth_mem M)

/-- **`thm:semipar`(c), grid branch (v), the one-step estimator.** Hypotheses of `semipar_grid_lam_52e`. For every
`η* ∈ H`, a pilot `ũ = O_P(1)` under any `(η₁,t₁) ∈ H × [0,1]` (e.g. the truth), computed from the grid data, and
`Î ∈ {Iₙ(ũ,(η*,0)), J_h(ũ,(η*,0))}` (the working family's information at `η*`), the one-step estimator from `(η*,0)`
(the working family's one-step estimator with nuisance `η*`) satisfies, under every `(η,t) ∈ H × [0,1]` (in particular
the truth), `T = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable, `T ⇒ N(0,Γ⁻¹)`. -/
theorem semipar_grid_onestep_52e (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q (r + 1) M.N)
    (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) {ηs : P3Vec r} (hηs : ηs ∈ M.H)
    {e₁ : P3Vec (r + 1)} (he₁ : e₁ ∈ (hH.aug M).H) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := (hH.aug M).toAB.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    ∀ (ut : ℕ → P.Ω → P3Vec q) (Ihat : ℕ → P.Ω → Matrix (Fin q) (Fin q) ℝ) (T : ℕ → P.Ω → P3Vec q),
      P3OP (P.QM e₁) ut → M'.toFoldCov.toCovData.IsStageStat ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) (augJ ηs 0)) ∨
        Ihat = (fun n ω => M'.JwU cD n (ut n ω) (augJ ηs 0))) →
      P.IsOneStep (augJ ηs 0) M'.calUΘ ut Ihat T →
      ∀ e ∈ (hH.aug M).H, P.Expand T e ∧ ((∀ n, AEMeasurable (T n) (P.QM e)) →
        TendstoInDistribution T atTop id (fun _ => P.QM e) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro cD M' P ut Ihat T hpilot hstat hIh hT
  obtain ⟨H'', CN'', hJa⟩ := hH.aug_Hi M hJ
  have hB2a := hH.aug_B2 M hB2
  have hevena := hH.aug_even M heven
  have hBa := hH.aug_assBC2H M hB
  have hC1a := hH.aug_hC1 M hC1
  have hC2a := hH.aug_hC2 M hC2
  have hm0 : ((hH.aug M).ϑ0, (hH.aug M).η0) ∈ (hH.aug M).U ×ˢ (hH.aug M).H :=
    ⟨(hH.aug M).ϑ0_mem, (hH.aug M).η0_mem⟩
  obtain ⟨-, -, hHt⟩ := P3FoldModelABH.nuis_transfer_H (M := hH.aug M) hq hN A hBa hd hDm hDd hDd0 hDf
    hgrid hB2a hevena hh0 hγd hC1a hnoise nobs hC2a hΓ hJa
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU)
  obtain ⟨hctg, -, -⟩ := hHt e₁ he₁
  have hpilot' : P3OP (P.QM P.η0) ut := M'.toFoldCov.toCovData.op_stage_transfer _ hctg.1 hstat hpilot
  exact P3FoldModelABH.P3_thm_onestep_nuis_paper (hH.aug M) hq hN A hBa hd hDm hDd hDd0 hDf hgrid
    hB2a.Aω_nonneg (fun η => hB2a.hf _ hm0 η) (fun η => hB2a.hf' _ hm0 η) (hevena _ hm0)
    (hH.aug_dθ_even0 M heven) (fun a η _ => hB2a.hd _ hm0 a η) (fun a η _ => hB2a.hd' _ hm0 a η) hh0 hγd
    hC1a hnoise nobs hC2a hΓ hJa
    (fH := fun e ω => augF' hs hs' M f' ((hH.aug M).ϑ0, e) ω)
    (fun e he ω => hB2a.hf _ ⟨(hH.aug M).ϑ0_mem, he⟩ ω) (fun e he ω => hB2a.hf' _ ⟨(hH.aug M).ϑ0_mem, he⟩ ω)
    (hH.aug_slice_mem M hηs) ut Ihat T hpilot' hstat hIh hT

end HStar

end SemiparGrid52e

end MLEJets.Bridge
