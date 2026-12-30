import MLEJets.Bridge.SemiparGridBvm_52e
import MLEJets.Bridge.GridNuisLan_52e

/-!
# `thm:semipar`, branch (v) (grids, known smoothness): part (a) at the truth, and the branch bundle

`supp/semipar.tex`, `thm:semipar`(a): "the model is locally asymptotically normal in `ϑ` with the same `Δₙ` and, to
first order, the same `Γₙ` as the working family at `(ϑ₀,η₀)`". For the augmented grid model (`hH.aug M`), at every
`(η,t) ∈ H × [0,1]`, in particular the truth `(η₀,1)` (the model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)`):

* **`semipar_grid_lan_52e`**: `LANAt` (norming `Δ_h`, the working family's), `LamMinimaxAt` (part (b)), and
  `Γₙ(η,t) → Γ`, the working family's limit;
* **`semipar_grid_score_52e`**: the score at `(η,t)` differs from the working family's score `Zₙ(η₀,0)` by `o_P(1)`
  under `P_{ϑ₀,(η,t)}`, the laws are mutually contiguous, and `Zₙ(η,t) ⇒ N(0,Γ)` (`thm:lk-main`(c2)–(c3), the
  paper's proof of (a));
* **`semipar_grid_paper_52e`**: the branch-(v) bundle: (a)–(b) (`semipar_grid_lan_52e`, `semipar_grid_score_52e`),
  (c) ML (`semipar_grid_ML_52e`, `semipar_grid_ML_truth_52e`), one-step (`semipar_grid_onestep_52e`), posterior
  (`semipar_grid_bvm_52e`), and the minimax bound at the truth (`semipar_grid_lam_truth_52e`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats
open scoped Matrix.Norms.L2Operator
open GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Cs : ℝ}
  (hH : HStar hs hs' γ' ch Cs) (M : P3FoldModelABH q r d)
  {H' : Set (P3Vec r)} {CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`thm:semipar`(a)–(b), grid branch (v)**: at every `(η,t) ∈ H × [0,1]`, in particular the truth `(η₀,1)`, the
Gaussian experiment of the grid data of the augmented model is LAN with the working family's norming `Δ_h`, satisfies
the local asymptotic minimax bound, and `Γₙ(η,t) → Γ` (the working family's limit). Hypotheses: those of
`semipar_grid_lam_52e`. -/
theorem semipar_grid_lan_52e (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q (r + 1) M.N) (hB : M.AssBC2H)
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
    ∀ e ∈ (hH.aug M).H, LANAt M'.toFoldCov.toCovData.covData.toExper e ∧
      LamMinimaxAt M'.toFoldCov.toCovData.covData.toExper e ∧
      Tendsto (fun n => M'.toFoldCov.toCovData.covData.toExper.Γ n e) atTop (𝓝 Γ) := by
  intro M' e he
  obtain ⟨H'', CN'', hJa⟩ := hH.aug_Hi M hJ
  have hB2a := hH.aug_B2 M hB2
  have hevena := hH.aug_even M heven
  have hm0 : ((hH.aug M).ϑ0, (hH.aug M).η0) ∈ (hH.aug M).U ×ˢ (hH.aug M).H :=
    ⟨(hH.aug M).ϑ0_mem, (hH.aug M).η0_mem⟩
  exact P3FoldModelABH.grid_lan_nuis_H_52e (hH.aug M) hq hN A (hH.aug_assBC2H M hB) hd hDm hDd hDd0 hDf hgrid
    hB2a.Aω_nonneg (fun η => hB2a.hf _ hm0 η) (fun η => hB2a.hf' _ hm0 η) (hevena _ hm0)
    (hH.aug_dθ_even0 M heven) (fun a η _ => hB2a.hd _ hm0 a η) (fun a η _ => hB2a.hd' _ hm0 a η) hh0 hγd
    (hH.aug_hC1 M hC1) hnoise nobs (hH.aug_hC2 M hC2) hΓ hJa
    (fH := fun e ω => augF' hs hs' M f' ((hH.aug M).ϑ0, e) ω)
    (fun e he ω => hB2a.hf _ ⟨(hH.aug M).ϑ0_mem, he⟩ ω) (fun e he ω => hB2a.hf' _ ⟨(hH.aug M).ϑ0_mem, he⟩ ω) he

/-- **The score and the laws at `(η,t)` against the working family's** (the paper's proof of (a): `thm:lk-main`(c2),
(c3)): for the augmented model (any atoms), `Γₙ(η₀,0) → Γ`, and for every `(η,t) ∈ H × [0,1]` (in particular the
truth) the grid-data laws at `(η,t)` and at `(η₀,0)` are mutually contiguous, `Zₙ(η,t) - Zₙ(η₀,0) → 0` under
`P_{ϑ₀,(η,t)}` (`Zₙ(η₀,0)` is the working family's score at `(ϑ₀,η₀)`), and `Zₙ(η,t) ⇒ N(0,Γ)`. -/
theorem semipar_grid_score_52e (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q (r + 1) M.N) (hB : M.AssBC2H)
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
    let P := ((hH.aug M).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).toFoldCov.toCovData.toModel A
    Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) ∧
    ∀ e ∈ (hH.aug M).H, P3MutContig (fun n => P.Pn n 0 e) (fun n => P.Pn n 0 P.η0) ∧
      TendstoInMeasure (P.QM e) (fun n ω => P.Z n e ω - P.Z n P.η0 ω) atTop 0 ∧
      TendstoInDistribution (fun n => P.Z n e) atTop id (fun _ => P.QM e)
        (ProbabilityTheory.multivariateGaussian 0 Γ) := by
  intro P
  obtain ⟨H'', CN'', hJa⟩ := hH.aug_Hi M hJ
  obtain ⟨hΓn, -, hHt⟩ := P3FoldModelABH.nuis_transfer_H (M := hH.aug M) hq hN A (hH.aug_assBC2H M hB) hd hDm hDd
    hDd0 hDf hgrid (hH.aug_B2 M hB2) (hH.aug_even M heven) hh0 hγd (hH.aug_hC1 M hC1) hnoise nobs
    (hH.aug_hC2 M hC2) hΓ hJa A
  exact ⟨hΓn, hHt⟩

/-- **`thm:semipar`, branch (v) (`thm:main1`(b) on grids, known smoothness): the bundle**. The augmented
grid model `HStar.aug` (`lem:semiaug`, transfers in `SemiparGrid{Aug,Transfer,Hi}_52e.lean`) and:
(a) LAN with the working norming and limit at every `(η,t)` (`semipar_grid_lan_52e`) and the score/contiguity
transfer (`semipar_grid_score_52e`); (b) the minimax bound at the truth (`semipar_grid_lam_truth_52e`); (c) ML with the
nuisance fixed at any `η*` or maximised over `H` (`semipar_grid_ML_52e`, at the truth `semipar_grid_ML_truth_52e`),
the one-step estimator (`semipar_grid_onestep_52e`), and the posterior (`semipar_grid_bvm_52e`), all under `f_⋆`. -/
theorem semipar_grid_paper_52e :
    (type_of% @semipar_grid_lan_52e) ∧
    (type_of% @semipar_grid_score_52e) ∧
    (type_of% @semipar_grid_lam_truth_52e) ∧
    (type_of% @semipar_grid_ML_52e) ∧
    (type_of% @semipar_grid_ML_truth_52e) ∧
    (type_of% @semipar_grid_onestep_52e) ∧
    (type_of% @semipar_grid_bvm_52e) :=
  ⟨@semipar_grid_lan_52e, @semipar_grid_score_52e, @semipar_grid_lam_truth_52e, @semipar_grid_ML_52e,
    @semipar_grid_ML_truth_52e, @semipar_grid_onestep_52e, @semipar_grid_bvm_52e⟩

end HStar

end SemiparGrid52e

end MLEJets.Bridge
