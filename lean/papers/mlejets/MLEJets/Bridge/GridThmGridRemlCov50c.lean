import MLEJets.Bridge.GridCompanion5bFallback
import MLEJets.Bridge.P3ProfGridL2
import MLEJets.Bridge.P3OneStepNuisPaper
import MLEJets.Bridge.GridCoverage50c
import MLEJets.Bridge.GridCentRemlNuis50c

/-!
# Main-text `thm:grid`, known smoothness: "Theorems `thm:efficiency` and `thm:main1` apply", REML / profile ML and
# standard errors / coverage

`thm:grid` says that `thm:efficiency` applies on grids. `thm:efficiency`(c) includes, for an unknown mean linear in
known covariates, the restricted (REML) and profile maximum likelihood estimators; `thm:efficiency`(b) includes
"standard errors from the Fisher information at the estimate are asymptotically correct, so the confidence intervals
have the nominal coverage".

* **`P3FoldModelABH.grid_paper_F_known_ML_REML`** (known smoothness, general `P3FoldModelABH`, nuisance `η ∈ H`):
  under the hypotheses of `grid_paper_F_known_ML` plus `r₀` linearly independent regressors `Xₙ` and contrasts
  spanning `{v : Xₙᵀv = 0}`: all the conclusions of `grid_paper_F_known_ML` ((a), minimax, one step, ML fixed / joint)
  **and** those of `P3_thm_grid_reml_paper_H` (REML, nuisance fixed or joint, under every `η ∈ H` and every mean)
  **and** those of `P3_thm_grid_prof_paper_H` (profile ML, the same).
* **`P3FoldModelABH.grid_paper_F_known_coverage`** (same model, hypotheses of the one-step clause of
  `grid_paper_F_known_ML`): for every `η* ∈ H`, `InfoUnif η*` on the model of the one-step clause and on the model of
  the ML clause, and for every true `η` and every estimator `Tₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}` (as delivered by the
  one-step and ML clauses) and every coordinate `a`: the information at `(Tₙ, η*)` is consistent, the standard error
  `seLoc` is asymptotically correct, `Tₙ,ₐ/seLoc ⇒ N(0,1)` and the intervals have the nominal coverage
  (`P3Model.studentized_coverage`).
* **`grid_paper_F_unknown_coverage`** (unknown smoothness, centred coordinates, model of `grid_paper_F_unknown`,
  hypotheses of `centNuisS_ingredients`): the same standard-error / coverage conclusions.
* **`thm_grid_general_bundle_50c`**: `thm_grid_general_bundle_FB` with these pieces added, together with unknown-`ν`
  REML (`grid_paper_globalmle_unknown_box_reml`, `centNuis_globalmle_transfer_reml`) and the general coverage
  theorems (`P3Model.studentized_coverage`, `P3Model.studentized_coverage_orig`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelABH

variable {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **Main-text `thm:grid`, known smoothness, with ML, REML and profile ML** ("Theorems `thm:efficiency` and
`thm:main1` apply", including `thm:efficiency`(c) for an unknown mean). Hypotheses of `grid_paper_F_known_ML` plus
regressors `Xₙ` (injective) and contrasts `Aₙ` spanning `ker Xₙᵀ`. Conclusions: those of `grid_paper_F_known_ML`,
of `P3_thm_grid_reml_paper_H` and of `P3_thm_grid_prof_paper_H`. -/
theorem grid_paper_F_known_ML_REML (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, P3FoldModelAB.InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      P3FoldModelAB.InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) (hHi : (interior M.H).Nonempty)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    (type_of% (grid_paper_F_known_ML hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise
      nobs hC2 hΓ hAssD hJ hHv hHi)) ∧
    (type_of% (P3_thm_grid_reml_paper_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1
      hnoise nobs hC2 hΓ hAssD hJ hHv hHi X hX Ac hspan hk)) ∧
    (type_of% (P3_thm_grid_prof_paper_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1
      hnoise nobs hC2 hΓ hAssD hJ hHv hHi X hX Ac hspan hk)) :=
  ⟨grid_paper_F_known_ML hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise
      nobs hC2 hΓ hAssD hJ hHv hHi,
    P3_thm_grid_reml_paper_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1
      hnoise nobs hC2 hΓ hAssD hJ hHv hHi X hX Ac hspan hk,
    P3_thm_grid_prof_paper_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1
      hnoise nobs hC2 hΓ hAssD hJ hHv hHi X hX Ac hspan hk⟩

/-- **Main-text `thm:grid`, known smoothness: standard errors and coverage** (`thm:efficiency`(b), last sentence,
on grids; general `P3FoldModelABH`, nuisance `η ∈ H`). Hypotheses: those of the one-step clause of
`grid_paper_F_known_ML` (no box, no Assumption D, no convexity of `H` needed). For the model `P` of the one-step clause
and the model `Pl` of the ML clause: for every `η* ∈ H`, `InfoUnif η*` holds and `Γₙ(η₀) → Γ`; and for every `η`, every
estimator `Tₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}` and every coordinate `a`, the conclusions of
`P3Model.studentized_coverage` with the information at `(Tₙ, η*)` (on `P` and on `Pl`). -/
theorem grid_paper_F_known_coverage (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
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
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.toAB.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    let Pl := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A)
    Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) ∧
    (∀ ηs ∈ M.H, P.InfoUnif ηs ∧ Pl.InfoUnif ηs ∧
      (∀ η (T : ℕ → P.Ω → P3Vec q), TendstoInDistribution T atTop id (fun _ => P.QM η)
        (multivariateGaussian 0 Γ⁻¹) → ∀ a : Fin q,
        (∀ i j, TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
          (fun n ω => P3norm (P.Δ n) (P.Info n (T n ω) ηs) i j) (Γ i j)) ∧
        0 < Γ⁻¹ a a ∧
        TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop (fun n ω => P3Model.seLoc P ηs a n (T n ω))
          (Real.sqrt (Γ⁻¹ a a)) ∧
        ((∀ n, AEMeasurable (fun ω => P3Model.seLoc P ηs a n (T n ω)) (P.QM η)) →
          TendstoInDistribution (fun n ω => T n ω a / P3Model.seLoc P ηs a n (T n ω)) atTop id
            (fun _ => P.QM η) (gaussianReal 0 1) ∧
          ∀ z : ℝ, Tendsto (fun n => P.QM η {ω | |T n ω a| ≤ z * P3Model.seLoc P ηs a n (T n ω)}) atTop
            (𝓝 (gaussianReal 0 1 (Icc (-z) z))))) ∧
      (∀ η (T : ℕ → Pl.Ω → P3Vec q), TendstoInDistribution T atTop id (fun _ => Pl.QM η)
        (multivariateGaussian 0 Γ⁻¹) → ∀ a : Fin q,
        (∀ i j, TendstoInProb (Ω := fun _ => Pl.Ω) (fun _ => Pl.QM η) atTop
          (fun n ω => P3norm (Pl.Δ n) (Pl.Info n (T n ω) ηs) i j) (Γ i j)) ∧
        0 < Γ⁻¹ a a ∧
        TendstoInProb (Ω := fun _ => Pl.Ω) (fun _ => Pl.QM η) atTop (fun n ω => P3Model.seLoc Pl ηs a n (T n ω))
          (Real.sqrt (Γ⁻¹ a a)) ∧
        ((∀ n, AEMeasurable (fun ω => P3Model.seLoc Pl ηs a n (T n ω)) (Pl.QM η)) →
          TendstoInDistribution (fun n ω => T n ω a / P3Model.seLoc Pl ηs a n (T n ω)) atTop id
            (fun _ => Pl.QM η) (gaussianReal 0 1) ∧
          ∀ z : ℝ, Tendsto (fun n => Pl.QM η {ω | |T n ω a| ≤ z * P3Model.seLoc Pl ηs a n (T n ω)}) atTop
            (𝓝 (gaussianReal 0 1 (Icc (-z) z)))))) := by
  intro cD M' P Pl
  have hm0 : (M.ϑ0, M.η0) ∈ M.U ×ˢ M.H := ⟨M.ϑ0_mem, M.η0_mem⟩
  have hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η := fun a η => by
    have h := P3FoldModelAB.dθ_even (M := M.toAB) (toAB_even heven) (p := (M.ϑ0, M.η0)) M.ϑ0_mem a η
    rwa [M.toAB_dθ (p := (M.ϑ0, M.η0)) M.η0_mem] at h
  have ING := fun (ηs : P3Vec r) (hηs : ηs ∈ M.H) =>
    onestep_ingredients_nuis_H M hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2.Aω_nonneg (fun η => hB2.hf _ hm0 η)
      (fun η => hB2.hf' _ hm0 η) (heven _ hm0) hde (fun a η _ => hB2.hd _ hm0 a η)
      (fun a η _ => hB2.hd' _ hm0 a η) hh0 hγd hC1 hnoise nobs hC2 hΓ hJ (fH := fun e ω => f' (M.ϑ0, e) ω)
      (fun e he ω => hB2.hf _ ⟨M.ϑ0_mem, he⟩ ω) (fun e he ω => hB2.hf' _ ⟨M.ϑ0_mem, he⟩ ω) hηs
  have hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := (ING M.η0 M.η0_mem).2.2.2.1
  refine ⟨hΓn, fun ηs hηs => ?_⟩
  have hinfo : P.InfoUnif ηs := (ING ηs hηs).2.1
  have hinfol : Pl.InfoUnif ηs := hinfo
  have hΓnl : Tendsto (fun n => Pl.Γn n Pl.η0) atTop (𝓝 Γ) := hΓn
  exact ⟨hinfo, hinfol, fun η T hT a => P3Model.studentized_coverage hinfo hΓ hΓn hT a,
    fun η T hT a => P3Model.studentized_coverage hinfol hΓ hΓnl hT a⟩

end P3FoldModelABH

section unknownCov

open MLEJets.Partials19b

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **Main-text `thm:grid`(c), unknown smoothness: standard errors and coverage** in centred coordinates
(`thm:efficiency`(b), last sentence, for the centred model with nuisance of `grid_paper_F_unknown`; norming
`Δ_h(η*)`). Hypotheses: those of `centNuisS_ingredients`. For every true `η`, every estimator `Tₙ ⇒ N(0,Γ⁻¹)` under
`P_{ϑ₀,η}` (as the one-step clause of `grid_paper_F_unknown` delivers) and every coordinate `a`: the conclusions of
`P3Model.studentized_coverage` with the information at `(Tₙ, η*)`. -/
theorem grid_paper_F_unknown_coverage (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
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
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    ∀ η (T : ℕ → P.Ω → P3Vec (p + 2)), TendstoInDistribution T atTop id (fun _ => P.QM η)
        (multivariateGaussian 0 Γ⁻¹) → ∀ a : Fin (p + 2),
      (∀ i j, TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
        (fun n ω => P3norm (P.Δ n) (P.Info n (T n ω) ηs) i j) (Γ i j)) ∧
      0 < Γ⁻¹ a a ∧
      TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop (fun n ω => P3Model.seLoc P ηs a n (T n ω))
        (Real.sqrt (Γ⁻¹ a a)) ∧
      ((∀ n, AEMeasurable (fun ω => P3Model.seLoc P ηs a n (T n ω)) (P.QM η)) →
        TendstoInDistribution (fun n ω => T n ω a / P3Model.seLoc P ηs a n (T n ω)) atTop id
          (fun _ => P.QM η) (gaussianReal 0 1) ∧
        ∀ z : ℝ, Tendsto (fun n => P.QM η {ω | |T n ω a| ≤ z * P3Model.seLoc P ηs a n (T n ω)}) atTop
          (𝓝 (gaussianReal 0 1 (Icc (-z) z)))) := by
  intro D P
  obtain ⟨hΓn, -, hinfo, -⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ A
  exact fun η T hT a => P3Model.studentized_coverage hinfo hΓ hΓn hT a

end unknownCov

/-- **Main-text `thm:grid`, general family, bundled**: `thm_grid_general_bundle_FB` (known `ν`: (a),
minimax, one step, ML fixed / joint; unknown `ν`: (c)(a), (c)(b) with the fallback pilot, global ML transfer; Matérn
known-`ν` ML on any box) together with, known `ν`: REML and profile ML for an unknown mean
(`grid_paper_F_known_ML_REML`), and standard errors from the information at the estimate with nominal coverage
(`grid_paper_F_known_coverage`); unknown `ν`: standard errors and coverage in centred coordinates
(`grid_paper_F_unknown_coverage`), REML on the paper's box at the true nuisance (`grid_paper_globalmle_unknown_box_reml`)
and transferred to every true nuisance (`centNuis_globalmle_transfer_reml`). -/
theorem thm_grid_general_bundle_50c :
    (type_of% @thm_grid_general_bundle_FB) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_ML_REML) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_coverage) ∧
    (type_of% @grid_paper_F_unknown_coverage) ∧
    (type_of% @grid_paper_globalmle_unknown_box_reml) ∧
    (type_of% @centNuis_globalmle_transfer_reml) ∧
    (type_of% @P3Model.studentized_coverage) ∧ (type_of% @P3Model.studentized_coverage_orig) :=
  ⟨thm_grid_general_bundle_FB, @P3FoldModelABH.grid_paper_F_known_ML_REML,
    @P3FoldModelABH.grid_paper_F_known_coverage, @grid_paper_F_unknown_coverage,
    @grid_paper_globalmle_unknown_box_reml, @centNuis_globalmle_transfer_reml, @P3Model.studentized_coverage,
    @P3Model.studentized_coverage_orig⟩

end MLEJets.Bridge
