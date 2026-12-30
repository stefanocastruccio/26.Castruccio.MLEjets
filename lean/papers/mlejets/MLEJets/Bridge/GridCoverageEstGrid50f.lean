import MLEJets.Bridge.GridCoverageEst50f
import MLEJets.Bridge.GridProjEtaReml50f
import MLEJets.Bridge.GridThmGridRemlCov50c

/-!
# `thm:grid`, known smoothness: coverage with the information at the joint ML estimate `(ϑ̂ₙ, η̂ₙ)`

**`P3FoldModelABH.grid_paper_F_known_ML_coverage_est`**: hypotheses of `grid_paper_F_known_ML_conv` (any compact
convex `H`), plus equicontinuity in `η ∈ H` of the normalised information of the ML model (`InfoEquicontOn`,
uniformly in `n` large and `‖u‖ ≤ T`). **This equicontinuity is an analytic input not stated in the paper**; it is the
only hypothesis beyond the paper's assumptions. For every joint maximiser `(ûₙ, η̂ₙ)` of the likelihood over `Uₙ × H`
(measurable `ûₙ`) and every coordinate `a`, under `P₀` (and, when `ûₙ` is computed from the grid data, under every
`P_{ϑ₀,η}`, `η ∈ H`): the normalised information at `(ûₙ, η̂ₙ)` is consistent, the standard error
`((ΔₙIₙ(ûₙ,η̂ₙ)Δₙ)⁻¹)_{aa}^{1/2}` is asymptotically correct, and the intervals have the nominal coverage
(`P3Model.studentized_coverage_est` with `infoUnifOn_of_equicont` and the pointwise `InfoUnif η*` of
`grid_paper_F_known_coverage`).

**`P3FoldModelABH.grid_paper_F_known_REML_prof_coverage_est`**: the same for the joint REML and profile-ML maximisers
(hypotheses of `P3_thm_grid_reml_paper_H_conv` plus the same equicontinuity input).

No `sorry`, no `axiom`.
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

/-- **`thm:grid`, known smoothness: coverage from the information at the joint ML estimate `(ϑ̂ₙ, η̂ₙ)`** (see the
module docstring; `hIeq` is an analytic input not in the paper). -/
theorem grid_paper_F_known_ML_coverage_est (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N)
    (hB : M.AssBC2H) (hd : 1 ≤ d)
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
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H)
    (hIeq : ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).toFoldCov.toCovData.toModel
      ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).l2AtomsH
        (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Uθ M.H
        (max (max (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).CbAB 1)
          ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).KN CN)) A)).InfoEquicontOn M.H) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.toAB.withJNorm cD
    let Pl := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A)
    Pl.InfoUnifOn M.H ∧
    ∀ (uh : ℕ → Pl.Ω → P3Vec q) (eh : ℕ → Pl.Ω → P3Vec r), Pl.IsMax Pl.L (M'.boxU lo hi) M.H uh eh →
      ∀ a : Fin q,
      ((∀ n, AEMeasurable (uh n) (Pl.QM Pl.η0)) →
        (∀ i j, TendstoInProb (Ω := fun _ => Pl.Ω) (fun _ => Pl.QM Pl.η0) atTop
          (fun n ω => P3norm (Pl.Δ n) (Pl.Info n (uh n ω) (eh n ω)) i j) (Γ i j)) ∧
        0 < Γ⁻¹ a a ∧
        TendstoInProb (Ω := fun _ => Pl.Ω) (fun _ => Pl.QM Pl.η0) atTop
          (fun n ω => P3Model.seLoc Pl (eh n ω) a n (uh n ω)) (Real.sqrt (Γ⁻¹ a a)) ∧
        ((∀ n, AEMeasurable (fun ω => P3Model.seLoc Pl (eh n ω) a n (uh n ω)) (Pl.QM Pl.η0)) →
          TendstoInDistribution (fun n ω => uh n ω a / P3Model.seLoc Pl (eh n ω) a n (uh n ω)) atTop id
            (fun _ => Pl.QM Pl.η0) (gaussianReal 0 1) ∧
          ∀ z : ℝ, Tendsto (fun n => Pl.QM Pl.η0 {ω | |uh n ω a| ≤ z * P3Model.seLoc Pl (eh n ω) a n (uh n ω)})
            atTop (𝓝 (gaussianReal 0 1 (Icc (-z) z))))) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh → ∀ η ∈ M.H, (∀ n, AEMeasurable (uh n) (Pl.QM η)) →
        (∀ i j, TendstoInProb (Ω := fun _ => Pl.Ω) (fun _ => Pl.QM η) atTop
          (fun n ω => P3norm (Pl.Δ n) (Pl.Info n (uh n ω) (eh n ω)) i j) (Γ i j)) ∧
        0 < Γ⁻¹ a a ∧
        TendstoInProb (Ω := fun _ => Pl.Ω) (fun _ => Pl.QM η) atTop
          (fun n ω => P3Model.seLoc Pl (eh n ω) a n (uh n ω)) (Real.sqrt (Γ⁻¹ a a)) ∧
        ((∀ n, AEMeasurable (fun ω => P3Model.seLoc Pl (eh n ω) a n (uh n ω)) (Pl.QM η)) →
          TendstoInDistribution (fun n ω => uh n ω a / P3Model.seLoc Pl (eh n ω) a n (uh n ω)) atTop id
            (fun _ => Pl.QM η) (gaussianReal 0 1) ∧
          ∀ z : ℝ, Tendsto (fun n => Pl.QM η {ω | |uh n ω a| ≤ z * P3Model.seLoc Pl (eh n ω) a n (uh n ω)})
            atTop (𝓝 (gaussianReal 0 1 (Icc (-z) z))))) := by
  intro cD M' Pl
  have C := grid_paper_F_known_coverage hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hh0 hγd hC1 hnoise nobs
    hC2 hΓ hJ
  have G := grid_paper_F_known_ML_conv hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1
    hnoise nobs hC2 hΓ hAssD hJ hHv
  have hΓnl : Tendsto (fun n => Pl.Γn n Pl.η0) atTop (𝓝 Γ) := C.1
  have hU : Pl.InfoUnifOn M.H :=
    P3Model.infoUnifOn_of_equicont hJ.H_compact (fun η hη => (C.2 η hη).2.1) hIeq
  refine ⟨hU, fun uh eh hmax a => ⟨fun hm => ?_, fun hs η hη hm => ?_⟩⟩
  · exact P3Model.studentized_coverage_est hU hΓ hΓnl ((G.2.2.2.2 uh eh hmax).1.2 hm)
      (fun n ω => (hmax n ω).2.1) a
  · exact P3Model.studentized_coverage_est hU hΓ hΓnl (((G.2.2.2.2 uh eh hmax).2 hs η hη).2 hm)
      (fun n ω => (hmax n ω).2.1) a


/-- **`thm:grid`, known smoothness: coverage from the information at the joint REML / profile-ML estimate
`(ϑ̂ₙ, η̂ₙ)`** (hypotheses of `P3_thm_grid_reml_paper_H_conv`, any compact convex `H`, plus the equicontinuity input
`hIeq`, which is **not in the paper**): for every joint maximiser `(ûₙ, η̂ₙ)` over `Uₙ × H` of the REML criterion, or
of the profile likelihood, and every coordinate `a`, `CoverageAt` under `P₀` (measurable `ûₙ`) and, for statistics of
the grid data, under every `P_{ϑ₀,η}`, `η ∈ H`. -/
theorem grid_paper_F_known_REML_prof_coverage_est (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N)
    (hB : M.AssBC2H) (hd : 1 ≤ d)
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
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H)
    (hIeq : ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).toFoldCov.toCovData.toModel
      ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).l2AtomsH
        (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Uθ M.H
        (max (max (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).CbAB 1)
          ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).KN CN)) A)).InfoEquicontOn M.H)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.toAB.withJNorm cD
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let Pg := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A')
    let Dm := meanDataOfSpan M'.toFoldCov.toCovData.toCovData X hX Ac hspan hk
    Pg.InfoUnifOn M.H ∧
    (∀ (uh : ℕ → Pg.Ω → P3Vec q) (eh : ℕ → Pg.Ω → P3Vec r), Pg.IsMax Pg.Lreml (M'.boxU lo hi) M.H uh eh →
      ∀ a : Fin q,
      ((∀ n, AEMeasurable (uh n) (Pg.QM Pg.η0)) → Pg.CoverageAt Γ Pg.η0 uh eh a) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh → ∀ η ∈ M.H, (∀ n, AEMeasurable (uh n) (Pg.QM η)) →
        Pg.CoverageAt Γ η uh eh a)) ∧
    (∀ (uh : ℕ → Pg.Ω → P3Vec q) (eh : ℕ → Pg.Ω → P3Vec r),
      Pg.IsMax (p3Lpr (M := Pg) Dm) (M'.boxU lo hi) M.H uh eh →
      ∀ a : Fin q,
      ((∀ n, AEMeasurable (uh n) (Pg.QM Pg.η0)) → Pg.CoverageAt Γ Pg.η0 uh eh a) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh → ∀ η ∈ M.H, (∀ n, AEMeasurable (uh n) (Pg.QM η)) →
        Pg.CoverageAt Γ η uh eh a)) := by
  intro cD M' A' Pg Dm
  have C := grid_paper_F_known_coverage hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hh0 hγd hC1 hnoise nobs
    hC2 hΓ hJ
  have R := P3_thm_grid_reml_paper_H_conv hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1
    hnoise nobs hC2 hΓ hAssD hJ hHv X hX Ac hspan hk
  have Pr := P3_thm_grid_prof_paper_H_conv hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1
    hnoise nobs hC2 hΓ hAssD hJ hHv X hX Ac hspan hk
  have hΓn : Tendsto (fun n => Pg.Γn n Pg.η0) atTop (𝓝 Γ) := C.1
  have hU : Pg.InfoUnifOn M.H :=
    P3Model.infoUnifOn_of_equicont hJ.H_compact (fun η hη => (C.2 η hη).2.1) hIeq
  refine ⟨hU, fun uh eh hmax a => ⟨fun hm => ?_, fun hs η hη hm => ?_⟩,
    fun uh eh hmax a => ⟨fun hm => ?_, fun hs η hη hm => ?_⟩⟩
  · exact P3Model.coverageAt_of_est hU hΓ hΓn ((R.2.2 uh eh hmax).1.2 hm) (fun n ω => (hmax n ω).2.1) a
  · exact P3Model.coverageAt_of_est hU hΓ hΓn (((R.2.2 uh eh hmax).2 hs η hη).2 hm) (fun n ω => (hmax n ω).2.1) a
  · exact P3Model.coverageAt_of_est hU hΓ hΓn ((Pr.2.2 uh eh hmax).1.2 hm) (fun n ω => (hmax n ω).2.1) a
  · exact P3Model.coverageAt_of_est hU hΓ hΓn (((Pr.2.2 uh eh hmax).2 hs η hη).2 hm) (fun n ω => (hmax n ω).2.1) a

end P3FoldModelABH

end MLEJets.Bridge
