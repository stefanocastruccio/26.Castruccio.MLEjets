import MLEJets.Bridge.P3L2LocalAtoms
import MLEJets.Bridge.P3L2RepNuis
import MLEJets.Bridge.P3CovFolded
/-!
# Part 3: `lem:pc-local` from the paper's assumptions, `L²` route (no `FinRep`, no `P3FoldSample`)

For a folded model `M : P3FoldModelAB` (Assumptions A–B) with covariance data `M.toFoldCov.toCovData`
(`Σₙ = Σ[F1_{C_h}]`) and local atoms read on the concrete `L²(C_h)` representation `M.l2RepN C_s`
(`P3Atoms.withL2Local`, whitening `W = sqrtW`):

* `P3FoldModelAB.pcLocal_paper`: `Local ∧ HypF5 ∧ baseB η₀` from Ass. A–B + `AssBC2`, the grid design (`hgrid`,
  `hDd0`), (A3') (`hfω`, `hfω'`), the envelope system `GridEnvSys` (`hES`), no noise coordinate and `Γₙ → Γ ≻ 0`;
* `P3FoldModelAB.hypPcLocal_paper`: the skeleton's `HypPcLocal` for every grid structure.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- The concrete representation whitens the concrete covariance data. -/
lemma l2RepN_whitens (Cs : ℝ) :
    (M.l2RepN Cs).WhitensCov M.toFoldCov.toCovData.SigU M.sqrtW :=
  P3FoldCov.l2Rep_whitens (hpos := M.F_zero_pos) (hmeas := M.F_zero_meas) (hW := M.sqrtW_unit)
    (hWW := M.sqrtW_mul)

/-- **`lem:pc-local` (known smoothness), `L²` route**: from Assumptions A–B with `AssBC2`, the grid design, (A3')
and the envelope system `GridEnvSys`, with no noise coordinate and `Γₙ → Γ ≻ 0`, the concrete model with local
atoms read on `M.l2RepN C_s` (`C_s = max(C_b,1)`) has the local hypotheses, (F5) and (B) at `η₀`. -/
theorem pcLocal_paper (A : P3Atoms q r M.toFoldCov.toCovData.N) (hB : M.AssBC2) {Dd : Set E}
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => M.Δ n a) Aex)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hΓn : Tendsto (fun n => (M.toFoldCov.toCovData.toModel
      (A.withL2Local (M.l2RepN (max M.CbAB 1)) d M.toFoldCov.toCovData.SigU)).Γn n M.η0) atTop (𝓝 Γ)) :
    (M.toFoldCov.toCovData.toModel
      (A.withL2Local (M.l2RepN (max M.CbAB 1)) d M.toFoldCov.toCovData.SigU)).Local nobs ∧
    (M.toFoldCov.toCovData.toModel
      (A.withL2Local (M.l2RepN (max M.CbAB 1)) d M.toFoldCov.toCovData.SigU)).HypF5 ∧
    (M.toFoldCov.toCovData.toModel
      (A.withL2Local (M.l2RepN (max M.CbAB 1)) d M.toFoldCov.toCovData.SigU)).baseB M.η0 := by
  have hL : (M.l2RepN (max M.CbAB 1)).LocalM :=
    l2RepN_localM (M.l2RepEnvC_localM hB hDd hDd0 hgrid hAω hfω hfω' le_rfl hES) (Δ_small hES)
  obtain ⟨C₀, h5⟩ := l2RepN_hF5 hDd hDd0 hgrid hAω hfω hfω' (max M.CbAB 1)
  exact P3CovData.l2Local_of_localM A rfl hnoise (l2RepN_whitens _) hL (l2RepN_reg _)
    (fun n a => (measurable_const.mul (measurable_const.mul (M.measurable_l2Env M.γ n a))).aestronglyMeasurable)
    h5 nobs hΓ hΓn

/-- **`HypPcLocal`** on the concrete model, for every grid structure, from the paper's assumptions and
`GridEnvSys`. -/
theorem hypPcLocal_paper (A : P3Atoms q r M.toFoldCov.toCovData.N) (hB : M.AssBC2) {Dd : Set E}
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => M.Δ n a) Aex)
    (hnoise : M.noise = none)
    (G : P3Grid (M.toFoldCov.toCovData.toModel
      (A.withL2Local (M.l2RepN (max M.CbAB 1)) d M.toFoldCov.toCovData.SigU)))
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) : G.HypPcLocal nobs Γ := fun _ _ hC2 hΓn =>
  pcLocal_paper A hB hDd hDd0 hgrid hAω hfω hfω' hES hnoise nobs hC2.2 hΓn

end P3FoldModelAB

end MLEJets.Bridge
