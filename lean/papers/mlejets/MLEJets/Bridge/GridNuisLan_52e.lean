import MLEJets.Bridge.P3GridLam
import MLEJets.Bridge.IdentifyLikThm

/-!
# Part 3 on grids: local asymptotic normality at every nuisance value `η ∈ H`

`supp/part3.tex`, `thm:nuislan`(a) ("Assumption C at `η₀` ... then holds at every `η ∈ H`, with the same norming and
`Γ`"), in the form needed for `thm:semipar`(a): the Gaussian experiment of the grid data (`covData.toExper`, norming
`Δ_h(η₀)`) is locally asymptotically normal at `(ϑ₀,η)` for every `η ∈ H`.

* `lanAt_of_cov_52e`: `LANAt X η` for the Gaussian experiment of covariance data from (H1)–(H3) and `‖D'ₙₐ‖ → 0`
  for the `η`-whitened perturbations (the LAN half of `lamMinimaxAt_of_cov`).
* `P3FoldModelAB.grid_nuisCondEigen_52e`: the eigenvalue/trace conditions `NuisCondEigen` at every `η ∈ H` for the
  grid model (the intermediate step of `grid_lamMinimax_nuis`, exposed).
* **`P3FoldModelAB.grid_lan_nuis_52e`**, **`P3FoldModelABH.grid_lan_nuis_H_52e`**: `LANAt` and `LamMinimaxAt` at
  every `η ∈ H`, and `Γₙ(η) → Γ`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats
open scoped Matrix.Norms.L2Operator ENNReal
open GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section Cov

variable {m : ℕ → ℕ} {N : Type*} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- **LAN at `(ϑ₀,η)`** for the Gaussian experiment of `C`, from (H1)–(H3) and `‖D'ₙₐ‖ → 0` for the `η`-whitened
perturbations (`partA` for `whitenedAt X C η`, transported back). -/
theorem lanAt_of_cov_52e (hX : IsCovExper X C) {η : N}
    (hlan : LANCond (fun n u => C.Ew n η u) (fun n a => C.Dw n η a))
    (hlind : ∀ a, Tendsto (fun n => ‖C.Dw n η a‖) atTop (𝓝 0)) : LANAt X η := by
  obtain ⟨hL, -, -⟩ := (hX.isGaussianExper_whitenedAt η).partA hlan.h1 hlan.h2 hlan.h3 hlind
  exact (lanAt_experMap_iff { X with η₀ := η } (fun n => C.gEquivAt n η) η).1 ((lanAt_rebase_iff _ η).1 hL)

end Cov

namespace P3FoldModelAB

variable {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`NuisCondEigen` at every `η ∈ H` for the folded grid model** (hypotheses of `grid_lamMinimax_nuis`), and
`Γₙ(η) → Γ`. -/
theorem grid_nuisCondEigen_52e (M : P3FoldModelAB q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q r M.N) (hB : M.AssBC2) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    {η : P3Vec r} (hη : η ∈ H) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    NuisCondEigen M'.toFoldCov.toCovData.covData η := by
  intro M'
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d with hcDdef
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  set A' := (A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU with hA'
  have hcm := M'.toFoldCov.toCovData.isCovModel_toModel A'
  have hc := hcm.toP3IsCovAt
  have hJ' : P3AssNJHg M' U H H' γ' CN g gd dηfJ dηdJ := P3AssNJHg.withJNorm hJ _
  have h0 := p3PaperHyp0L2_paperG (M := M') A' hB hDd hDd0 hgrid' hAω hfω hfω' hES hJ'
  have hb : ∀ e ∈ H, (M'.toFoldCov.toCovData.toModel A').baseB e := fun e he =>
    baseB_paper (M := M') (A.withL2Spec (M'.l2RepN (max M'.CbAB 1)))
    (M'.l2RepN (max M'.CbAB 1)) d hB hDd hDd0 hgrid' hES (hJ'.AB _ hJ'.ϑ0_mem e he) hAω (hfH e he) (hfH' e he)
  have hnu := fun e (he : e ∈ H) => p3PaperHypNuisL2_paper (M := M') (A.withL2Spec (M'.l2RepN (max M'.CbAB 1))) hB
    (fun e he => hJ'.AB _ hJ'.ϑ0_mem e he) he (hb e he)
  have hD := P3CovData.p3CovD_eq_Dw_toModel M'.toFoldCov.toCovData A'
  exact nuisCondEigen_of_repMat hcm h0 hD (hnu η hη)

/-- **LAN and the minimax bound at every `η ∈ H` on the folded grid model** (hypotheses of
`grid_lamMinimax_nuis`): the Gaussian experiment of the grid data (norming `Δ_h(η₀)`) is LAN at `(ϑ₀,η)`, satisfies
`LamMinimaxAt` at `η`, and `Γₙ(η) → Γ`. -/
theorem grid_lan_nuis_52e (M : P3FoldModelAB q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q r M.N) (hB : M.AssBC2) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    {η : P3Vec r} (hη : η ∈ H) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    LANAt M'.toFoldCov.toCovData.covData.toExper η ∧ LamMinimaxAt M'.toFoldCov.toCovData.covData.toExper η ∧
      Tendsto (fun n => M'.toFoldCov.toCovData.covData.toExper.Γ n η) atTop (𝓝 Γ) := by
  intro M'
  have hE := grid_nuisCondEigen_52e M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd
    hC1 hnoise nobs hC2 hΓ hJ hfH hfH' hη
  have hL := grid_lamMinimax_nuis M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd
    hC1 hnoise nobs hC2 hΓ hJ hfH hfH' hη
  exact ⟨lanAt_of_cov_52e M'.toFoldCov.toCovData.covData.isCovExper_toExper hE.lan hE.hlind, hL⟩

end P3FoldModelAB

namespace P3FoldModelABH

/-- **LAN and the minimax bound at every `η ∈ H`, the paper's grid model** (A–B on `U × H` only; hypotheses of
`grid_lamMinimax_nuis_H`): `LANAt` and `LamMinimaxAt` at `η` for the Gaussian experiment of the grid data (norming
`Δ_h(η₀)`), and `Γₙ(η) → Γ`. -/
theorem grid_lan_nuis_H_52e (M : P3FoldModelABH q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q r M.N) (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    {η : P3Vec r} (hη : η ∈ M.H) :
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    LANAt M'.toFoldCov.toCovData.covData.toExper η ∧ LamMinimaxAt M'.toFoldCov.toCovData.covData.toExper η ∧
      Tendsto (fun n => M'.toFoldCov.toCovData.covData.toExper.Γ n η) atTop (𝓝 Γ) := by
  have e0 : M.toAB.fθ (M.ϑ0, M.η0) = M.fθ (M.ϑ0, M.η0) := M.toAB_fθ (p := (M.ϑ0, M.η0)) M.η0_mem
  have d0 : M.toAB.dθ (M.ϑ0, M.η0) = M.dθ (M.ϑ0, M.η0) := M.toAB_dθ (p := (M.ϑ0, M.η0)) M.η0_mem
  have eH : ∀ e ∈ M.H, M.toAB.fθ (M.ϑ0, e) = M.fθ (M.ϑ0, e) := fun e he => M.toAB_fθ (p := (M.ϑ0, e)) he
  have hfω0 : ∀ η, HasFDerivAt (M.toAB.fθ (M.ϑ0, M.η0)) (f' η) η := by rw [e0]; exact hfω
  have hfω0' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.toAB.fθ (M.ϑ0, M.η0) η := by
    rw [e0]; exact hfω'
  have hfe0 : ∀ η, M.toAB.fθ (M.ϑ0, M.η0) (-η) = M.toAB.fθ (M.ϑ0, M.η0) η := by rw [e0]; exact hfe
  have hde0 : ∀ a η, M.toAB.dθ (M.ϑ0, M.η0) a (-η) = M.toAB.dθ (M.ϑ0, M.η0) a η := by rw [d0]; exact hde
  have hgω0 : ∀ a η, η ≠ 0 → HasFDerivAt (M.toAB.dθ (M.ϑ0, M.η0) a) (g' a η) η := by rw [d0]; exact hgω
  have hgω0' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.toAB.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.toAB.fθ (M.ϑ0, M.η0) η := by rw [e0]; exact hgω'
  have hfH0 : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.toAB.fθ (M.toAB.ϑ0, e)) (fH e ω) ω := fun e he => by
    show ∀ ω, HasFDerivAt (M.toAB.fθ (M.ϑ0, e)) (fH e ω) ω
    rw [eH e he]; exact hfH e he
  have hfH0' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.toAB.fθ (M.toAB.ϑ0, e) ω :=
    fun e he => by
      show ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.toAB.fθ (M.ϑ0, e) ω
      rw [eH e he]; exact hfH' e he
  exact P3FoldModelAB.grid_lan_nuis_52e M.toAB hq hN A (toAB_assBC2 hB) hd hDm hDd hDd0 hDf hgrid hAω hfω0
    hfω0' hfe0 hde0 hgω0 hgω0' hh0 hγd hC1 hnoise nobs hC2 hΓ hJ.toG hfH0 hfH0' hη

end P3FoldModelABH

end MLEJets.Bridge
