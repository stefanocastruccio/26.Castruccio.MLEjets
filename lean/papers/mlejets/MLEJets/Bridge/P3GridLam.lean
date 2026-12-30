import MLEJets.Bridge.P3OneStepNuisPaperH
import MLEJets.Bridge.LamMinimax

/-!
# Part 3 on grids: the local asymptotic minimax bound for **every** estimator, at every `η ∈ H`

`thm:grid` / `cor:matern` (`paper/sections/part1.tex`) and `supp/part3.tex` (`thm:nuislan`, efficiency remark):
"the bound … is attained", "no estimator does better". This file gives the Part 3 grid models the minimax half of
that statement (`LamMinimaxAt`, `MLEJets.Bridge.LamMinimax`), at the true nuisance and at every nuisance value of the
compact set `H`, on the `L²` route (no `FinRep`).

* `P3CovData.covData`: **the bridge** from Part 3 covariance data to the generic `CovData` (and so to the Gaussian
  experiment `CovData.toExper`: the laws `N(0, Σₙ(ϑ₀+Δₙu, η))` of the grid data vector at stage `n`); it is the
  covariance data of the skeleton model for every choice of atoms (`covData_eq_cov`, `rfl`), and its information is
  the model's `Γₙ(η)` (`covData_info_eq_Γn`). The analogue of `P2CovData.covData`.
* `P3FoldModelAB.grid_lamMinimax_nuis`: from the hypotheses of `onestep_ingredients_nuis` (Assumptions A–C at `η₀`,
  (H)(i) on `H'`, (B2) on `H`), for every `η ∈ H`: `LamMinimaxAt` at `η` (`NuisCondEigen` at `η` from the `L²`
  matrix conclusions, `nuisCondEigen_of_repMat`, then `lamMinimaxAt_of_nuisCondEigen`) and `Γₙ(η) → Γ`.
* `P3FoldModelABH.grid_lamMinimax_nuis_H`: the same for the paper's model with A–B on `U × H` only.
* `P3FoldModelABH.grid_minimax_bound_H`: the bound along the whole sequence: for every estimator sequence of the
  local parameter (a.e. measurable function of the grid data) and every bowl-shaped l.s.c. loss,
  `∫ℓ dN(0,Γ⁻¹) ≤ sup_{I finite} liminf_n max_{h∈I} E_{ϑ₀+Δₙh, η} ℓ(Tₙ - h)`, and the MSE form
  `aᵀΓ⁻¹a ≤ sup_I liminf_n max_{h∈I} E (aᵀ(Tₙ-h))²`, under every `η ∈ H`.

All class 1 (no `sorry`, no `axiom`).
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

/-! ### The bridge -/

namespace P3CovData

variable (D : P3CovData q r)

/-- **The generic covariance data of Part 3 covariance data**: `Σₙ(u,η) = D.Sig n u η` (coordinates `u.ofLp`),
`Σ'ₐ(η) = Δₙₐ D.dSig n η a`, `η₀ = D.η0`. -/
noncomputable def covData : CovData D.N q (P3Vec r) where
  Sig n u η := D.Sig n (WithLp.toLp 2 u) η
  dSig n η a := D.Δ n a • D.dSig n η a
  η₀ := D.η0
  Sig_pd n _ η := D.Sig_pd n _ η
  dSig_symm n η a := by rw [transpose_smul, D.dSig_symm]

/-- It is the covariance data `P3IsCovModel.cov` of the skeleton model, whatever the atoms. -/
lemma covData_eq_cov (A : P3Atoms q r D.N) : (D.isCovModel_toModel A).cov = D.covData := rfl

/-- Its information is the model's `Γₙ(η)`. -/
lemma covData_info_eq_Γn (A : P3Atoms q r D.N) (n : ℕ) (η : P3Vec r) :
    D.covData.info n η = (D.toModel A).Γn n η :=
  ((D.isCovModel_toModel A).Γn_eq_info n η).symm

end P3CovData

/-! ### The minimax bound on the folded grid model -/

namespace P3FoldModelAB

variable {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **The local asymptotic minimax bound at every `η ∈ H` on the folded grid model** (hypotheses of
`onestep_ingredients_nuis`): the Gaussian experiment of the grid data (`covData.toExper`, norming
`Δ_h = diag(J_h(η₀))^{-1/2}`) satisfies `LamMinimaxAt` at `η`, and `Γₙ(η) → Γ`. -/
theorem grid_lamMinimax_nuis (M : P3FoldModelAB q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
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
    LamMinimaxAt M'.toFoldCov.toCovData.covData.toExper η ∧
      Tendsto (fun n => M'.toFoldCov.toCovData.covData.toExper.Γ n η) atTop (𝓝 Γ) := by
  intro M'
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d with hcDdef
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  set A' := (A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU with hA'
  have hΓn := (P3_thm_lan_paper_AB M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde
    hgω hgω' hh0 hγd hC1 hnoise nobs hC2 hΓ).1
  have hcm := M'.toFoldCov.toCovData.isCovModel_toModel A'
  have hc := hcm.toP3IsCovAt
  have hG := hc.isGaussian.toModel
  have hJ' : P3AssNJHg M' U H H' γ' CN g gd dηfJ dηdJ := P3AssNJHg.withJNorm hJ _
  have h0 := p3PaperHyp0L2_paperG (M := M') A' hB hDd hDd0 hgrid' hAω hfω hfω' hES hJ'
  have hb : ∀ e ∈ H, (M'.toFoldCov.toCovData.toModel A').baseB e := fun e he =>
    baseB_paper (M := M') (A.withL2Spec (M'.l2RepN (max M'.CbAB 1)))
    (M'.l2RepN (max M'.CbAB 1)) d hB hDd hDd0 hgrid' hES (hJ'.AB _ hJ'.ϑ0_mem e he) hAω (hfH e he) (hfH' e he)
  have hnu := fun e (he : e ∈ H) => p3PaperHypNuisL2_paper (M := M') (A.withL2Spec (M'.l2RepN (max M'.CbAB 1))) hB
    (fun e he => hJ'.AB _ hJ'.ϑ0_mem e he) he (hb e he)
  have hD := P3CovData.p3CovD_eq_Dw_toModel M'.toFoldCov.toCovData A'
  have hC := (p3GaussCond0_of_repMat hc h0).lan.h3
  have hηE : NuisCondEigen hcm.cov η := nuisCondEigen_of_repMat hcm h0 hD (hnu η hη)
  refine ⟨lamMinimaxAt_of_nuisCondEigen hcm.cov.isCovExper_toExper hηE, ?_⟩
  -- `Γₙ(η) - Γₙ(η₀) → 0` and `Γₙ(η₀) → Γ`
  have hc1m : Tendsto (fun n => (M'.toFoldCov.toCovData.toModel A').Γn n η -
      (M'.toFoldCov.toCovData.toModel A').Γn n (M'.toFoldCov.toCovData.toModel A').η0) atTop (𝓝 0) := by
    obtain ⟨gg, W, E', D', hcc⟩ := p3GaussianNearEigen_of_repMat hc h0 (hnu η hη) (hcm.identAt η)
    obtain ⟨S, Bm, hS, hBm, hΔ⟩ := hcc.hΔinv
    exact hcc.toIsGaussianAt.info_sub_tendsto_inv hG S Bm hS hBm hΔ hC
  have h := hc1m.add hΓn
  rw [zero_add] at h
  refine h.congr fun n => ?_
  rw [sub_add_cancel]
  exact (M'.toFoldCov.toCovData.covData_info_eq_Γn A' n η).symm

end P3FoldModelAB

namespace P3FoldModelABH

/-- **The local asymptotic minimax bound at every `η ∈ H`, the paper's grid model** (A–B on `U × H` only;
hypotheses of `P3_thm_onestep_nuis_paper` / `onestep_ingredients_nuis_H`): `LamMinimaxAt` at `η` for the Gaussian
experiment of the grid data, and `Γₙ(η) → Γ`. -/
theorem grid_lamMinimax_nuis_H (M : P3FoldModelABH q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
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
    LamMinimaxAt M'.toFoldCov.toCovData.covData.toExper η ∧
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
  exact P3FoldModelAB.grid_lamMinimax_nuis M.toAB hq hN A (toAB_assBC2 hB) hd hDm hDd hDd0 hDf hgrid hAω hfω0
    hfω0' hfe0 hde0 hgω0 hgω0' hh0 hγd hC1 hnoise nobs hC2 hΓ hJ.toG hfH0 hfH0' hη

end P3FoldModelABH

/-! ### Along the whole sequence -/

section Whole

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {N : Type*}

/-- **The minimax bound along the whole sequence** when `Γₙ(η) → Γ ≻ 0`: `LamMinimaxAt` with `φ = id`, for every
a.e.-measurable estimator sequence and every bowl-shaped l.s.c. loss; and the squared-error form for every `a`. -/
theorem LamMinimaxAt.whole {X : Exper Ω q N} {η : N} (hL : LamMinimaxAt X η)
    (hP : ∀ n u, IsProbabilityMeasure (X.P n u η)) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓ : Tendsto (fun n => X.Γ n η) atTop (𝓝 Γ)) (hpd : Γ.PosDef)
    (T : ∀ n, Ω n → Fin q → ℝ) (hT : ∀ n, AEMeasurable (T n) (X.P n 0 η)) :
    (∀ ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞, IsBowlShaped ℓ → LowerSemicontinuous ℓ →
      ∫⁻ x, ℓ x ∂(ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) ≤
        ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
          liminf (fun n => I.sup fun h => ∫⁻ ω, ℓ (WithLp.toLp 2 (T n ω) - h) ∂(X.P n h.ofLp η)) atTop) ∧
    ∀ a : Fin q → ℝ, ENNReal.ofReal (a ⬝ᵥ Γ⁻¹ *ᵥ a) ≤
      ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
        liminf (fun n => I.sup fun h => ∫⁻ ω, ENNReal.ofReal ((a ⬝ᵥ (T n ω - h.ofLp)) ^ 2) ∂(X.P n h.ofLp η))
          atTop :=
  ⟨fun ℓ hℓ hlsc => hL hP id Γ strictMono_id hΓ hpd T hT ℓ hℓ hlsc,
    fun a => hL.mse hP strictMono_id hΓ hpd T hT a⟩

end Whole

end MLEJets.Bridge
