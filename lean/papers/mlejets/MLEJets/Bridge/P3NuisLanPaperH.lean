import MLEJets.Bridge.P3NuisLanG
import MLEJets.Bridge.P3JointMlePaperH

/-!
# `thm:nuislan` with the paper's assumptions: Assumptions A–B only for `η ∈ H`, (H)(i) on `Θ' × H'`

`supp/part3.tex`, `ass:H`, `thm:nuislan` (known smoothness). The model is `P3FoldModelABH`: Assumptions A–B, the
`C²`-in-`ϑ` clause (`AssBC2H`) on `Θ' × H` only (`ass:H`(ii)), Assumption C at `η₀` (`hC1`, `hC2`), and on
`Θ' × H'` only `ass:H`(i) (`P3AssHi`: `f > 0`, `C²` in `(ϑ,η)`, `‖∂_ηf‖ ≤ C_Nw_{γ'}f`, `‖∂_η∂_af‖ ≤ C_Nw_{γ'}w_af`),
with `H'` open convex, `H ⊆ H'` compact, `Θ'` open convex. `H` need not be convex: the bounds along `[η₀,η] ⊆ H'`
come from `ass:H`(i) (`l2RepN_hN1end_G`), and the model of Assumptions A–B is only read at `η ∈ H`.

* **`P3FoldModelABH.P3_thm_nuislan_paper_H`**: all of `thm:nuislan` (a)–(c) at every `η ∈ H`, for the model read
  through `toAB` (which coincides with `f` on `Θ' × H`; every object of the statement reads it at `η₀` or at the
  given `η ∈ H`). (B2) of Assumption B is used at `(ϑ₀,e)`, `e ∈ H` (part of `ass:H`(ii)), evenness at `(ϑ₀,η₀)`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelABH

/-- **`thm:nuislan` (paper statement, paper's assumptions)**, known smoothness, grid design: for the model with
Assumptions A–B and the `C²`-in-`ϑ` clause on `Θ' × H` only (`P3FoldModelABH`, `AssBC2H`), (B2) at `(ϑ₀,e)` for
`e ∈ H` (`hfH`, `hfH'`; at `η₀`: `hfω`, `hfω'`, `hgω`, `hgω'`), evenness at `(ϑ₀,η₀)`, Assumption C at `η₀` (`hC1`,
`hC2`, `Γ` positive definite), `ass:H`(i) on `Θ' × H'` (`P3AssHi`), the grid design in a bounded `D` with `|D| > 0`,
`|∂D| = 0`, no noise coordinate, norming `Δ_h = diag(J_h(η₀))^{-1/2}`; for every `η ∈ H`:
(a) `Δ_h{J_h(η) - J_h(η₀)}Δ_h → 0` (`J_h(η)` the Whittle information at `(ϑ₀,η)`) and
`Δ_h{I_h(η) - J_h(η₀)}Δ_h → 0` (`I_h(η) = P.Info n 0 η`), and `Γₙ(η) → Γ`;
(b) the LAN expansion at `(ϑ₀,η)` with the same `Γ` and `Z_h(η) ⇒ N(0,Γ)` under `P_{ϑ₀,η}`;
(c) `Z_h(η) - Z_h(η₀) → 0` in `P₀`-probability. -/
theorem P3_thm_nuislan_paper_H (M : P3FoldModelABH q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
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
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    Tendsto (fun n => P3norm (P.Δ n) ((M.toAB.rebase η (show (M.ϑ0, η) ∈ M.toAB.Θ' from M.ϑ0_mem)).Jmat
      ((volume (closure Dd)).toReal / (2 * π) ^ d) n - M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 η - M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => P.Γn n η) atTop (𝓝 Γ) ∧
    (∀ u : P3Vec q, TendstoInMeasure (P.QM η) (fun n ω => P.L n u η ω - P.L n 0 η ω -
      (inner ℝ u (P.Z n η ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => P.Z n η) atTop id (fun _ => P.QM η)
      (ProbabilityTheory.multivariateGaussian 0 Γ) ∧
    TendstoInMeasure (P.QM P.η0) (fun n ω => P.Z n η ω - P.Z n P.η0 ω) atTop 0 := by
  intro M' P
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
  have hfHη : ∀ ω, HasFDerivAt (M'.fθ (M'.ϑ0, η)) (fH η ω) ω := by
    show ∀ ω, HasFDerivAt (M.toAB.fθ (M.ϑ0, η)) (fH η ω) ω
    rw [eH η hη]; exact hfH η hη
  have hfHη' : ∀ ω, ‖fH η ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M'.fθ (M'.ϑ0, η) ω := by
    show ∀ ω, ‖fH η ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.toAB.fθ (M.ϑ0, η) ω
    rw [eH η hη]; exact hfH' η hη
  have hJG := hJ.toG
  have hB' := toAB_assBC2 hB
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := P3FoldModelAB.gridEnvSys_paper (M := M') hd hh0 hγd
    (P3FoldModelAB.withJNorm_Δ hcD hC1) hC1
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hb : P.baseB η := P3FoldModelAB.baseB_paper (M := M') (A.withL2Spec (M'.l2RepN (max M'.CbAB 1)))
    (M'.l2RepN (max M'.CbAB 1)) d hB' hDd hDd0 hgrid' hES (show (M.ϑ0, η) ∈ M.toAB.Θ' from M.ϑ0_mem) hAω
    hfHη hfHη'
  exact ⟨P3FoldModelAB.tendsto_nuis_Jmat_G hJG hη _ (fun n a => M'.Δ_pos n a) hES,
    P3FoldModelAB.P3_thm_nuislan_paper_ABG M.toAB hq hN A hB' hd hDm hDd hDd0 hDf hgrid hAω hfω0 hfω0' hfe0 hde0
      hgω0 hgω0' hh0 hγd hC1 hnoise nobs hC2 hΓ hJG hη hb⟩

end P3FoldModelABH

end MLEJets.Bridge
