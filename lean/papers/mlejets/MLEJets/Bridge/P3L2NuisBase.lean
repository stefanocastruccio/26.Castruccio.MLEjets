import MLEJets.Bridge.P3L2NuisLink
/-!
# Part 3: (B) at every nuisance value `η ∈ H'` on the folded model (known smoothness, `L²` route)

* `P3FoldModelAB.rebase`: the same density family `f_{ϑ,η}` on the same `Θ'`, with base point `(ϑ₀,η)` for
  `(ϑ₀,η) ∈ Θ'` (Assumptions A–B, `AssBC2` are stated on all of `Θ'`, so they carry over unchanged).
* `P3FoldModelAB.rebase_SigU`: the covariance of the rebased model at `η` is that of the original model at `η`.
* `P3FoldModelAB.baseB_paper`: (B) at `η`, from `pcLocal_paper`'s ingredients for the rebased model: (B2) at
  `(ϑ₀,η)` (part of Assumption (H)(ii): Assumption B for `ϑ ↦ f_{ϑ,η}`), the grid design and `GridEnvSys`.
* `P3FoldModelAB.P3_thm_nuislan_paper_ABH`: `thm:nuislan` (a) second display, (b), (c) at every `η ∈ H'` with no
  named input: (B) at `η` discharged by `baseB_paper` from (H)(ii).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable (M : P3FoldModelAB q r d)

/-- **The model rebased at `(ϑ₀,η)`**: the same density family on the same `Θ'`, with nuisance base point `η`. -/
def rebase (η : P3Vec r) (hη : (M.ϑ0, η) ∈ M.Θ') : P3FoldModelAB q r d :=
  { M with η0 := η, mem0 := hη }

variable {M}

lemma rebase_F {η : P3Vec r} (hη : (M.ϑ0, η) ∈ M.Θ') (n : ℕ) (u : P3Vec q) :
    (M.rebase η hη).F n u η = M.F n u η := by
  have h1 : (M.rebase η hη).ηs η = η := by
    unfold P3FoldModelAB.ηs; exact ite_eq_left hη
  have h2 : M.ηs η = η := by unfold P3FoldModelAB.ηs; rw [ite_eq_left hη]
  unfold P3FoldModelAB.F P3FoldModelAB.ptS
  rw [h1, h2]; rfl

lemma rebase_SigU {η : P3Vec r} (hη : (M.ϑ0, η) ∈ M.Θ') (n : ℕ) (u : Fin q → ℝ) :
    (M.rebase η hη).toFoldCov.toCovData.SigU n u η = M.toFoldCov.toCovData.SigU n u η := by
  show specCov volume _ ((Ch (M.h n) : Set E).indicator ((M.rebase η hη).F n _ η)) =
    specCov volume _ ((Ch (M.h n) : Set E).indicator (M.F n _ η))
  rw [rebase_F]; rfl

/-- **(B) at `η`** for the concrete model (local atoms read on any `R`): from Ass. A–B with `AssBC2` (on all of
`Θ'`), (B2) at `(ϑ₀,η)` (`hfη`, `hfη'`: Assumption B for `ϑ ↦ f_{ϑ,η}`, part of (H)(ii)), the grid design and
`GridEnvSys`. The representation is `l2RepN` of the rebased model, which whitens `Σ(·,η)` (`rebase_SigU`). -/
theorem baseB_paper (A : P3Atoms q r M.N) (R : L2Rep q (P3Vec r) M.N (E × Fin 2)) (dl : ℕ) (hB : M.AssBC2)
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => M.Δ n a) Aex)
    {η : P3Vec r} (hη : (M.ϑ0, η) ∈ M.Θ')
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfη : ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, η)) (f' ω) ω)
    (hfη' : ∀ ω, ‖f' ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, η) ω) :
    (M.toFoldCov.toCovData.toModel (A.withL2Local R dl M.toFoldCov.toCovData.SigU)).baseB η := by
  set Mη := M.rebase η hη
  have hW := l2RepN_whitens (M := Mη) (max Mη.CbAB 1)
  have hL : (Mη.l2RepN (max Mη.CbAB 1)).LocalM :=
    l2RepN_localM (Mη.l2RepEnvC_localM hB hDd hDd0 hgrid hAω hfη hfη' le_rfl hES) (Δ_small hES)
  refine ⟨Mη.l2RepN (max Mη.CbAB 1), Mη.sqrtW, fun n => ⟨(hW n).1, ?_, fun u => ?_⟩, hL, l2RepN_reg _,
    fun n a => (measurable_const.mul (measurable_const.mul (Mη.measurable_l2Env Mη.γ n a))).aestronglyMeasurable⟩
  · have := (hW n).2.1
    rw [← rebase_SigU hη]; exact this
  · have := (hW n).2.2 u η
    rw [← rebase_SigU hη]; exact this

/-- **`thm:nuislan`(a) second display, (b), (c) at every `η ∈ H'`**, folded model, `L²` route (known smoothness),
with no named input: the hypotheses of `P3_thm_nuislan_paper_AB` without (B) at `η`, which follows here from
Assumption (H)(ii) (`hfH`, `hfH'`: (B2) of Assumption B for `ϑ ↦ f_{ϑ,η}` at `ϑ₀`, `η ∈ H'`, with the constant
`Aω` of `η₀`; Assumptions A–B and `AssBC2` are stated on all of `Θ' ⊇ {ϑ₀} × H'`) by `baseB_paper`. -/
theorem P3_thm_nuislan_paper_ABH (M : P3FoldModelAB q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N)
    (hB : M.AssBC2) (hd : 1 ≤ d)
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
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηf : P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηd : P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hNs : P3AssN M H' γ' CN dηf dηd)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ H', ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ H', ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    {η : P3Vec r} (hη : η ∈ H') :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 η - M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => P.Γn n η) atTop (𝓝 Γ) ∧
    (∀ u : P3Vec q, TendstoInMeasure (P.QM η) (fun n ω => P.L n u η ω - P.L n 0 η ω -
      (inner ℝ u (P.Z n η ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => P.Z n η) atTop id (fun _ => P.QM η)
      (ProbabilityTheory.multivariateGaussian 0 Γ) ∧
    TendstoInMeasure (P.QM P.η0) (fun n ω => P.Z n η ω - P.Z n P.η0 ω) atTop 0 := by
  intro M' P
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hb : P.baseB η := baseB_paper (M := M') (A.withL2Spec (M'.l2RepN (max M'.CbAB 1)))
    (M'.l2RepN (max M'.CbAB 1)) d hB hDd hDd0 hgrid' hES (hNs.slice η hη) hAω (hfH η hη) (hfH' η hη)
  exact P3_thm_nuislan_paper_AB M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1
    hnoise nobs hC2 hΓ hNs hη hb

end P3FoldModelAB

end MLEJets.Bridge
