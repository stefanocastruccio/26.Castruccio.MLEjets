import MLEJets.Bridge.SemiparGridWorkingOS_52e
import MLEJets.Bridge.GridProjEtaML50f

/-!
# `thm:semipar`, branch (v): the working ML for any compact convex `H` and any closed `H₁ ⊆ H`

`semipar_grid_working_ML_52e` assumes `(interior H).Nonempty` (through `P3_thm_grid_b_paper_H_gen`). With the
convex-`H` version of the grid ML theorem (`P3_thm_jointmle_ML_H_conv`, which needs only `H` convex), the interior
assumption is dropped and the nuisance may be maximised over any closed nonempty `H₁ ⊆ H` (`{η*}` and `H` included):

* **`semipar_grid_working_ML_conv_52e`**: every maximiser of the **working** likelihood over `Uₙ × H₁`
  (`H₁ ⊆ H` closed nonempty), computed from the grid data, satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and `ûₙ ⇒ N(0,Γ⁻¹)` under
  every `(η,t) ∈ H × [0,1]`, in particular under the truth `f_⋆` (`(η₀,1)`).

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

/-- **`thm:semipar`(c), grid branch (v): the working ML, any compact convex `H`, any closed `H₁ ⊆ H`.** Hypotheses
of `semipar_grid_working_ML_52e` without `(interior H).Nonempty`. `Pw`: the working grid model (any atoms), `P`: the
augmented one (any atoms), on the same data space. For every closed nonempty `H₁ ⊆ H` and every maximiser
`(ûₙ, η̂ₙ)` of the working likelihood over `Uₙ × H₁` computed from the grid data: under every `(η,t) ∈ H × [0,1]`,
in particular the truth, `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable, `ûₙ ⇒ N(0,Γ⁻¹)`. -/
theorem semipar_grid_working_ML_conv_52e (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q (r + 1) M.N)
    (Aw : P3Atoms q r M.N) (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) :
    let Mw' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let Pw := Mw'.toFoldCov.toCovData.toModel Aw
    let M' := (hH.aug M).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel A
    ∀ H1 : Set (P3Vec r), H1 ⊆ M.H → IsClosed H1 → H1.Nonempty →
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r),
      Pw.IsMax Pw.L (Mw'.boxU lo hi) H1 uh eh → Mw'.toFoldCov.toCovData.IsStageStat uh →
      ∀ e ∈ (hH.aug M).H, P.Expand uh e ∧ ((∀ n, AEMeasurable (uh n) (P.QM e)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM e) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro Mw' Pw M' P H1 hH1 hH1c hH1n uh eh hmax hs e he
  obtain ⟨H'', CN'', hJa⟩ := hH.aug_Hi M hJ
  have hBa := hH.aug_assBC2H M hB
  have hB2a := hH.aug_B2 M hB2
  have hevena := hH.aug_even M heven
  have hC1a := hH.aug_hC1 M hC1
  have hC2a := hH.aug_hC2 M hC2
  have hmaxa := hH.aug_isMax_slice M _ A Aw lo hi hmax
  have hcl : IsClosed (augSet H1 ({0} : Set ℝ)) :=
    (augSet_compact (hJ.H_compact.of_isClosed_subset hH1c hH1) isCompact_singleton).isClosed
  have hsub : augSet H1 ({0} : Set ℝ) ⊆ (hH.aug M).H :=
    augSet_mono hH1 (by simp)
  obtain ⟨η1, hη1⟩ := hH1n
  have hne : (augSet H1 ({0} : Set ℝ)).Nonempty := ⟨augJ η1 0, augJ_mem_augSet.2 ⟨hη1, rfl⟩⟩
  have h0 := P3FoldModelABH.P3_thm_jointmle_ML_H_conv (M := hH.aug M) hq hN A hBa hd hDm hDd hDd0 hDf hgrid hB2a
    hevena hlo hhi hΘ hh0 hγd hC1a hnoise nobs hC2a hΓ (hH.aug_hAssD M hAssD) hJa (hH.aug_H_convex M hHv)
    hsub hcl hne uh _ hmaxa
  obtain ⟨hΓn, ⟨K, hK⟩, hHt⟩ := P3FoldModelABH.nuis_transfer_H (M := hH.aug M) hq hN A hBa hd hDm hDd hDd0 hDf
    hgrid hB2a hevena hh0 hγd hC1a hnoise nobs hC2a hΓ hJa A
  obtain ⟨hc, hZ, hclt⟩ := hHt e he
  have hexp : P.Expand uh e := M'.toFoldCov.toCovData.expand_transfer_stat _ hc.2 hZ hK hs h0.1
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩

end HStar

end SemiparGrid52e

end MLEJets.Bridge
