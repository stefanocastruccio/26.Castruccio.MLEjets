import MLEJets.Bridge.SemiparGridHi_52e
import MLEJets.Bridge.GridSinglePointH50e

/-!
# `thm:semipar`, branch (v) (`thm:main1`(b) on grids, known smoothness): maximum likelihood

`supp/semipar.tex`, `thm:semipar`, branch "Theorem `main1`(b) on grids", conclusion (c) for the maximum likelihood
estimator of the working family: with the nuisance fixed at any `η* ∈ H`, or maximised over `H`, it behaves under the
truth `f_⋆ = f_{ϑ₀,η₀}(1+h_⋆)` as if the working family were correct.

The proof is the paper's: the augmented grid model `hH.aug M` (`f_{ϑ,η}(1+th_⋆)`, nuisance `(η,t) ∈ H × [0,1]`, base
nuisance `(η₀,0)`, truth `(η₀,1)`) satisfies the hypotheses of the grid ML theorems (`lem:semiaug`, files
`SemiparGrid{Aug,Transfer,Hi}_52e.lean`); the working ML with nuisance fixed at `η*` (resp. maximised over `H`) is the
augmented ML over `Uₙ × {(η*,0)}` (resp. `Uₙ × (H × {0})`), a closed subset of `H × [0,1]` that does not contain the
truth; `thm:jointmle` gives the expansion under the reference law `(η₀,0)`, and the nuisance transfer
(`nuis_transfer_H`: contiguity, `Zₙ(e) - Zₙ(η₀) → 0`, CLT; `thm:nuislan`) moves it to every `(η,t) ∈ H × [0,1]`, in
particular to the truth.

* `HStar.aug_hC1`, `aug_hC2`, `aug_hAssD`: Assumptions C and D of the augmented model at `(η₀,0)` are those of the
  working model at `η₀`.
* **`semipar_grid_ML_52e`**: (c) for ML, under every `(η,t) ∈ H × [0,1]` (fixed nuisance and joint).
* **`semipar_grid_ML_truth_52e`**: the same at the truth `(η₀,1)`, i.e. under `f_⋆`.

The likelihood `P.L` is the likelihood of the augmented model; on the slice `t = 0` its densities are those of the
working model (`HStar.aug_fθ_slice`), so its maximiser over `Uₙ × {(η*,0)}` / `Uₙ × (H × {0})` is the working ML.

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

/-- Assumption C(i) of the augmented model at `(η₀,0)` is that of the working model at `η₀`. -/
lemma aug_hC1 {cD : ℝ} (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat cD n a a) :
    ∃ C, ∀ n a, ∫ ω in gridCube (d := d) ((hH.aug M).h n) 0, mEnv ((hH.aug M).h n) ((hH.aug M).γ a) ω ^ 2 ≤
      C * (hH.aug M).toAB.Jmat cD n a a := by
  rw [hH.aug_Jmat M]; exact hC1

/-- Assumption C(ii) (`ΔJ_hΔ → Γ`) of the augmented model at `(η₀,0)` is that of the working model. -/
lemma aug_hC2 {cD : ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm cD).Δ n) (M.toAB.Jmat cD n)) atTop (𝓝 Γ)) :
    Tendsto (fun n => P3norm (((hH.aug M).toAB.withJNorm cD).Δ n) ((hH.aug M).toAB.Jmat cD n)) atTop (𝓝 Γ) := by
  rw [hH.aug_withJNorm_Δ M, hH.aug_Jmat M]; exact hC2

/-- Assumption D of the augmented model at `(η₀,0)` is that of the working model at `η₀`. -/
lemma aug_hAssD {cD : ℝ} {lo hi : Fin q → ℝ}
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.toAB.withJNorm cD).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm cD).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi (((hH.aug M).toAB.withJNorm cD).pt n u (hH.aug M).η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch ((hH.aug M).h n) : Set E),
        (foldE ((hH.aug M).h n) ((hH.aug M).fθ (((hH.aug M).toAB.withJNorm cD).pt n u (hH.aug M).η0)) ω /
          foldE ((hH.aug M).h n) ((hH.aug M).fθ ((hH.aug M).ϑ0, (hH.aug M).η0)) ω - 1) ^ 2 := by
  obtain ⟨c, C, hc, hev⟩ := hAssD
  refine ⟨c, C, hc, hev.mono fun n hn u hu => ?_⟩
  rw [hH.aug_pt_eta0 M] at hu ⊢
  rw [hH.aug_fθ_slice M, show (hH.aug M).fθ ((hH.aug M).ϑ0, (hH.aug M).η0) = M.fθ (M.ϑ0, M.η0) from
    hH.aug_fθ_eta0 M M.ϑ0]
  exact hn u hu

variable {H' : Set (P3Vec r)} {CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`thm:semipar`(c), grid branch (v), maximum likelihood, under every `(η,t) ∈ H × [0,1]`.** Hypotheses: those
of the working grid model for `thm:grid`(b) with ML (`P3_thm_grid_b_paper_H_gen`: Assumptions A–B, (B2), the
`C²`-in-`ϑ` clause and evenness on `U × H`, `ass:H`(i) on `U × H'` with order `γ'`, Assumptions C, D at `η₀`, `Θ` a box
in `U` around `ϑ₀`, `H` convex with nonempty interior, the grid design), and the deviation `h_⋆` of the statement
(`HStar`, same `γ'`). For the augmented model (`P`: its Gaussian experiment, any atoms):
1. for every `η* ∈ H`, every maximiser `uh` of the likelihood over `Uₙ × {(η*,0)}` (the working ML with nuisance
   fixed at `η*`) computed from the grid data satisfies, under every `(η,t) ∈ H × [0,1]`, `uh = Γₙ⁻¹Zₙ + o_P(1)`
   and, when measurable, `uh ⇒ N(0,Γ⁻¹)`;
2. every maximiser over `Uₙ × (H × {0})` (the working ML with the nuisance maximised over `H`) satisfies the same
   under the reference law `(η₀,0)` and, computed from the grid data, under every `(η,t) ∈ H × [0,1]`. -/
theorem semipar_grid_ML_52e (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q (r + 1) M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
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
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) (hHi : (interior M.H).Nonempty) :
    let M' := (hH.aug M).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel A
    (∀ ηs ∈ M.H, ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec (r + 1)),
      P.IsMax P.L (M'.boxU lo hi) {augJ ηs 0} uh eh → M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ e ∈ (hH.aug M).H, P.Expand uh e ∧ ((∀ n, AEMeasurable (uh n) (P.QM e)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM e) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec (r + 1)),
      P.IsMax P.L (M'.boxU lo hi) (augSet M.H {0}) uh eh →
      (P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ e ∈ (hH.aug M).H, P.Expand uh e ∧ ((∀ n, AEMeasurable (uh n) (P.QM e)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM e) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)))) := by
  intro M' P
  obtain ⟨H'', CN'', hJa⟩ := hH.aug_Hi M hJ
  have hBa := hH.aug_assBC2H M hB
  have hB2a := hH.aug_B2 M hB2
  have hevena := hH.aug_even M heven
  have hC1a := hH.aug_hC1 M hC1
  have hC2a := hH.aug_hC2 M hC2
  have hAssDa := hH.aug_hAssD M hAssD
  have hHva := hH.aug_H_convex M hHv
  have hHia := hH.aug_H_interior M hHi
  have hgrida : ∀ n (k : Fin d → ℤ), (hH.aug M).h n • zE k ∈ Dd ↔ ∃ j, (hH.aug M).m n j = k := hgrid
  have hcl : IsClosed (augSet M.H ({0} : Set ℝ)) :=
    (augSet_compact (hJ.H_compact) isCompact_singleton).isClosed
  have hsub : augSet M.H ({0} : Set ℝ) ⊆ (hH.aug M).H :=
    augSet_mono le_rfl (by simp)
  have hne : (augSet M.H ({0} : Set ℝ)).Nonempty := ⟨augJ M.η0 0, augJ_mem_augSet.2 ⟨M.η0_mem, rfl⟩⟩
  have hgen := P3FoldModelABH.P3_thm_grid_b_paper_H_gen (M := hH.aug M) hq hN
    (A := A) hBa hd hDm hDd hDd0 hDf hgrida hB2a hevena hlo hhi hΘ hh0 hγd hC1a hnoise nobs hC2a hΓ hAssDa hJa
    hHva (Or.inl hHia)
  have hjoint := P3FoldModelABH.P3_thm_jointmle_ML_H_gen (M := hH.aug M) hq hN
    A hBa hd hDm hDd hDd0 hDf hgrida hB2a hevena hlo hhi hΘ hh0 hγd hC1a hnoise nobs hC2a hΓ hAssDa hJa
    hHva (Or.inl hHia) hsub hcl hne
  obtain ⟨hΓn, ⟨K, hK⟩, hHt⟩ := P3FoldModelABH.nuis_transfer_H (M := hH.aug M) hq hN A hBa hd hDm hDd hDd0 hDf
    hgrida hB2a hevena hh0 hγd hC1a hnoise nobs hC2a hΓ hJa A
  refine ⟨fun ηs hηs uh eh hmax hs => hgen.1 (augJ ηs 0) (hH.aug_slice_mem M hηs) uh eh hmax hs,
    fun uh eh hmax => ⟨hjoint uh eh hmax, fun hs e he => ?_⟩⟩
  obtain ⟨hc, hZ, hclt⟩ := hHt e he
  have hexp : P.Expand uh e :=
    M'.toFoldCov.toCovData.expand_transfer_stat _ hc.2 hZ hK hs (hjoint uh eh hmax).1
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩

/-- **`thm:semipar`(c), grid branch (v), ML under `f_⋆`**: `semipar_grid_ML_52e` at the truth `(η₀,1)`, whose
density is `f_{ϑ₀,η₀}(1+h_⋆)` (`HStar.aug_fθ_one`). -/
theorem semipar_grid_ML_truth_52e (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q (r + 1) M.N)
    (hB : M.AssBC2H) (hd : 1 ≤ d)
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
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) (hHi : (interior M.H).Nonempty) :
    let M' := (hH.aug M).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel A
    (∀ ηs ∈ M.H, ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec (r + 1)),
      P.IsMax P.L (M'.boxU lo hi) {augJ ηs 0} uh eh → M'.toFoldCov.toCovData.IsStageStat uh →
      P.Expand uh (augJ M.η0 1) ∧ ((∀ n, AEMeasurable (uh n) (P.QM (augJ M.η0 1))) →
        TendstoInDistribution uh atTop id (fun _ => P.QM (augJ M.η0 1))
          (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec (r + 1)),
      P.IsMax P.L (M'.boxU lo hi) (augSet M.H {0}) uh eh → M'.toFoldCov.toCovData.IsStageStat uh →
      P.Expand uh (augJ M.η0 1) ∧ ((∀ n, AEMeasurable (uh n) (P.QM (augJ M.η0 1))) →
        TendstoInDistribution uh atTop id (fun _ => P.QM (augJ M.η0 1))
          (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) := by
  intro M' P
  have h := hH.semipar_grid_ML_52e M hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise
    nobs hC2 hΓ hAssD hJ hHv hHi
  exact ⟨fun ηs hηs uh eh hmax hs => h.1 ηs hηs uh eh hmax hs _ (hH.aug_truth_mem M),
    fun uh eh hmax hs => (h.2 uh eh hmax).2 hs _ (hH.aug_truth_mem M)⟩

end HStar

end SemiparGrid52e

end MLEJets.Bridge
