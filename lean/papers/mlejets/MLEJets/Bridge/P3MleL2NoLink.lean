import MLEJets.Bridge.P3JointMleL2

/-!
# Part 3: `thm:mle`, maximum-likelihood part, on the `L²` route without the constant link `K_N C_N ≤ max(C_b,1)`

`P3_thm_mle_ML_of_NJH` (`MLEJets/Bridge/P3MleL2Paper.lean`) carries the condition `K_N C_N ≤ max(C_b,1)`, which is not
stated in the paper. The representation constant `C_s` only enters the atoms, so with `C_s = max(C_b,1,K_NC_N)` the
condition disappears: `P3_thm_mle_ML_of_NJH_noLink` is `P3_thm_jointmle_ML_of_NJH` with `H = H₁ = {η₀}`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- **`thm:mle`, maximum-likelihood part (known smoothness), `L²` route, given the joint regularity `P3AssNJH`, with no
condition linking the constants.** Hypotheses as `P3_thm_mle_ML_of_NJH` without `K_N C_N ≤ max(C_b,1)`; the atoms are
read on `l2RepN C_s` with `C_s = max(C_b,1,K_NC_N)` (the atoms do not enter the likelihood). Every exact maximiser `uh`
of the likelihood over `Uₙ = Δₙ⁻¹(Θ-θ₀)` (at `η = η₀`) satisfies `uh = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable,
`uh ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_mle_ML_of_NJH_noLink (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
    (hd : 1 ≤ d) (hconv : Convex ℝ M.Θ')
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    (heven : ∀ p ∈ M.Θ', ∀ η, M.fθ p (-η) = M.fθ p η)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ')
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hJ : P3AssNJH M M.Uθ {M.η0} H' γ' CN dηfJ dηdJ) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax P.L (M'.boxU lo hi) {P.η0} uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) :=
  P3_thm_jointmle_ML_of_NJH hq hN A hB hd hconv hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise nobs
    hC2 hΓ hAssD hJ (convex_singleton _) subset_rfl isClosed_singleton (singleton_nonempty _)

end P3FoldModelAB

end MLEJets.Bridge
