import MLEJets.Bridge.P3RegL2NJH
import MLEJets.Bridge.P3L2LocalFull
/-!
# Part 3: `P3AllMatchesL2` for the concrete folded model (`L²` route, paper's form of (H))

For the folded model with the spectral atoms read on `l2RepN` (`withL2Spec`), the local atoms read on `l2RepN`
(`withL2Local`) and the nuisance atoms `nuisAtomsH`:

* `l2RepN_allMatchesL2H`: `P3AllMatchesL2` (spectral fields by `P3AllMatchesL2.of_l2Spec`, the Gaussian KL
  identity by `P3CovData.kl_law`, (N) by `l2RepN_nuis_JH`);
* `l2RepN_lk_d_JH_full`: `P3LkSupMatWithin`, `P3LkKLMat`, `P3LkTailHS` for this model from `P3AssNJH`, `AssBC2` and
  `LocalM` only.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d} {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- The atoms of the `L²` route: spectral and local atoms read on `l2RepN`, nuisance atoms `nuisAtomsH`. -/
noncomputable def l2AtomsH (M : P3FoldModelAB q r d) (U : Set (P3Vec q)) (H' : Set (P3Vec r)) (Cs : ℝ)
    (A : P3Atoms q r M.N) : P3Atoms q r M.N :=
  M.nuisAtomsH U H' ((A.withL2Spec (M.l2RepN Cs)).withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU)

/-- **`P3AllMatchesL2` for `l2RepN`**: spectral atoms read on `R`, the Gaussian KL identity of the laws of the data
vector, (N) from `P3AssNJH`. -/
theorem l2RepN_allMatchesL2H (hJ : P3AssNJH M U H H' γ' CN dηfJ dηdJ) (Cs : ℝ) (A : P3Atoms q r M.N) :
    P3AllMatchesL2 (M.toFoldCov.toCovData.toModel (M.l2AtomsH U H' Cs A))
      M.toFoldCov.toCovData.toCovData (M.l2RepN Cs) :=
  P3AllMatchesL2.of_l2Spec (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun n u => M.toFoldCov.toCovData.kl_law n u)
    (l2RepN_nuis_JH hJ Cs _ M.toFoldCov.toCovData.SigU)

/-- **(d) for `l2RepN` from the paper's hypotheses**: `P3LkSupMatWithin`, `P3LkKLMat`, `P3LkTailHS` for the folded
model with atoms `l2AtomsH`, from `P3AssNJH`, `AssBC2` and `LocalM` (no `P3AllMatchesL2` input left). -/
theorem l2RepN_lk_d_JH_full (hJ : P3AssNJH M U H H' γ' CN dηfJ dηdJ) (hB : M.AssBC2) {Cs : ℝ}
    (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs) (hL : (M.l2RepN Cs).LocalM) (A : P3Atoms q r M.N)
    (nobs : ℕ → ℝ) :
    let P := M.toFoldCov.toCovData.toModel (M.l2AtomsH U H' Cs A)
    P3LkSupMatWithin P nobs M.toFoldCov.toCovData.toCovData ∧ P3LkKLMat P nobs M.toFoldCov.toCovData.toCovData ∧
      P3LkTailHS P nobs M.toFoldCov.toCovData.toCovData :=
  l2RepN_lk_d_JH hJ hB hCs hCsN hL (A.withL2Spec (M.l2RepN Cs)) nobs (l2RepN_allMatchesL2H hJ Cs A)

end P3FoldModelAB

end MLEJets.Bridge
