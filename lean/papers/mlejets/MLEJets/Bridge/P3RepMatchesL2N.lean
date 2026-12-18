import MLEJets.Bridge.P3AssNJ
import MLEJets.Bridge.L2PaperWrap

/-!
# `P3RepMatchesL2` for the folded model (`l2RepN`)

* `P3FoldModelAB.l2RepN_repMatchesL2`: on the concrete model whose local atoms are read on `R = l2RepN C_s`
  (`withL2Local`, nuisance atoms `nuisAtoms`), `R` whitens `Σₙ` at `η₀` (`sqrtW`), the covariance data have their
  derivative fields, the skeleton's (F2) atom `σ_a` is `‖Π∂_{u_a}RΠ‖` itself, and (F4) of `R` is part of `R.LocalM`
  (discharged by `l2RepN_localM`/`l2RepEnvC_localM` from Assumptions A–B, `AssBC2`, the design, (A3'), `GridEnvSys`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- **`P3RepMatchesL2` for `l2RepN`**: whitening by `sqrtW` (`l2RepN_whitens`), `IsDeriv` (`toCovData_isDeriv`),
`sigD_le` by definition of the atoms (`le_rfl`), `hf4` from `R.LocalM`. -/
theorem l2RepN_repMatchesL2 {Cs : ℝ} (hL : (M.l2RepN Cs).LocalM) (A : P3Atoms q r M.N) (U : Set (P3Vec q))
    (H' : Set (P3Vec r)) (nobs : ℕ → ℝ) :
    P3RepMatchesL2 (M.toFoldCov.toCovData.toModel
        (M.nuisAtoms U H' (A.withL2Local (M.l2RepN Cs) d M.toFoldCov.toCovData.SigU)))
      nobs M.toFoldCov.toCovData.toCovData (M.l2RepN Cs) M.sqrtW where
  whitens := l2RepN_whitens Cs
  η₀_eq := rfl
  η₀_M := rfl
  deriv := M.toFoldCov.toCovData.toCovData_isDeriv
  sigD_le := fun _ _ _ _ => le_rfl
  hf4 := fun _ => hL.2.1

end P3FoldModelAB

end MLEJets.Bridge
