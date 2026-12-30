import MLEJets.Bridge.GridJointCovData50e

/-!
# The (F1), (F2), (E), (B) atoms are unchanged by the REML criterion

`P3Atoms.withReml` changes only the REML criterion `Lreml`; the spectral atoms, `σ(∂_{u_a}R)`, `envE`, `baseB`
(and the nuisance atoms) are those of the underlying atoms. Hence the (F1), (F2), (E) and (B) parts of
`HypGlobalVerif` proved in 50j for the ML model with the `L²` atoms of `cnRepJ` hold verbatim for the REML model
`D.toModel (A.withReml …)` (the model `remlModel` of `centNuis_jointbeta_reml_reduce` / `_prof_reduce`).

* `withReml_hypF1_iff`, `withReml_hypF2_iff`, `withReml_hypE_iff`, `withReml_hypN_iff`, `withReml_baseB_iff`
  (general, `Iff.rfl`): rewriting with these turns `cnRepJ_hypF1`, `cnRepJ_hypF2`, `cnRepJ_hypE`,
  `centNuis_baseB` into the corresponding statements for `remlModel` (specialised corollaries were not stated: the
  elaboration of the specialised types exceeded the heartbeat budget).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open GaussianLean GaussianLean.Skeleton

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section general

variable {q r : ℕ} (D : P3CovData q r) (A : P3Atoms q r D.N) {k : ℕ → ℕ}
    (Ac : ∀ n, Matrix (Fin (D.N n)) (Fin (k n)) ℝ) (hAc : ∀ n, Function.Injective (Ac n).mulVec)

theorem withReml_hypF1_iff (S : ℕ → Set (P3Vec q)) (H : Set (P3Vec r)) :
    (D.toModel (A.withReml D.toCovData Ac hAc)).HypF1 S H ↔ (D.toModel A).HypF1 S H := Iff.rfl

theorem withReml_hypF2_iff (H : Set (P3Vec r)) :
    (D.toModel (A.withReml D.toCovData Ac hAc)).HypF2 H ↔ (D.toModel A).HypF2 H := Iff.rfl

theorem withReml_hypE_iff (S : ℕ → Set (P3Vec q)) (H : Set (P3Vec r)) :
    (D.toModel (A.withReml D.toCovData Ac hAc)).HypE S H ↔ (D.toModel A).HypE S H := Iff.rfl

theorem withReml_hypN_iff (S : ℕ → Set (P3Vec q)) (H : Set (P3Vec r)) :
    (D.toModel (A.withReml D.toCovData Ac hAc)).HypN S H ↔ (D.toModel A).HypN S H := Iff.rfl

theorem withReml_baseB_iff (η : P3Vec r) :
    (D.toModel (A.withReml D.toCovData Ac hAc)).baseB η ↔ (D.toModel A).baseB η := Iff.rfl

end general

end MLEJets.Bridge
