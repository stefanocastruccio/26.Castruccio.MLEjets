import MLEJets.Bridge.P1CorVerifyDQumleWitnessGrad51k
import MLEJets.NlBetaQuGradW

/-!
# `QuNearF3w` (F(iii) at every point, no joint regularity) for the witness `w2fam`

* **`w2_QuNearF3w`**: `w2fam.QuNearF3w Θcw γ 4` (the score gradients exist off the origin; bounds from `w2_QuNearF3`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta.Witness

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.Skeleton

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- **F(iii) at every point for the witness.** -/
theorem w2_QuNearF3w (γ : Fin 2 → ℝ) : w2fam.QuNearF3w Θcw γ 4 where
  nonneg := by norm_num
  diffs θ _ a ω _ := by
    have hne : ∀ ω : E1, 1 + ‖ω‖ ^ 2 ≠ 0 := fun ω => (log_pos_arg ω).ne'
    show DifferentiableAt ℝ (fun ω' => w2Dℓ θ w2fam.η0 ω' (Pi.single a 1)) ω
    simp_rw [w2Dℓ_apply]
    have h := ((((hasStrictFDerivAt_norm_sq ω).hasFDerivAt.const_add 1).log (hne ω)).const_mul
      (b2' (θ 1))).mul_const ((Pi.single a 1 : Fin 2 → ℝ) 1)
    exact (h.const_sub ((Pi.single a 1 : Fin 2 → ℝ) 0)).differentiableAt
  gradβ := (w2_QuNearF3 γ).gradβ
  gradj := (w2_QuNearF3 γ).gradj

end MLEJets.NlBeta.Witness
