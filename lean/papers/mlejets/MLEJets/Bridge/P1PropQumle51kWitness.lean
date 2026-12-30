import MLEJets.Bridge.P1PropQumle51k
import MLEJets.Bridge.P1CorVerifyDQumleWitnessF3w

/-!
# The new hypotheses of `prop_qumle_paper_51k'` hold for the witness `w2fam`

* **`w2_QuFarB`**: `QuFarB` for `w2fam` (from `w2_QuFarF`).
* **`w2_inputs_51k`**: `QuFarB ∧ hgradAll ∧ QuNearF3w` for `w2fam` on `Θ_c = ball(ϑ₀,1/16)`, `Θₙ = ball(ϑ₀,1/32)`,
  `H = H₁ = {0}` (with `w2_model_inputs` of 51i: `QuNearF`, `QuNearF2`, `ass:nlbeta`(iv)).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta.Witness

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.Skeleton

/-- **`QuFarB` for the witness.** -/
theorem w2_QuFarB :
    w2fam.QuFarB Θcw Θnw {0} {0} (15 / 16) (17 / 16) (Real.exp (-1)) (4 * Real.exp 1) 0
      (bandCv 1 * (Real.log (3 / 2) / 2) ^ 2) 2 where
  sub := w2_QuFarF.sub
  sub1 := w2_QuFarF.sub1
  βlo := w2_QuFarF.βlo
  βrange := w2_QuFarF.βrange
  cP_pos := w2_QuFarF.cP_pos
  lo := w2_QuFarF.lo
  hi := w2_QuFarF.hi
  nuis := w2_QuFarF.nuis
  cb_pos := w2_QuFarF.cb_pos
  band := w2_QuFarF.band

/-- **The new inputs hold for the witness.** -/
theorem w2_inputs_51k :
    w2fam.QuFarB Θcw Θnw {0} {0} (15 / 16) (17 / 16) (Real.exp (-1)) (4 * Real.exp 1) 0
      (bandCv 1 * (Real.log (3 / 2) / 2) ^ 2) 2 ∧
    (∀ θ ∈ Θcw, ∀ η ∈ ({0} : Set (P2Vec 0)), Differentiable ℝ (w2fam.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (w2fam.ℓ θ η) ω‖ ≤ 5 * (1 + ‖ω‖)⁻¹) ∧
    w2fam.QuNearF3w Θcw (fun _ => 0) 4 :=
  ⟨w2_QuFarB, w2_gradAll, w2_QuNearF3w _⟩

end MLEJets.NlBeta.Witness
