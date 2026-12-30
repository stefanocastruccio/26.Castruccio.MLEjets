import MLEJets.Bridge.P1PropQumle51kWitness
import MLEJets.Bridge.P1PropQumle51nFull

/-!
# The hypotheses of `prop_qumle_paper_51n_full` hold for the witness `w2fam`

The witness `w2fam` (d = 1, `q = 2`, no nuisance coordinate: `r = 0`, `H = H₁ = {0} = {η₀}`) satisfies the model
inputs/51k (`w2_model_inputs`, `w2_inputs_51k`); the only new hypothesis, the `C²` clause
of Assumption F at `η₀` (`hD2c`), holds for its second-derivative field `D²ℓ = 0`.

* **`w2_inputs_51n`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta.Witness

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.Skeleton

/-- **The new input holds for the witness** (together with those): `H = {η₀}`, and
`θ ↦ D²ℓ_{θ,η₀}(ω)` is continuous on `Θ_c` for the field `D²ℓ = 0` of `w2_QuNearF2`. -/
theorem w2_inputs_51n :
    ({0} : Set (P2Vec 0)) = {w2fam.η0} ∧
    (∀ (ω : EuclideanSpace ℝ (Fin 1)) (b' : Fin 2),
      ContinuousOn (fun θ => (fun (_ : Fin 2 → ℝ) (_ : P2Vec 0) (_ : EuclideanSpace ℝ (Fin 1)) (_ : Fin 2) =>
        (0 : (Fin 2 → ℝ) →L[ℝ] ℝ)) θ w2fam.η0 ω b') Θcw) ∧
    (w2fam.QuFarB Θcw Θnw {0} {0} (15 / 16) (17 / 16) (Real.exp (-1)) (4 * Real.exp 1) 0
      (bandCv 1 * (Real.log (3 / 2) / 2) ^ 2) 2 ∧
    (∀ θ ∈ Θcw, ∀ η ∈ ({0} : Set (P2Vec 0)), Differentiable ℝ (w2fam.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (w2fam.ℓ θ η) ω‖ ≤ 5 * (1 + ‖ω‖)⁻¹) ∧
    w2fam.QuNearF3w Θcw (fun _ => 0) 4) :=
  ⟨by congr 1, fun _ _ => continuousOn_const, w2_inputs_51k⟩

end MLEJets.NlBeta.Witness
