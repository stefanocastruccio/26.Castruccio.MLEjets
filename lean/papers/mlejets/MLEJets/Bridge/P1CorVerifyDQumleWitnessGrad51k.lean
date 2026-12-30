import MLEJets.Bridge.P1CorVerifyDQumleWitnessFar

/-!
# The gradient clause of `ass:nlbeta`(i) at every `ω` for the witness `w2fam`

* `w2Lω_norm_le`: `|∇_ω log f| ≤ 5(1+|ω|)^{-1}` at every `ω` (origin included) on `Θ_c = ball(ϑ₀, 1/16)`.
* **`w2_gradAll`**: the input `hgradAll` of `cor_verify_d_qumle_paper_51k` holds for `w2fam`.
* **`w2_far_inputs_51k`**: `w2_QuFarF ∧ w2_gradAll` (with `w2_model_inputs`: every model input of
  `cor_verify_d_qumle_paper_51k` holds for the witness; `LikThm` is not checked).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta.Witness

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.Skeleton
open scoped InnerProductSpace

local notation "E1" => EuclideanSpace ℝ (Fin 1)

lemma w2Lω_norm_le {θ : Fin 2 → ℝ} (hθ : θ ∈ Θcw) (η : P2Vec 0) (ω : E1) :
    ‖w2Lω θ η ω‖ ≤ 5 * (1 + ‖ω‖)⁻¹ := by
  have h1 := (Θcw_coords hθ).2
  have hβ0 : 0 ≤ θ 1 := by linarith [(abs_lt.1 h1).1]
  have hβ1 : θ 1 ≤ 5 / 4 := by linarith [(abs_lt.1 h1).2]
  have hn : ‖innerSL ℝ ω‖ = ‖ω‖ := innerSL_apply_norm ℝ ω
  have hp : 0 < 1 + ‖ω‖ ^ 2 := by positivity
  have hq : 0 < 1 + ‖ω‖ := by positivity
  rw [w2Lω, b2_of_Θcw hθ, norm_smul, norm_smul, norm_smul, hn, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg hβ0, abs_of_pos (inv_pos.2 hp), abs_of_pos two_pos]
  have key : 2 * ‖ω‖ * (1 + ‖ω‖) ≤ 4 * (1 + ‖ω‖ ^ 2) := by nlinarith [norm_nonneg ω, sq_nonneg (‖ω‖ - 1)]
  have h2 : (1 + ‖ω‖ ^ 2)⁻¹ * (2 * ‖ω‖) ≤ 4 * (1 + ‖ω‖)⁻¹ := by
    rw [inv_mul_eq_div, div_le_iff₀ hp,
      show 4 * (1 + ‖ω‖)⁻¹ * (1 + ‖ω‖ ^ 2) = 4 * (1 + ‖ω‖ ^ 2) / (1 + ‖ω‖) by field_simp,
      le_div_iff₀ hq]
    linarith
  calc θ 1 * ((1 + ‖ω‖ ^ 2)⁻¹ * (2 * ‖ω‖)) ≤ θ 1 * (4 * (1 + ‖ω‖)⁻¹) := by gcongr
    _ ≤ 5 / 4 * (4 * (1 + ‖ω‖)⁻¹) := by gcongr
    _ = 5 * (1 + ‖ω‖)⁻¹ := by ring

/-- **`ass:nlbeta`(i), gradient clause at every `ω`, for the witness.** -/
theorem w2_gradAll : ∀ θ ∈ Θcw, ∀ η ∈ ({0} : Set (P2Vec 0)), Differentiable ℝ (w2fam.ℓ θ η) ∧
    ∀ ω, ‖fderiv ℝ (w2fam.ℓ θ η) ω‖ ≤ 5 * (1 + ‖ω‖)⁻¹ := by
  intro θ hθ η _
  have hd : ∀ ω : E1, HasFDerivAt (w2fam.ℓ θ η) (w2Lω θ η ω) ω := fun ω => by
    have hP : (1 : ℝ) + ‖ω‖ ^ 2 ≠ 0 := by positivity
    exact (hasFDerivAt_log_affine (θ 0) (b2 (θ 1)) 1 hP).congr_of_eventuallyEq
      (Eventually.of_forall fun ξ => rfl)
  exact ⟨fun ω => (hd ω).differentiableAt, fun ω => by rw [(hd ω).fderiv]; exact w2Lω_norm_le hθ η ω⟩

/-- **The far-region inputs of `cor_verify_d_qumle_paper_51k` hold for the witness.** -/
theorem w2_far_inputs_51k :
    w2fam.QuFarF Θcw Θnw {0} {0} (15 / 16) (17 / 16) (Real.exp (-1)) (4 * Real.exp 1) 0 5
      (bandCv 1 * (Real.log (3 / 2) / 2) ^ 2) 2 w2Lω ∧
    (∀ θ ∈ Θcw, ∀ η ∈ ({0} : Set (P2Vec 0)), Differentiable ℝ (w2fam.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (w2fam.ℓ θ η) ω‖ ≤ 5 * (1 + ‖ω‖)⁻¹) :=
  ⟨w2_QuFarF, w2_gradAll⟩

end MLEJets.NlBeta.Witness
