import MLEJets.NlBetaQuGradW

/-!
# `QuNearF3` (51i, with joint `C²`) implies `QuNearF3w`

So `cor_verify_d_qumle_paper_51k_F3w` (with `QuNearF3w`) generalizes `cor_verify_d_qumle_paper_51k` (with
`QuNearF3`).

* **`QuNearF3.toW`**: the score gradients exist off the origin under joint `C²` regularity.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module ContinuousLinearMap
open GaussianLean.R1 MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`QuNearF3` implies `QuNearF3w`.** -/
theorem QuNearF3.toW {Θc : Set (Fin q → ℝ)} {γ : Fin q → ℝ} {CG : ℝ} (hF : P.QuNearF3 Θc γ CG) :
    P.QuNearF3w Θc γ CG where
  nonneg := hF.nonneg
  diffs θ hθ a ω hω := by
    have hdF : ∀ ω' : E, ω' ≠ 0 → DifferentiableAt ℝ P.Fj (θ, ω') := fun ω' hω' =>
      (hF.smooth θ hθ ω' hω').differentiableAt (by norm_num)
    have hddF : DifferentiableAt ℝ (fderiv ℝ P.Fj) (θ, ω) :=
      ((hF.smooth θ hθ ω hω).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hev : (fun ω' => P.Dℓ θ P.η0 ω' (Pi.single a 1)) =ᶠ[𝓝 ω]
        fun ω' => fderiv ℝ P.Fj (θ, ω') (inl ℝ (Fin q → ℝ) E (Pi.single a 1)) := by
      filter_upwards [isOpen_ne.mem_nhds hω] with ω' hω'
      rw [P.Dℓ_eq_comp_inl (hdF ω' hω')]; rfl
    have hc : HasFDerivAt (fun ω' => fderiv ℝ P.Fj (θ, ω'))
        ((fderiv ℝ (fderiv ℝ P.Fj) (θ, ω)).comp (inr ℝ (Fin q → ℝ) E)) ω :=
      hddF.hasFDerivAt.comp ω (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ ω)
    have := hc.clm_apply (hasFDerivAt_const (inl ℝ (Fin q → ℝ) E (Pi.single a 1)) ω)
    exact this.differentiableAt.congr_of_eventuallyEq hev
  gradβ := hF.gradβ
  gradj := hF.gradj

end NlBetaFamily

end MLEJets.NlBeta
