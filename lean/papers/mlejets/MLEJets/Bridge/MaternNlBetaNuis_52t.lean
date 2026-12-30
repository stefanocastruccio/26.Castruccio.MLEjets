import MLEJets.Bridge.MaternNlBetaFamily_52t
import MLEJets.Bridge.P2CNuisC3_51p

/-!
# The remaining analytic fields of `NlBetaAss_52m` for the Matérn `(τ, a, β)` family

* **`mD2ℓ_continuousOn_52t`**: `ϑ ↦ D²ℓ_ϑ(ω)` is continuous on `{a > 0}` (field `D2cont`, with `D2ℓ = mD2ℓ`; `log f` is
  `C²` in `ϑ`);
* **`maternJet_nuisScoreBound_52t`**, **`maternJet_nuisMixed_52t`**: for `maternJetNlBeta_52t` the nuisance is inert
  (the range is a jet coordinate), so the nuisance bounds of Section `sec:nuggetlan` (`NuisScoreBound`, any `γ'` with
  `2γ' > d`, any constant `C ≥ 0`) and the mixed bound `|∂_η∂_a log f| ≤ Cw_{γ'}` hold with zero derivatives, on any
  bounded convex `H' ∋ η₀` (fields `nuis`, `nuisMixed`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.MaternNlBetaR52t

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.NlBeta GaussianLean.Skeleton

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`D2cont`**: `ϑ ↦ mD2ℓ ϑ ω a` is continuous on any set where `a > 0`. -/
theorem mD2ℓ_continuousOn_52t {Θ' : Set (Fin 3 → ℝ)} (hpos : ∀ θ ∈ Θ', 0 < θ 1) (ω : E) (a : Fin 3) :
    ContinuousOn (fun θ => mD2ℓ θ ω a) Θ' := by
  have hX : ∀ θ ∈ Θ', θ 1 + ‖ω‖ ^ 2 ≠ 0 := fun θ hθ =>
    (add_pos_of_pos_of_nonneg (hpos θ hθ) (sq_nonneg _)).ne'
  have hc1 : Continuous fun θ : Fin 3 → ℝ => θ 1 + ‖ω‖ ^ 2 := (continuous_apply 1).add continuous_const
  have hinv : ContinuousOn (fun θ : Fin 3 → ℝ => (θ 1 + ‖ω‖ ^ 2)⁻¹) Θ' := hc1.continuousOn.inv₀ hX
  fin_cases a
  · simp only [mD2ℓ, Fin.zero_eta, Fin.isValue, ↓reduceIte]
    exact continuousOn_const
  · simp only [mD2ℓ, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq]
    have h1 : ContinuousOn (fun θ : Fin 3 → ℝ => -(θ 1 + ‖ω‖ ^ 2)⁻¹ • pr 2) Θ' :=
      hinv.neg.smul (continuousOn_const (c := pr 2))
    have hq : ContinuousOn (fun θ : Fin 3 → ℝ => θ 2 / (θ 1 + ‖ω‖ ^ 2) ^ 2) Θ' :=
      (continuous_apply 2).continuousOn.div ((hc1.pow 2).continuousOn (s := Θ')) fun θ hθ => by
        show (θ 1 + ‖ω‖ ^ 2) ^ 2 ≠ 0
        exact pow_ne_zero 2 (hX θ hθ)
    have h2 : ContinuousOn (fun θ : Fin 3 → ℝ => (θ 2 / (θ 1 + ‖ω‖ ^ 2) ^ 2) • pr 1) Θ' :=
      hq.smul (continuousOn_const (c := pr 1))
    exact h1.add h2
  · simp only [mD2ℓ, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact hinv.neg.smul (continuousOn_const (c := pr 1))

variable {am a0 βm β0 : ℝ} (Ba : SmLinkData am a0) (Bb : SmLinkData βm β0)

/-- **The nuisance score bound** (`NuisScoreBound`) for the inert nuisance of `maternJetNlBeta_52t`. -/
theorem maternJet_nuisScoreBound_52t {r : ℕ} (ham : 0 < am) (hdm : (d : ℝ) < 2 * βm) (τ0 a0' β0' : ℝ)
    (ha0 : Ba.b a0' = a0') (hb0 : Bb.b β0' = β0') (hbD0 : Bb.bD β0' = 1) (hdβ : (d : ℝ) < 2 * β0')
    (η0 : P2Vec r) {H H' : Set (P2Vec r)} (hconv : Convex ℝ H') (hsub : H ⊆ H') (hmem : η0 ∈ H') {RH : ℝ}
    (hbd : ∀ η ∈ H', ‖η - η0‖ ≤ RH) {γ' C : ℝ} (hγ : (d : ℝ) < 2 * γ') (hC : 0 ≤ C) :
    (maternJetNlBeta_52t (d := d) Ba Bb ham hdm τ0 a0' β0' ha0 hb0 hbD0 hdβ η0).NuisScoreBound H H' γ' C RH where
  gt := hγ
  convex := hconv
  sub := hsub
  mem := hmem
  bd := hbd
  deriv η hη ω := ⟨0, (hasFDerivWithinAt_const _ _ _), by
    rw [norm_zero]; exact mul_nonneg hC (by unfold GaussianLean.R1.wP; positivity)⟩

/-- **The mixed nuisance bound** (`nuisMixed`) for the inert nuisance of `maternJetNlBeta_52t`. -/
theorem maternJet_nuisMixed_52t {r : ℕ} (ham : 0 < am) (hdm : (d : ℝ) < 2 * βm) (τ0 a0' β0' : ℝ)
    (ha0 : Ba.b a0' = a0') (hb0 : Bb.b β0' = β0') (hbD0 : Bb.bD β0' = 1) (hdβ : (d : ℝ) < 2 * β0')
    (η0 : P2Vec r) {H' : Set (P2Vec r)} {γ' C : ℝ} (hC : 0 ≤ C) :
    ∀ η ∈ H', ∀ (ω : E) (a : Fin 3), ∃ G : P2Vec r →L[ℝ] ℝ,
      HasFDerivWithinAt (fun e => (maternJetNlBeta_52t (d := d) Ba Bb ham hdm τ0 a0' β0' ha0 hb0 hbD0 hdβ η0).Dℓ
        (maternJetNlBeta_52t (d := d) Ba Bb ham hdm τ0 a0' β0' ha0 hb0 hbD0 hdβ η0).ϑ0 e ω (Pi.single a 1)) G H' η ∧
      ‖G‖ ≤ C * GaussianLean.R1.wP γ' ω := fun η _ ω a =>
  ⟨0, hasFDerivWithinAt_const _ _ _, by
    rw [norm_zero]; exact mul_nonneg hC (by unfold GaussianLean.R1.wP; positivity)⟩

end MLEJets.Bridge.MaternNlBetaR52t
