import Mathlib

/-!
# Euclidean space versus the sup norm on `Fin d → ℝ` (moved from the MLE-jets paper folder, round 17b)

General transfer facts for `WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)`; declaration names and namespaces
are kept from their original paper modules (`MLEJets/GridTaper/PcLower`, `MLEJets/Bridge/ComposePart3Local`).

* `MLEJets.PcLower.norm_ofLp_le` (and its alias `MLEJets.Bridge.norm_ofLp_le_euclid`): `‖ω‖_∞ ≤ ‖ω‖_2`.
* `MLEJets.PcLower.setIntegral_ofLp`: `∫_{ofLp⁻¹ S} g ∘ ofLp = ∫_S g` (`ofLp` is measure preserving).

All class 1.
-/

namespace MLEJets.PcLower

open MeasureTheory

variable {d : ℕ}

/-- Transfer of set integrals from `ℝ^d` with the sup norm to `EuclideanSpace ℝ (Fin d)`. -/
lemma setIntegral_ofLp (S : Set (Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ) :
    ∫ ω in (WithLp.ofLp ⁻¹' S : Set (EuclideanSpace ℝ (Fin d))), g (WithLp.ofLp ω) = ∫ x in S, g x :=
  (PiLp.volume_preserving_ofLp (ι := Fin d)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding g S

/-- `‖ω‖_∞ ≤ ‖ω‖_2`. -/
lemma norm_ofLp_le (ξ : EuclideanSpace ℝ (Fin d)) : ‖(WithLp.ofLp ξ : Fin d → ℝ)‖ ≤ ‖ξ‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).2 fun i => PiLp.norm_apply_le ξ i

end MLEJets.PcLower

namespace MLEJets.Bridge

/-- `‖u‖_∞ ≤ ‖u‖_2` (same as `MLEJets.PcLower.norm_ofLp_le`, kept under its round 14a name). -/
lemma norm_ofLp_le_euclid {q : ℕ} (u : EuclideanSpace ℝ (Fin q)) : ‖WithLp.ofLp u‖ ≤ ‖u‖ :=
  MLEJets.PcLower.norm_ofLp_le u

end MLEJets.Bridge
