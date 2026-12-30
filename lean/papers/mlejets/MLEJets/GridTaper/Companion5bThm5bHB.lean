import MLEJets.GridTaper.Companion5bFluctDischB
/-!
# Companion Theorem 5(b'): from HB alone

Parts (A) (`flucA_littleOP`) and (B) (`flucB_littleOP_model`) of step (d) hold under the model, so
`thm5b'_of_HB_parts` gives `Thm5b'` from the measurability hypothesis HB alone.

* **`thm5b'_of_HB`**: `Thm5b'` from HB.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **`Thm5b'` from HB alone.** -/
theorem thm5b'_of_HB (HB : ∀ N j m, Measurable fun β' => Bh D bβ N β' j m) :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi :=
  thm5b'_of_HB_parts HB
    (fun R Mo A _ _ _ _ ξ hξ βt _ hβ l => flucA_littleOP R Mo A ξ hξ βt hβ l)
    (fun R Mo A _ _ _ _ ξ hξ βt _ hβ => flucB_littleOP_model R Mo A ξ hξ βt hβ)

end Microergodic.C5b
