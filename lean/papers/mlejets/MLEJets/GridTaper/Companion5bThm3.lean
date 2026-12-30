import MLEJets.GridTaper.Companion5bNegligible
import MLEJets.GridTaper.Companion5bMeas
/-!
# Companion Theorem 5(b): `Thm5b'` from the inputs of steps (b)–(d) of Proposition `onestep`

`thm5b'_of_score`: `Thm5b'` holds given, under its hypotheses,
* `LamRegInputs` (deterministic inputs on the smoothness regressor `λ^h_N`: Lindeberg bound, `H̃^e_N → G_{e,c}`,
  Step-2 limits);
* measurability of `β' ↦ B^h_j(k; β')` (for all `β' ∈ ℝ`: the estimator evaluates the basis at the random pilot,
  also outside `𝓑`, where Assumption 4 says nothing; without it `θ̂^c` need not be measurable);
* for every pilot with the rate: `Ĥ^c_N → G_{e,c}` in probability and `ŝ^c_N - s^e_N = o_P(1)` (steps (b)–(d)).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

variable {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **`Thm5b'` from the inputs of steps (b)–(d)**. -/
theorem thm5b'_of_score
    (HL : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR → LamRegInputs D bβ μ β (gridGec (eβ β) (ℓ β 0) β γ D.c) f)
    (HB : ∀ N j m, Measurable fun β' => Bh D bβ N β' j m)
    (HS : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        TendstoInProb P atTop (fun N ω => toPi (HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
          (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) ∧
        IsLittleOP P atTop (fun N ω => scT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
          sE D bβ μ β N (ξ N ω).ofLp) 1) :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi := by
  refine thm5b'_of_negligible HL fun R Mo A Ω mΩ P _ ξ hξ βt hβm hβ => ⟨fun N => ?_, ?_⟩
  · exact thetaNorm_aemeasurable D bβ μ β N (HB N) (ξ N) (hξ N).aemeasurable (βt N) (hβm N)
  · obtain ⟨hG, hS⟩ := HS R Mo A Ω mΩ P ξ hξ βt hβm hβ
    exact negligible_of_score R Mo A (HL R Mo A) ξ hξ βt hG hS

end Microergodic.C5b
