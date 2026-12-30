import Mathlib

/-!
# AsymptoticStats: basic definitions

Probability limits on a **sequence of probability spaces** `(Ω n, Pₙ)`, as used in asymptotic statistics (van der Vaart 1998,
Ch. 2–3; Le Cam and Yang 2000). Probabilities of sets are measures of arbitrary sets (outer measure), so no measurability
of the random variables is needed for the definitions.

* `ConvP P X`: `Xₙ = o_P(1)`, i.e. `Pₙ(|Xₙ| ≥ ε) → 0` for every `ε > 0`;
* `BddP P X`: `Xₙ = O_P(1)`, i.e. uniformly tight;
* `Contig P Q`: `Qₙ ◁ Pₙ`, contiguity (for all sequences of sets);
* `WeightedChiSqCharBound`: the characteristic-function bound for centred weighted chi-square sums (proved in
  `AsymptoticStats.WeightedChiSquare`), stated here so that later files can be written against it.

The definitions coincide verbatim with those of the MLE-jets skeleton (`MLEJets.Skeleton.Tools`: `ConvP`, `BddP`, `Contig`),
so results transfer by `Iff.rfl`.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped Topology

namespace AsymptoticStats

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- `Xₙ = o_P(1)` under `Pₙ` (outer probability): `Pₙ(|Xₙ| ≥ ε) → 0` for every `ε > 0`. -/
def ConvP (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), Tendsto (fun n => P n {ω | ε ≤ |X n ω|}) atTop (𝓝 0)

/-- `Xₙ = O_P(1)` under `Pₙ` (uniform tightness, outer probability). -/
def BddP (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε > (0 : ENNReal), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | M < |X n ω|} ≤ ε

/-- `Q ◁ P`: `Qₙ` is contiguous with respect to `Pₙ`: `Pₙ(Aₙ) → 0` implies `Qₙ(Aₙ) → 0` for all sets `Aₙ`. -/
def Contig (P Q : ∀ n, Measure (Ω n)) : Prop :=
  ∀ A : ∀ n, Set (Ω n), Tendsto (fun n => P n (A n)) atTop (𝓝 0) → Tendsto (fun n => Q n (A n)) atTop (𝓝 0)

/-- Mutual contiguity. -/
def MutContig (P Q : ∀ n, Measure (Ω n)) : Prop := Contig P Q ∧ Contig Q P

/-- **Characteristic function of a centred weighted chi-square sum**, uniform small-weight bound: for every `ε > 0` there is
`δ > 0` such that for all `m` and weights `τ : Fin m → ℝ` with `|τₖ| ≤ δ`,
`|E exp(i ∑ τₖ(ζₖ² - 1)) - exp(-∑ τₖ²)| ≤ ε ∑ τₖ²`, `ζₖ` i.i.d. `N(0,1)`. (Each factor is `1 - τₖ² + o(τₖ²)`, since
`Var(ζ² - 1) = 2`.) This is the Lyapunov/Lindeberg step of the CLT for Gaussian quadratic forms. -/
def WeightedChiSqCharBound : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (m : ℕ) (τ : Fin m → ℝ), (∀ k, |τ k| ≤ δ) →
    ‖charFun ((Measure.pi fun _ : Fin m => gaussianReal 0 1).map (fun z => ∑ k, τ k * (z k ^ 2 - 1))) 1
      - Complex.exp (-(∑ k, τ k ^ 2 : ℝ))‖ ≤ ε * ∑ k, τ k ^ 2

end AsymptoticStats
