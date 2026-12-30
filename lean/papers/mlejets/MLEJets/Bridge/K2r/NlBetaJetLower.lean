import MLEJets.NlBetaJetLower
import MLEJets.Bridge.K2r.NlBetaLowerAsymp

/-! Generated (version 51m): the theorems of `NlBetaJetLower.lean` used by
`thm:part2`(c), restated (names `…_K2r`) with two sets, `D` (bounded, holds the locations) and `D₂` (nonempty interior,
carries the fill-distance condition), and WITHOUT distinct locations: the injectivity hypothesis is replaced by
`(hx : True)` (it was only used for the whitening of the separated LPR sub-design in `constr2_mixed_concrete(_pow)`,
whose injectivity follows from the separation). Proofs as in the originals.
The `…_K2r` theorems moved out of this module now live next to their originals in `MLEJets/NlBetaJetLower.lean`, where the
original (injective, one-set) statements are corollaries of them; this module is kept for its import position. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

end NlBetaFamily
end MLEJets.NlBeta
end
