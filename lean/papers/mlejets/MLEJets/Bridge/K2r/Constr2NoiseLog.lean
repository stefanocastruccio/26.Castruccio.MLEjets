import MLEJets.Constr2NoiseLog

/-! Generated (version 51m): the theorems of `Constr2NoiseLog.lean` used by
`thm:part2`(c), restated (names `…_K2r`) with two sets, `D` (bounded, holds the locations) and `D₂` (nonempty interior,
carries the fill-distance condition), and WITHOUT distinct locations: the injectivity hypothesis is replaced by
`(hx : True)` (it was only used for the whitening of the separated LPR sub-design in `constr2_mixed_concrete(_pow)`,
whose injectivity follows from the separation). Proofs as in the originals.
`constr2_mixed_concrete_K2r` now lives in `MLEJets/Constr2NoiseLog.lean`, where the original (injective) statement is its corollary;
this module is kept for its import position. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace MLEJets.Part1Lower
open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.WeightedL2 GaussianLean.WaveCoords GaussianLean.ModelCoords GaussianLean.L2Compression MLEJets.TvClose
  MLEJets.QuClose MLEJets.QuCloseC
open scoped InnerProductSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

end MLEJets.Part1Lower
end
