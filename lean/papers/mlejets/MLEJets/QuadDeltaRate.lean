import MLEJets.Part1Partials
import GaussianLean.Quadrature.DeltaRate

/-!
# `lem:quadleak`(II): the rate of `δ_Y(h)` (named input `QuadleakDeltaRate` discharged)

For a spectral measure with density `f ≤ C(1+|ω|)^{-2β}` with respect to an additive Haar measure, `2β > d`,
and cells of diameter at most `ρh` with `ρ ≥ 1` (`ρ = √d` for cubes of side `h`), there is `C_δ` with
`δ_Y(h) ≤ ∫ min(4,(ρh)²|ω|²) f ≤ C_δ h^s {1 + log(1/h)}^{1{2β-d=2}}`, `s = min(2β-d, 2)`, for all `0 < h ≤ 1/ρ`.
This is the named input `QuadleakDeltaRate` of `lem_quadleak_II`, proved from `GaussianLean.deltaRate`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace MLEJets.QuadDeltaRate

open MeasureTheory Real
open scoped ENNReal NNReal
open MLEJets.Part1Partials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- **`QuadleakDeltaRate` holds** (`lem:quadleak`(II), "splitting at `|ω| = 1/|x|` gives the bound on `δ_Y`"). -/
theorem quadleak_delta_rate (lam : Measure E) [lam.IsAddHaarMeasure] {β C ρ : ℝ}
    (hβ : (Module.finrank ℝ E : ℝ) < 2 * β) (hC : 0 ≤ C) {f : E → ℝ≥0} (hf : Measurable f)
    (hfb : ∀ ω, (f ω : ℝ) ≤ C * (1 + ‖ω‖) ^ (-(2 * β))) (hρ : 1 ≤ ρ) :
    ∃ Cδ : ℝ, ∀ h : ℝ, 0 < h → ρ * h ≤ 1 →
      QuadleakDeltaRate (lam.withDensity fun ω => (f ω : ℝ≥0∞)) ρ h Cδ
        (min (2 * β - Module.finrank ℝ E) 2)
        (if 2 * β - Module.finrank ℝ E = 2 then 1 + Real.log (1 / h) else 1) := by
  obtain ⟨K, hK⟩ := GaussianLean.deltaRate lam hβ hC hf hfb
  set s := min (2 * β - (Module.finrank ℝ E : ℝ)) 2
  refine ⟨max K 0 * ρ ^ s, fun h hh hρh => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hr : 0 < ρ * h := mul_pos hρ0 hh
  have hb := hK (ρ * h) hr hρh
  unfold QuadleakDeltaRate deltaY
  refine hb.trans ?_
  rw [Real.mul_rpow hρ0.le hh.le]
  have hl1 : 0 ≤ Real.log (1 / (ρ * h)) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
  have hll : Real.log (1 / (ρ * h)) ≤ Real.log (1 / h) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hr hh]; nlinarith
  have hℓ0 : 0 ≤ (if 2 * β - (Module.finrank ℝ E : ℝ) = 2 then 1 + Real.log (1 / (ρ * h)) else 1) := by
    split_ifs <;> linarith
  have hℓ : (if 2 * β - (Module.finrank ℝ E : ℝ) = 2 then 1 + Real.log (1 / (ρ * h)) else 1) ≤
      (if 2 * β - (Module.finrank ℝ E : ℝ) = 2 then 1 + Real.log (1 / h) else 1) := by
    split_ifs <;> linarith
  have hx0 : 0 ≤ ρ ^ s * h ^ s := by positivity
  calc K * (ρ ^ s * h ^ s) * _ ≤ max K 0 * (ρ ^ s * h ^ s) *
        (if 2 * β - (Module.finrank ℝ E : ℝ) = 2 then 1 + Real.log (1 / (ρ * h)) else 1) := by
        gcongr; exact le_max_left _ _
    _ ≤ max K 0 * (ρ ^ s * h ^ s) *
        (if 2 * β - (Module.finrank ℝ E : ℝ) = 2 then 1 + Real.log (1 / h) else 1) := by
        gcongr
    _ = _ := by ring

end MLEJets.QuadDeltaRate
