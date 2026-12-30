import GaussianLean.Tapers.RateTools

/-!
# `τ_R → 0` for a taper

`tauR_taper_tendsto`: for a taper `χ` and any weight exponent `a`, `τ_R(𝓕χ, a) → 0` as `R → ∞` (rapid decay of
`𝓕χ`, `IsCTaper.decay`, and `tauR_le_rpow` with `M = 1`).
-/

namespace GaussianLean.Taper

open Filter Topology MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **`τ_R(𝓕χ, a) → 0`** as `R → ∞`, for every taper `χ` and every `a`. -/
theorem tauR_taper_tendsto {χ : V → ℝ} (hχ : IsTaper χ) (a : ℝ) :
    Tendsto (fun R => tauR (angFT (cplx χ)) a R) atTop (𝓝 0) := by
  set Nn : ℝ := ((Module.finrank ℝ V : ℝ) + a + 3) / 2
  obtain ⟨CG, -, hG⟩ := hχ.cplx.decay Nn
  obtain ⟨C, hC, hτ⟩ := tauR_le_rpow (G := angFT (cplx χ)) (CG := CG) (N := Nn) (a := a) (M := 1) zero_le_one
    (by simp only [Nn]; linarith) hG
  have hlim : Tendsto (fun R : ℝ => C * (1 + R) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => 1 + R) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    have := (tendsto_rpow_neg_atTop (y := 1) one_pos).comp h1
    simpa using this.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun R => tauR_nonneg _ _ _) ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  exact hτ R hR

end GaussianLean.Taper
