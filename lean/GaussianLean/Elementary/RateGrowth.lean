import Mathlib
import GaussianLean.Elementary.RateLimits

/-!
# Growth and volume helpers

* `tendsto_sub_of_exp_lower`: if `f ≥ c e^{eL}L^{-a}` and `g ≤ A + BL` (`L → ∞`, `c, e > 0`, `A, B ≥ 0`), then
  `f - g → ∞` (an exponential-type rate beats a linear one in `L`).
* `volume_image_sub_linear`: the Lebesgue measure of `{f(θ - θ₀) : θ ∈ s}` is `|det f| · vol(s)`.
-/

namespace GaussianLean

open Real Filter Topology MeasureTheory
open scoped ENNReal

/-- An exponential-type lower bound beats a linear upper bound in `L`. -/
theorem tendsto_sub_of_exp_lower {ι : Type*} {l : Filter ι} {L f g : ι → ℝ} (hL : Tendsto L l atTop)
    {A B c e a : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (he : 0 < e)
    (hf : ∀ᶠ k in l, c * exp (e * L k) * L k ^ (-a) ≤ f k) (hg : ∀ᶠ k in l, g k ≤ A + B * L k) :
    Tendsto (fun k => f k - g k) l atTop := by
  set F := fun k => c * exp (e * L k) * L k ^ (-a) with hFdef
  have hF : Tendsto F l atTop := tendsto_exp_mul_rpow_atTop hL hc he
  have hLpos : ∀ᶠ k in l, 0 < L k := hL.eventually_gt_atTop 0
  have hr : Tendsto (fun k => (A + B * L k) / F k) l (𝓝 0) := by
    refine tendsto_lin_ratio hL hA hB hc he ?_ (Eventually.of_forall fun k => le_rfl)
    filter_upwards [hLpos] with k hk
    exact div_nonneg (by positivity) (by simp only [hFdef]; positivity)
  have hr2 := hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine tendsto_atTop_mono' l ?_ (hF.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [hf, hg, hr2, hLpos] with k hfk hgk hrk hk
  have hFk : 0 < F k := by simp only [hFdef]; positivity
  have : A + B * L k ≤ F k / 2 := by
    rw [div_lt_iff₀ hFk] at hrk; linarith
  linarith

/-- The Lebesgue measure of the image of `s` under `θ ↦ f(θ - θ₀)`, `f` linear: `|det f| · vol(s)`. -/
theorem volume_image_sub_linear {q : ℕ} (f : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (θ₀ : Fin q → ℝ)
    (s : Set (Fin q → ℝ)) :
    volume ((fun θ => f (θ - θ₀)) '' s) = ENNReal.ofReal |LinearMap.det f| * volume s := by
  have himg : (fun θ => f (θ - θ₀)) '' s = f '' ((fun θ => θ + -θ₀) '' s) := by
    rw [Set.image_image]; simp [sub_eq_add_neg]
  rw [himg, Measure.addHaar_image_linearMap, Set.image_add_right, neg_neg, measure_preimage_add_right]

end GaussianLean
