import Mathlib
import GaussianLean.Moments.RealMoments
import AsymptoticStats.WeightedChiSquare
import AsymptoticStats.CLT.WeightedSumsArray
/-!
# CLT for weighted centred chi-square sums (paper: Lemma `lem:qf`, diagonal form)

For `ζ₁, …, ζₘ` i.i.d. `N(0,1)` and weights `τ`, `Q = ∑ᵢ τᵢ (ζᵢ² - 1)`. For a triangular array
`τ n : Fin (m n) → ℝ` with `max_i |τ n i| → 0` and `2 ∑ᵢ τ n i² → σ²`, `Qₙ ⇒ N(0, σ²)`:

* `tendstoInDistribution_weighted_chisq`: on an abstract probability space (`iIndepFun` + `HasLaw`);
* `tendstoInDistribution_weighted_chisq_pi`: on `Measure.pi (fun _ => gaussianReal 0 1)`;
* `tendstoInDistribution_weighted_chisq_pi_normalized`: `Qₙ / √(2∑τ²) ⇒ N(0,1)` when
  `max_i |τ n i| / √(∑ τ²) → 0`.

Here `σ² ≥ 0` is arbitrary (`σ² = 0` gives convergence to `0`); the paper assumes `σ² > 0`.
The law of `ζ² - 1` is `centredChiSq` (from `AsymptoticStats.WeightedChiSquare`), with mean `0` and second moment `2`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Real Topology NNReal

namespace AsymptoticStats

open GaussianLean

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **CLT for weighted centred chi-squares (abstract form).** `ζ n i` independent `N(0,1)`;
if `max_i |τ n i| → 0` and `2 ∑ᵢ τ n i² → σ²` then `∑ᵢ τ n i (ζ n i² - 1) ⇒ N(0, σ²)`. -/
theorem tendstoInDistribution_weighted_chisq (m : ℕ → ℕ) (ζ : (n : ℕ) → Fin (m n) → Ω n → ℝ)
    (hind : ∀ n, iIndepFun (ζ n) (P n)) (hlaw : ∀ n i, HasLaw (ζ n i) (gaussianReal 0 1) (P n))
    (τ : (n : ℕ) → Fin (m n) → ℝ) (hmax : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |τ n i| ≤ ε)
    {σ2 : ℝ≥0} (hsum : Tendsto (fun n => 2 * ∑ i, τ n i ^ 2) atTop (𝓝 (σ2 : ℝ)))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) P') :
    TendstoInDistribution (fun n ω => ∑ i, τ n i * (ζ n i ω ^ 2 - 1)) atTop Z P P' := by
  have hsum' : Tendsto (fun n => ∑ i, τ n i ^ 2) atTop (𝓝 ((σ2 : ℝ) / 2)) := by
    have := hsum.div_const 2
    simpa using this
  refine tendstoInDistribution_weighted_sum centredChiSq memLp_centredChiSq integral_centredChiSq
    integral_sq_centredChiSq m (fun n i ω => ζ n i ω ^ 2 - 1)
    (fun n => (hind n).comp (fun _ (x : ℝ) => x ^ 2 - 1) (fun _ => by fun_prop))
    (fun n i => ?_) τ hmax hsum' (by ring) hZ
  have h : HasLaw (fun x : ℝ => x ^ 2 - 1) centredChiSq (gaussianReal 0 1) := ⟨by fun_prop, rfl⟩
  exact h.comp (hlaw n i)

/-- **CLT for weighted centred chi-squares (product space).** With `ζ` the coordinates of
`Measure.pi (fun _ => gaussianReal 0 1)` on `Fin (m n) → ℝ`: if `max_i |τ n i| → 0` and
`2 ∑ᵢ τ n i² → σ²` then `∑ᵢ τ n i (ζᵢ² - 1) ⇒ N(0, σ²)`. -/
theorem tendstoInDistribution_weighted_chisq_pi (m : ℕ → ℕ) (τ : (n : ℕ) → Fin (m n) → ℝ)
    (hmax : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |τ n i| ≤ ε)
    {σ2 : ℝ≥0} (hsum : Tendsto (fun n => 2 * ∑ i, τ n i ^ 2) atTop (𝓝 (σ2 : ℝ)))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) P') :
    TendstoInDistribution (fun n (z : Fin (m n) → ℝ) => ∑ i, τ n i * (z i ^ 2 - 1)) atTop Z
      (fun n => Measure.pi fun _ : Fin (m n) => gaussianReal 0 1) P' :=
  tendstoInDistribution_weighted_chisq (Ω := fun n => Fin (m n) → ℝ)
    (P := fun n => Measure.pi fun _ : Fin (m n) => gaussianReal 0 1) m (fun _ i z => z i)
    (fun _ => iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id)
    (fun n i => ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin (m n) => gaussianReal 0 1) i).map_eq⟩)
    τ hmax hsum hZ

/-- **Normalized form.** If `∑ᵢ τ n i² > 0` eventually and `max_i |τ n i| / √(∑ᵢ τ n i²) → 0`, then
`(2 ∑ τ²)^{-1/2} ∑ᵢ τ n i (ζᵢ² - 1) ⇒ N(0, 1)`. -/
theorem tendstoInDistribution_weighted_chisq_pi_normalized (m : ℕ → ℕ) (τ : (n : ℕ) → Fin (m n) → ℝ)
    (hpos : ∀ᶠ n in atTop, 0 < ∑ i, τ n i ^ 2)
    (hmax : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |τ n i| ≤ ε * √(∑ j, τ n j ^ 2))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n (z : Fin (m n) → ℝ) => (√(2 * ∑ j, τ n j ^ 2))⁻¹ * ∑ i, τ n i * (z i ^ 2 - 1)) atTop Z
      (fun n => Measure.pi fun _ : Fin (m n) => gaussianReal 0 1) P' := by
  set c : ℕ → ℝ := fun n => (√(2 * ∑ j, τ n j ^ 2))⁻¹ with hc
  have hfun : (fun n (z : Fin (m n) → ℝ) => c n * ∑ i, τ n i * (z i ^ 2 - 1)) =
      fun n z => ∑ i, (c n * τ n i) * (z i ^ 2 - 1) := by
    funext n z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfun]
  refine tendstoInDistribution_weighted_chisq_pi m (fun n i => c n * τ n i) (fun ε hε => ?_) ?_
    (σ2 := 1) (by simpa using hZ)
  · filter_upwards [hpos, hmax ε hε] with n hn hτ i
    have hs : 0 < √(2 * ∑ j, τ n j ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hs2 : √(2 * ∑ j, τ n j ^ 2) = √2 * √(∑ j, τ n j ^ 2) := by
      rw [Real.sqrt_mul (by norm_num)]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs, hs2]
    have h2 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
    have hτ' := hτ i
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.sqrt_nonneg (∑ j, τ n j ^ 2)) hε.le)
    nlinarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with n hn
    have h2 : (0 : ℝ) < 2 * ∑ j, τ n j ^ 2 := by linarith
    simp only [hc, mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt h2.le]
    push_cast
    field_simp
end AsymptoticStats

/-! Old names: these results lived in namespace `GaussianLean` (modules `GaussianLean.Asymptotics.*`,
`GaussianLean.CLT.*`) until the December 2026 consolidation; the aliases below keep `open GaussianLean` callers
working (see `DEPRECATED.md`). -/
namespace GaussianLean
export AsymptoticStats (
  tendstoInDistribution_weighted_chisq tendstoInDistribution_weighted_chisq_pi
  tendstoInDistribution_weighted_chisq_pi_normalized)
/-- Old name of `AsymptoticStats.centredChiSq` (deprecated). -/
noncomputable abbrev chiSqCentred : MeasureTheory.Measure ℝ := AsymptoticStats.centredChiSq
alias memLp_chiSqCentred := AsymptoticStats.memLp_centredChiSq
alias integral_chiSqCentred := AsymptoticStats.integral_centredChiSq
alias integral_sq_chiSqCentred := AsymptoticStats.integral_sq_centredChiSq
end GaussianLean
