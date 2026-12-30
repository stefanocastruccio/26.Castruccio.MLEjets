import Mathlib
import GaussianLean.SamplePaths.MeanSquare
/-!
# The Kolmogorov moment condition for the Gaussian field (sample-path layer, part 8)

Mathlib defines the hypothesis of the Kolmogorov–Chentsov theorem (`ProbabilityTheory.IsKolmogorovProcess`:
`∫⁻ edist(X s, X t)^p dP ≤ M edist(s, t)^q`), but does **not** (yet) contain the Kolmogorov–Chentsov theorem
itself (existence of a continuous, indeed locally Hölder, modification when `q > dim`).

Here we prove that the coordinate process of `gaussianField μ` satisfies this hypothesis for **every** `p > 0`
as soon as the incremental variance is Hölder:

`2 (K(0) - K(x)) ≤ C ‖x‖^α` for all `x`  ⟹  `E|Y(s) - Y(t)|^p ≤ c_p C^{p/2} ‖s - t‖^{p α / 2}`,

with `c_p = E|Z|^p`, `Z ~ N(0,1)` (`gaussAbsMoment p`). Choosing `p > 2d/α` gives `q = pα/2 > d`, the
hypothesis of the Kolmogorov–Chentsov theorem on `ℝ^d` (`isKolmogorovProcess_gaussianField`).

* `map_sub_eval_gaussianField`: `Y(s) - Y(t) ~ N(0, 2(K(0) - K(s - t)))`;
* `lintegral_enorm_rpow_gaussianReal`: `E|X|^p = σ^p c_p` for `X ~ N(0, σ²)`;
* `lintegral_edist_rpow_eval_le`, `isKolmogorovProcess_gaussianField`.

Since a bound for `‖x‖ ≤ 1` extends to all `x` (with `C' = max C (4 K(0))`, as `K` is bounded), assuming the
bound for all `x` is no loss of generality.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GaussianLean

/-- The absolute moment `c_p = E|Z|^p` of a standard normal variable. -/
noncomputable def gaussAbsMoment (p : ℝ) : ℝ≥0∞ := ∫⁻ z, ‖z‖ₑ ^ p ∂(gaussianReal 0 1)

lemma gaussAbsMoment_lt_top {p : ℝ} (hp : 0 < p) : gaussAbsMoment p < ∞ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) p.toNNReal).eLpNorm_lt_top
  have h2 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hp) ENNReal.coe_ne_top h
  simpa [gaussAbsMoment, Real.coe_toNNReal _ hp.le] using h2

lemma gaussianReal_eq_map_sqrt (v : ℝ≥0) :
    gaussianReal 0 v = (gaussianReal 0 1).map (fun z => Real.sqrt v * z) := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp

/-- `E|X|^p = σ^p E|Z|^p` for `X ~ N(0, σ²)`. -/
theorem lintegral_enorm_rpow_gaussianReal (v : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ x, ‖x‖ₑ ^ p ∂(gaussianReal 0 v) = ENNReal.ofReal (Real.sqrt v) ^ p * gaussAbsMoment p := by
  rw [gaussianReal_eq_map_sqrt, lintegral_map (by fun_prop) (by fun_prop), gaussAbsMoment,
    ← lintegral_const_mul _ (by fun_prop)]
  congr 1; ext z
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp, Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-- `Y(s) - Y(t) ~ N(0, 2 (K(0) - K(s - t)))`. -/
theorem map_sub_eval_gaussianField (s t : E) :
    (gaussianField μ).map (fun ω => ω s - ω t) =
      gaussianReal 0 (2 * (spectralCov μ 0 - spectralCov μ (s - t))).toNNReal := by
  have hmem : fieldL2 μ s - fieldL2 μ t ∈ gaussianSpace μ Set.univ :=
    Submodule.sub_mem _ (fieldL2_mem_gaussianSpace μ (Set.mem_univ s))
      (fieldL2_mem_gaussianSpace μ (Set.mem_univ t))
  have h := isCenteredGaussianL2_of_mem_gaussianSpace μ hmem
  unfold IsCenteredGaussianL2 at h
  rw [norm_fieldL2_sub_sq] at h
  rw [← h]
  refine Measure.map_congr ?_
  filter_upwards [Lp.coeFn_sub (fieldL2 μ s) (fieldL2 μ t), fieldL2_ae μ s, fieldL2_ae μ t]
    with ω h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

/-- **Gaussian moment bound**: `E|Y(s) - Y(t)|^p = c_p (2 (K(0) - K(s - t)))^{p/2}`. -/
theorem lintegral_edist_rpow_eval (s t : E) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ ω, edist (ω s) (ω t) ^ p ∂(gaussianField μ) =
      ENNReal.ofReal (Real.sqrt (2 * (spectralCov μ 0 - spectralCov μ (s - t)))) ^ p * gaussAbsMoment p := by
  have hm : Measurable fun ω : E → ℝ => ω s - ω t := by fun_prop
  have h1 : ∫⁻ ω, edist (ω s) (ω t) ^ p ∂(gaussianField μ) =
      ∫⁻ x, ‖x‖ₑ ^ p ∂((gaussianField μ).map (fun ω => ω s - ω t)) := by
    rw [lintegral_map (by fun_prop) hm]
    simp only [edist_dist, Real.dist_eq, Real.eNorm_eq_ofReal_abs]
  rw [h1, map_sub_eval_gaussianField, lintegral_enorm_rpow_gaussianReal _ hp]
  have := abs_spectralCov_le μ (s - t)
  rw [Real.coe_toNNReal (2 * (spectralCov μ 0 - spectralCov μ (s - t)))
    (by linarith [le_abs_self (spectralCov μ (s - t))])]

/-- **The Kolmogorov condition**: if `2 (K(0) - K(x)) ≤ C ‖x‖^α`, then
`E|Y(s) - Y(t)|^p ≤ c_p C^{p/2} ‖s - t‖^{p α / 2}`. -/
theorem lintegral_edist_rpow_eval_le {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hK : ∀ x, 2 * (spectralCov μ 0 - spectralCov μ x) ≤ C * ‖x‖ ^ α) {p : ℝ} (hp : 0 ≤ p) (s t : E) :
    ∫⁻ ω, edist (ω s) (ω t) ^ p ∂(gaussianField μ) ≤
      gaussAbsMoment p * ENNReal.ofReal (Real.sqrt C ^ p) * edist s t ^ (p * α / 2) := by
  rw [lintegral_edist_rpow_eval μ s t hp, mul_comm _ (gaussAbsMoment p), mul_assoc]
  gcongr
  have hx : 0 ≤ ‖s - t‖ := norm_nonneg _
  have hsq : Real.sqrt (2 * (spectralCov μ 0 - spectralCov μ (s - t))) ≤
      Real.sqrt C * ‖s - t‖ ^ (α / 2) := by
    calc Real.sqrt (2 * (spectralCov μ 0 - spectralCov μ (s - t))) ≤ Real.sqrt (C * ‖s - t‖ ^ α) :=
          Real.sqrt_le_sqrt (hK _)
      _ = Real.sqrt C * ‖s - t‖ ^ (α / 2) := by
          rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
          ring_nf
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp,
    ENNReal.ofReal_rpow_of_nonneg hx (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.sqrt (2 * (spectralCov μ 0 - spectralCov μ (s - t))) ^ p
      ≤ (Real.sqrt C * ‖s - t‖ ^ (α / 2)) ^ p := Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq hp
    _ = Real.sqrt C ^ p * ‖s - t‖ ^ (p * α / 2) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), ← Real.rpow_mul hx]
        ring_nf

/-- **The Gaussian field is a Kolmogorov process**: under `2 (K(0) - K(x)) ≤ C ‖x‖^α` (`α > 0`), for every
`p > 0` the coordinate process satisfies `IsKolmogorovProcess` with exponents `p`, `q = p α / 2` and constant
`M = c_p C^{p/2}`. With `p > 2 d / α` this is the hypothesis of the Kolmogorov–Chentsov theorem on `ℝ^d`. -/
theorem isKolmogorovProcess_gaussianField {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hK : ∀ x, 2 * (spectralCov μ 0 - spectralCov μ x) ≤ C * ‖x‖ ^ α) {p : ℝ} (hp : 0 < p) :
    IsKolmogorovProcess (fun t (ω : E → ℝ) => ω t) (gaussianField μ) p (p * α / 2)
      ((gaussAbsMoment p).toNNReal * (Real.sqrt C ^ p).toNNReal) := by
  refine IsKolmogorovProcess.mk_of_secondCountableTopology (fun t => measurable_pi_apply t)
    (fun s t => ?_) hp (by positivity)
  refine (lintegral_edist_rpow_eval_le μ hC hα.le hK hp.le s t).trans (le_of_eq ?_)
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (gaussAbsMoment_lt_top hp).ne, ENNReal.ofReal]

end GaussianLean
