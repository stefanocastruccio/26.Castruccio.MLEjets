import Mathlib
import GaussianLean.Densities.LoewnerBrackets

/-!
# Transfer of a band condition under a uniform perturbation

If `|x - y| ≤ ε` on a finite measure space, then for every level `a`
`∫ min{(x - a)², 1} ≥ ∫ min{(y - a)², 1} - 2ε μ(X)`, and the same for the infima over `a`
(`integral_minSq_ge_sub`, `iInf_integral_minSq_ge_sub`). With `ε ≤ (c/4) min{s², 1}/μ(X)` a lower bound
`c min{s², 1}` passes to `x` with constant `c/2` (`band_transfer`).

This is the remark after `cor:far` (MLE-jets paper, `supp/tool_far.tex`): the grid band condition at
`(ϑ, η)` follows from that at `(ϑ, η₀)` when `|log f_{ϑ,η,h} - log f_{ϑ,η₀,h}| ≤ Ch^{γ'}` on the band,
"since `|min{x²,1} - min{y²,1}| ≤ 2|x - y|` for every level `a`".
-/

open MeasureTheory

namespace GaussianLean

variable {X : Type*} [MeasurableSpace X]

lemma integrable_minSq_sub {μ : Measure X} [IsFiniteMeasure μ] {x : X → ℝ} (hx : Measurable x) (a : ℝ) :
    Integrable (fun w => min ((x w - a) ^ 2) 1) μ := by
  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact (((hx.sub_const a).pow_const 2).min measurable_const).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
    exact min_le_right _ _

/-- For every level `a`: `∫ min{(x-a)²,1} ≥ ∫ min{(y-a)²,1} - 2ε μ(X)` when `|x - y| ≤ ε`. -/
theorem integral_minSq_ge_sub {μ : Measure X} [IsFiniteMeasure μ] {x y : X → ℝ} (hx : Measurable x)
    (hy : Measurable y) {ε : ℝ} (hxy : ∀ w, |x w - y w| ≤ ε) (a : ℝ) :
    ∫ w, min ((y w - a) ^ 2) 1 ∂μ - 2 * ε * μ.real Set.univ ≤ ∫ w, min ((x w - a) ^ 2) 1 ∂μ := by
  have hix := integrable_minSq_sub (μ := μ) hx a
  have hiy := integrable_minSq_sub (μ := μ) hy a
  have hpt : ∀ w, min ((y w - a) ^ 2) 1 - 2 * ε ≤ min ((x w - a) ^ 2) 1 := by
    intro w
    have h1 := abs_min_sq_one_sub_le (y w - a) (x w - a)
    have h2 : |(y w - a) - (x w - a)| ≤ ε := by
      rw [show (y w - a) - (x w - a) = -(x w - y w) by ring, abs_neg]; exact hxy w
    have := (abs_le.mp h1).2
    linarith
  have hm : ∫ w, (min ((y w - a) ^ 2) 1 - 2 * ε) ∂μ ≤ ∫ w, min ((x w - a) ^ 2) 1 ∂μ :=
    integral_mono (hiy.sub (integrable_const (2 * ε))) hix hpt
  have he : ∫ w, (min ((y w - a) ^ 2) 1 - 2 * ε) ∂μ
      = ∫ w, min ((y w - a) ^ 2) 1 ∂μ - 2 * ε * μ.real Set.univ := by
    rw [integral_sub hiy (integrable_const _), integral_const, smul_eq_mul, mul_comm]
  linarith

/-- The same for the infima over the level `a`. -/
theorem iInf_integral_minSq_ge_sub {μ : Measure X} [IsFiniteMeasure μ] {x y : X → ℝ} (hx : Measurable x)
    (hy : Measurable y) {ε : ℝ} (hxy : ∀ w, |x w - y w| ≤ ε) :
    (⨅ a : ℝ, ∫ w, min ((y w - a) ^ 2) 1 ∂μ) - 2 * ε * μ.real Set.univ ≤
      ⨅ a : ℝ, ∫ w, min ((x w - a) ^ 2) 1 ∂μ := by
  have hbdd : BddBelow (Set.range fun a : ℝ => ∫ w, min ((y w - a) ^ 2) 1 ∂μ) :=
    ⟨0, by rintro _ ⟨a, rfl⟩; exact integral_nonneg fun w => le_min (sq_nonneg _) zero_le_one⟩
  refine le_ciInf fun a => ?_
  have h1 := ciInf_le hbdd a
  have h2 := integral_minSq_ge_sub (μ := μ) hx hy hxy a
  linarith

/-- **Band transfer.** If `inf_a ∫ min{(y-a)²,1} ≥ c·b` with `b ≥ 0` and `2εμ(X) ≤ (c/2)·b`, then
`inf_a ∫ min{(x-a)²,1} ≥ (c/2)·b` whenever `|x - y| ≤ ε`. -/
theorem band_transfer {μ : Measure X} [IsFiniteMeasure μ] {x y : X → ℝ} (hx : Measurable x)
    (hy : Measurable y) {ε c b : ℝ} (hxy : ∀ w, |x w - y w| ≤ ε)
    (hband : c * b ≤ ⨅ a : ℝ, ∫ w, min ((y w - a) ^ 2) 1 ∂μ)
    (hsmall : 2 * ε * μ.real Set.univ ≤ c / 2 * b) :
    c / 2 * b ≤ ⨅ a : ℝ, ∫ w, min ((x w - a) ^ 2) 1 ∂μ := by
  have := iInf_integral_minSq_ge_sub (μ := μ) hx hy hxy
  linarith

end GaussianLean
