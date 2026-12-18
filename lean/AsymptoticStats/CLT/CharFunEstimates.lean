import Mathlib
import AsymptoticStats.WeightedChiSquare

/-!
# Characteristic-function estimates for the CLT of weighted sums (paper: Lemma `lem:qf`)

Analytic ingredients of the triangular-array central limit theorem used for Gaussian quadratic forms:

* `norm_prod_sub_prod_le`: `‖∏ aᵢ - ∏ bᵢ‖ ≤ ∑ ‖aᵢ - bᵢ‖` when all `‖aᵢ‖, ‖bᵢ‖ ≤ 1`;
* `charFun_sub_taylor_small`: for a probability measure `ν` on `ℝ` with mean `0` and second moment `v`,
  `‖charFun ν u - (1 - v u² / 2)‖ ≤ ε u²` for all `|u| ≤ δ` (uniform second-order Taylor bound);
* `norm_cexp_neg_sub_le`: `‖exp(-w) - (1 - w)‖ ≤ w²` for real `0 ≤ w ≤ 1`.
-/

open MeasureTheory ProbabilityTheory Complex Filter Asymptotics
open scoped Real Topology

namespace AsymptoticStats

/-- Telescoping bound for products of complex numbers in the closed unit disc (same statement as
`norm_prod_sub_prod_le_sum` in `AsymptoticStats.WeightedChiSquare`). -/
alias norm_prod_sub_prod_le := norm_prod_sub_prod_le_sum

/-- `‖exp(-w) - (1 - w)‖ ≤ w²` for real `w` with `|w| ≤ 1`. -/
theorem norm_cexp_neg_sub_le {w : ℝ} (hw : |w| ≤ 1) :
    ‖cexp (-(w : ℂ)) - (1 - w)‖ ≤ w ^ 2 := by
  have h := Real.norm_exp_sub_one_sub_id_le (x := -w) (by simpa using hw)
  have : cexp (-(w : ℂ)) - (1 - w) = ((Real.exp (-w) - 1 - (-w) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_real]
  simpa using h

/-- **Uniform second-order Taylor bound for characteristic functions.** If `ν` is a probability
measure on `ℝ` with finite second moment, mean `0` and `∫ x² dν = v`, then for every `ε > 0` there is
`δ > 0` with `‖charFun ν u - (1 - v u²/2)‖ ≤ ε u²` whenever `|u| ≤ δ`. -/
theorem charFun_sub_taylor_small (ν : Measure ℝ) [IsProbabilityMeasure ν] (h2 : MemLp id 2 ν)
    (h0 : ∫ x, x ∂ν = 0) {v : ℝ} (hv : ∫ x, x ^ 2 ∂ν = v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : ℝ, |u| ≤ δ → ‖charFun ν u - (1 - v * u ^ 2 / 2)‖ ≤ ε * u ^ 2 := by
  have hL := charFun_sub_quadratic_isLittleO h2 h0 hv
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hL.def hε)
  refine ⟨δ / 2, by positivity, fun u hu => ?_⟩
  have h := hball (y := u) (by rw [Real.dist_eq, sub_zero]; linarith)
  simpa [Real.norm_eq_abs, abs_pow, sq_abs] using h

end AsymptoticStats

/-! Old names: these results lived in namespace `GaussianLean` (modules `GaussianLean.Asymptotics.*`,
`GaussianLean.CLT.*`) until the December 2026 consolidation; the aliases below keep `open GaussianLean` callers
working (see `DEPRECATED.md`). -/
namespace GaussianLean
export AsymptoticStats (
  norm_cexp_neg_sub_le charFun_sub_taylor_small norm_prod_sub_prod_le)
end GaussianLean
