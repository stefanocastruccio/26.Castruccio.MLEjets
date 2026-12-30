import Mathlib

/-!
# A smooth map into a neighbourhood that is the identity near a point

`exists_localRetract`: in a normed space with smooth bump functions, for an open `V ∋ x₀` there are `r > 0` and a
`C²` map `φ` with `φ = id` on `ball x₀ r` and `φ x ∈ V` for every `x` (`φ x = x₀ + ρ(x)(x - x₀)` with `ρ` a bump
equal to `1` on `ball x₀ r` and supported in a ball inside `V`). Used to extend a family that is `C²` only on a
neighbourhood of the truth to a globally `C²` one agreeing with it near the truth.

No `sorry`, no `axiom`.
-/

open Metric Set

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]

/-- **A smooth local retraction**: `φ` is `C²`, equals the identity on `ball x₀ r`, maps into the convex
neighbourhood `V` of `x₀`. -/
theorem exists_localRetract {V : Set E} {x₀ : E} (hV : V ∈ nhds x₀) (hVc : Convex ℝ V) :
    ∃ r > 0, ∃ φ : E → E, ContDiff ℝ 2 φ ∧ (∀ x ∈ ball x₀ r, φ x = x) ∧ ∀ x, φ x ∈ V := by
  obtain ⟨R, hR, hRV⟩ := Metric.mem_nhds_iff.1 hV
  let ρ : ContDiffBump x₀ := ⟨R / 2, R, by positivity, by linarith⟩
  refine ⟨R / 2, by positivity, fun x => x₀ + ρ x • (x - x₀), ?_, fun x hx => ?_, fun x => ?_⟩
  · exact contDiff_const.add ((ρ.contDiff (n := 2)).smul (contDiff_id.sub contDiff_const))
  · beta_reduce
    rw [ρ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul, add_sub_cancel]
  · beta_reduce
    by_cases h : ρ x = 0
    · rw [h, zero_smul, add_zero]; exact hRV (mem_ball_self hR)
    · have hx : x ∈ ball x₀ R := by
        have : x ∈ Function.support ρ := h
        rwa [ρ.support_eq] at this
      have h0 := ρ.nonneg (x := x)
      have h1 := ρ.le_one (x := x)
      have e : x₀ + ρ x • (x - x₀) = (1 - ρ x) • x₀ + ρ x • x := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [e]
      exact hVc (hRV (mem_ball_self hR)) (hRV hx) (by linarith) h0 (by ring)

end GaussianLean
