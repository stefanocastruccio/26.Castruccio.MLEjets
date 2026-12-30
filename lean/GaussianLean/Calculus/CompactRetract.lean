import Mathlib

/-!
# A smooth map into an open convex set that is the identity near a compact subset

`exists_retract_of_compact`: in a finite-dimensional real normed space, for an open convex `U` and a nonempty compact
`K ⊆ U` there are an open `W ⊇ K` and a `C^k` map `φ` with `φ = id` on `W` and `φ x ∈ U` for every `x`
(`φ x = x₀ + ρ(x)(x - x₀)`, `x₀ ∈ K`, with `ρ` a smooth `[0,1]`-valued function equal to `1` on the closed
`δ`-thickening of `K` and `0` off `U`). The compact-set version of `exists_localRetract` (which is the identity only on a
small ball around one point): it lets a family that is `C²` on `U` be extended to a globally `C²` one agreeing with it on
a neighbourhood of a whole compact parameter set `Θ ⊂ U`.

No `sorry`, no `axiom`.
-/

open Metric Set

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A smooth retraction onto an open convex set, the identity near a compact subset.** -/
theorem exists_retract_of_compact {U K : Set E} (hU : IsOpen U) (hUc : Convex ℝ U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hKne : K.Nonempty) {k : ℕ∞} :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ ∃ φ : E → E, ContDiff ℝ k φ ∧ (∀ x ∈ W, φ x = x) ∧ ∀ x, φ x ∈ U := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨x₀, hx₀⟩ := hKne
  have hd : Disjoint Uᶜ (cthickening δ K) :=
    disjoint_compl_left_iff_subset.2 hδU
  obtain ⟨ρ, hρ, hrange, hzero, hone⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := k) hU.isClosed_compl isClosed_cthickening hd
  refine ⟨thickening δ K, isOpen_thickening, self_subset_thickening hδ K,
    fun x => x₀ + ρ x • (x - x₀), ?_, fun x hx => ?_, fun x => ?_⟩
  · exact contDiff_const.add (hρ.smul (contDiff_id.sub contDiff_const))
  · have h1 : ρ x = 1 := (hone x).1 (thickening_subset_cthickening δ K hx)
    simp only [h1, one_smul, add_sub_cancel]
  · have h0 : 0 ≤ ρ x := (hrange (mem_range_self x)).1
    have h1 : ρ x ≤ 1 := (hrange (mem_range_self x)).2
    by_cases h : ρ x = 0
    · beta_reduce; simp only [h, zero_smul, add_zero]; exact hKU hx₀
    · have hxU : x ∈ U := by
        by_contra hx
        exact h ((hzero x).1 hx)
      have e : x₀ + ρ x • (x - x₀) = (1 - ρ x) • x₀ + ρ x • x := by
        rw [smul_sub, sub_smul, one_smul]; abel
      beta_reduce; rw [e]
      exact hUc (hKU hx₀) hxU (by linarith) h0 (by ring)

end GaussianLean
