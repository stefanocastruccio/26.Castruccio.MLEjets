import GaussianLean.Calculus.CompactRetract

/-!
# A smooth map into an open convex set that is the identity on a convex neighbourhood of a compact convex set

`exists_thickening_retract`: in a finite-dimensional real normed space, for an open convex `U` and a nonempty compact
`K ⊆ U` there are `δ > 0` and a `C^k` map `φ` with `φ = id` on the open `δ`-thickening of `K`, `φ x ∈ U` for every
`x`, and the thickening inside `U` (`exists_retract_of_compact` applied to the closed `δ`-thickening). When `K` is
convex the thickening is an open, convex, bounded neighbourhood of `K` (`Convex.thickening`,
`Bornology.IsBounded.thickening`), the shape needed for the parameter set of an extended family.

No `sorry`, no `axiom`.
-/

open Metric Set

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A smooth retraction into an open convex set, the identity on a thickening of a compact subset.** -/
theorem exists_thickening_retract {U K : Set E} (hU : IsOpen U) (hUc : Convex ℝ U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hKne : K.Nonempty) {k : ℕ∞} :
    ∃ δ > 0, ∃ φ : E → E, ContDiff ℝ k φ ∧ (∀ x ∈ thickening δ K, φ x = x) ∧ (∀ x, φ x ∈ U) ∧
      thickening δ K ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have h2 : cthickening (δ / 2) K ⊆ U := (cthickening_mono (by linarith) K).trans hδU
  obtain ⟨W, -, hKW, φ, hφ, hid, hmem⟩ := exists_retract_of_compact hU hUc (hK.cthickening (r := δ / 2)) h2
    (hKne.mono (self_subset_cthickening K)) (k := k)
  exact ⟨δ / 2, by positivity, φ, hφ, fun x hx => hid x (hKW (thickening_subset_cthickening _ _ hx)), hmem,
    (thickening_subset_cthickening _ _).trans h2⟩

end GaussianLean
