import GaussianLean.Approximation.LPRIsWeights

/-!
# Weights on a maximal separated subset (`sec:tv-lpr`, "Weights on a separated subset")

* `exists_maximal_separated`: every finite family of locations has an `h`-separated subfamily `T'` (injective
  re-indexing by `Fin k`) such that every location is within distance `< h` of `T'` (maximality).
* `exists_closedBall_subset_of_compact`: `K₁` compact, `K₁ ⊆ K₂°` ⇒ `B(x,δ) ⊆ K₂` for `x ∈ K₁`, some `δ > 0`.
* `exists_isLPRWeights_sub`: if every point of `K₂` is within `h` of a location and `B(x, 4C_m h) ⊆ K₂` for
  `x ∈ K₁`, the maximal `h`-separated subfamily `T'` carries weights satisfying (W1)–(W4) (`IsLPRWeights`) with
  `C_W = lprCW d m`, `κ = lprKappa d m · h^d` (`gd-lem:lpr` on `T'`).
-/

open MeasureTheory

namespace GaussianLean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Maximal `h`-separated subfamily.** -/
theorem exists_maximal_separated {J : Type*} [Fintype J] (t : J → E) {h : ℝ} (hh : 0 < h) :
    ∃ (k : ℕ) (e : Fin k → J), Function.Injective e ∧
      (∀ i j, i ≠ j → h ≤ dist (t (e i)) (t (e j))) ∧ ∀ j, ∃ i, dist (t (e i)) (t j) < h := by
  classical
  set P : Finset J → Prop := fun T => ∀ i ∈ T, ∀ j ∈ T, i ≠ j → h ≤ dist (t i) (t j)
  set F := (Finset.univ : Finset (Finset J)).filter P
  have hF : F.Nonempty := ⟨∅, by simp [F, P]⟩
  obtain ⟨T, hT, hmax⟩ := F.exists_max_image Finset.card hF
  have hPT : P T := (Finset.mem_filter.1 hT).2
  have hcov : ∀ j, ∃ i ∈ T, dist (t i) (t j) < h := by
    intro j
    by_contra hno
    push Not at hno
    have hj : j ∉ T := fun hj => by
      have := hno j hj; rw [dist_self] at this; linarith
    have hP' : P (insert j T) := by
      intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha', dist_comm]; exact hno b hb'
      · rw [hb']; exact hno a ha'
      · exact hPT a ha' b hb' hab
    have := hmax (insert j T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP'⟩)
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  refine ⟨T.card, fun i => (T.equivFin.symm i).1, fun a b hab => ?_, fun a b hab => ?_, fun j => ?_⟩
  · exact T.equivFin.symm.injective (Subtype.ext hab)
  · refine hPT _ (T.equivFin.symm a).2 _ (T.equivFin.symm b).2 fun he => hab ?_
    exact T.equivFin.symm.injective (Subtype.ext he)
  · obtain ⟨i, hi, hd⟩ := hcov j
    exact ⟨T.equivFin ⟨i, hi⟩, by simpa using hd⟩

/-- A compact subset of the interior of `K₂` has a uniform closed-ball margin inside `K₂`. -/
theorem exists_closedBall_subset_of_compact {K₁ K₂ : Set E} (hK₁ : IsCompact K₁) (hsub : K₁ ⊆ interior K₂) :
    ∃ δ > 0, ∀ x ∈ K₁, Metric.closedBall x δ ⊆ K₂ := by
  obtain ⟨δ, hδ, hth⟩ := hK₁.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨δ / 2, by positivity, fun x hx y hy => interior_subset (hth ?_)⟩
  rw [Metric.mem_thickening_iff]
  exact ⟨x, hx, by rw [Metric.mem_closedBall] at hy; linarith⟩

/-- **`gd-lem:lpr` on a maximal separated subset `T'`** in the form (W1)–(W4). -/
theorem exists_isLPRWeights_sub {J : Type*} [Fintype J] (m : ℕ) (t : J → E) {h : ℝ} (hh : 0 < h)
    (K₁ K₂ : Set E) (hK₁ : MeasurableSet K₁) (hfill : ∀ y ∈ K₂, ∃ j, dist (t j) y ≤ h)
    (hball : ∀ x ∈ K₁, Metric.closedBall x (4 * markovConst d m * h) ⊆ K₂) :
    ∃ (k : ℕ) (e : Fin k → J) (u : Fin k → E → ℝ), Function.Injective e ∧
      (∀ i j, i ≠ j → h ≤ dist (t (e i)) (t (e j))) ∧
      Taper.IsLPRWeights (fun i => t (e i)) u K₁ h (lprCW d m) (lprKappa d m * h ^ d) m := by
  obtain ⟨k, e, he, hsep, hcov⟩ := exists_maximal_separated t hh
  refine ⟨k, e, _, he, hsep, isLPRWeights_lpr m (fun i => t (e i)) hh hsep K₁ hK₁ fun x hx y hy => ?_⟩
  obtain ⟨j, hj⟩ := hfill y (hball x hx hy)
  obtain ⟨i, hi⟩ := hcov j
  exact ⟨i, (dist_triangle _ _ _).trans (by linarith)⟩

end GaussianLean
