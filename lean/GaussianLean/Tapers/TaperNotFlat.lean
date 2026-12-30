import GaussianLean.Lattice.RiemannCells

/-!
# A continuous compactly supported taper is never flat on its domain

For `d ≥ 1`, `χ : ℝ^d → ℝ` continuous with compact support, `χ(0) ≠ 0` and `tsupport χ ⊆ D`: `χ²` is not a.e.
constant on `D`. (`χ²` is continuous on the connected `ℝ^d`, equals `c = χ(0)² > 0` at `0` and `0` outside the
compact support, so it takes the value `c/2`; the open sets `{χ² > 3c/4}` and `{c/4 < χ² < 3c/4}` are nonempty,
lie in `{χ ≠ 0} ⊆ D`, and have positive measure, so a constant `k` would have to be both `> 3c/4` and `< 3c/4`.)

* **`not_ae_sq_eq_const`**.

General. No `sorry`, no `axiom`.
-/

open MeasureTheory Filter Set

namespace GaussianLean

variable {d : ℕ}

/-- A nonempty open subset of `D` on which `P` fails is incompatible with `P` a.e. on `D`. -/
lemma exists_of_ae_restrict_open {D V : Set (Freq d)} {P : Freq d → Prop} (hV : IsOpen V) (hVne : V.Nonempty)
    (hVD : V ⊆ D) (h : ∀ᵐ x ∂(volume.restrict D), P x) : ∃ x ∈ V, P x := by
  have hV' : ∀ᵐ x ∂(volume.restrict V), P x := ae_restrict_of_ae_restrict_of_subset hVD h
  have hpos : volume V ≠ 0 := (hV.measure_pos volume hVne).ne'
  have hne : (volume.restrict V) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact hpos
  have : (ae (volume.restrict V)).NeBot := ae_neBot.2 hne
  obtain ⟨x, hP, hx⟩ := (hV'.and (ae_restrict_mem hV.measurableSet)).exists
  exact ⟨x, hx, hP⟩

/-- **A taper is never flat**: `χ²` is not a.e. constant on `D`. -/
theorem not_ae_sq_eq_const (hd : 0 < d) {χ : Freq d → ℝ} (hc : Continuous χ) (hcs : HasCompactSupport χ)
    {D : Set (Freq d)} (hχD : tsupport χ ⊆ D) (hχ0 : χ 0 ≠ 0) (k : ℝ) :
    ¬ ∀ᵐ x ∂(volume.restrict D), χ x ^ 2 = k := by
  intro h
  have := nontrivial_freq' hd
  set c := χ 0 ^ 2
  have hc0 : 0 < c := by positivity
  -- a zero of `χ`
  obtain ⟨y, hy⟩ : ∃ y, y ∉ tsupport χ := by
    by_contra hall; push Not at hall
    exact hcs.isCompact.ne_univ (eq_univ_of_forall hall)
  have hy0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
  have hsq : Continuous fun x => χ x ^ 2 := hc.pow 2
  -- `χ²` takes the value `c/2`
  obtain ⟨x0, hx0⟩ : ∃ x0, χ x0 ^ 2 = c / 2 := by
    have := intermediate_value_univ y 0 hsq (show c / 2 ∈ Icc (χ y ^ 2) (χ 0 ^ 2) by
      rw [hy0]; constructor <;> simp only [c] <;> nlinarith)
    exact this
  have hsub : ∀ x, 0 < χ x ^ 2 → x ∈ D := fun x hx =>
    hχD (subset_tsupport _ (fun h0 => by rw [h0] at hx; simp at hx))
  -- the two open sets
  obtain ⟨x1, hx1, hk1⟩ := exists_of_ae_restrict_open (P := fun x => χ x ^ 2 = k)
    (V := {x | 3 * c / 4 < χ x ^ 2}) (isOpen_lt continuous_const hsq) ⟨0, by simp only [mem_ofPred_eq]; linarith⟩
    (fun x hx => hsub x (by simp only [mem_ofPred_eq] at hx; linarith)) h
  obtain ⟨x2, hx2, hk2⟩ := exists_of_ae_restrict_open (P := fun x => χ x ^ 2 = k)
    (V := {x | c / 4 < χ x ^ 2} ∩ {x | χ x ^ 2 < 3 * c / 4})
    ((isOpen_lt continuous_const hsq).inter (isOpen_lt hsq continuous_const))
    ⟨x0, by simp only [mem_inter_iff, mem_ofPred_eq, hx0]; constructor <;> linarith⟩
    (fun x hx => hsub x (by simp only [mem_inter_iff, mem_ofPred_eq] at hx; linarith [hx.1])) h
  simp only [mem_ofPred_eq, mem_inter_iff] at hx1 hx2 hk1 hk2
  linarith [hx2.2]

end GaussianLean
