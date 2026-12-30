import Mathlib
import AsymptoticStats.RandomDesignFill

/-!
# Design (II): the cubes contained in `D`, their number `n ∼ |D|h^{-d}`

Paper: `supp/part1.tex`, the comparison before `cor:quad`: design (II) has one independent uniform point in each cube
`Q_j = h(j + [0,1)^d)` contained in `D`, `w_t = h^d`; the proof of `prop:quad` uses `n ∼ |D|h^{-d}`.

* `stratCells_53i D h = {j : cube h j ⊆ D}`; `stratCells_finite_53i`: finite for bounded `D`, `h > 0`;
* `volume_cube_53i`: `|Q_j| = h^d`; `cube_disjoint_53i`;
* **`tendsto_card_mul_53i`**: `#{j : Q_j ⊆ D}·h^d → |D̄|` as `h → 0+`, for bounded `D` with `|∂D| = 0`
  (lower bound: a point of `D` whose cube leaves `D` is within `√d h` of `∂D`, and `|(∂D)_{√d h}| → |∂D| = 0`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Metric Set
open scoped Topology ENNReal

namespace MLEJets.StratInfoR53i

open AsymptoticStats.RandomDesign

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The indices of the cubes `Q_j = h(j + [0,1)^d)` contained in `D`. -/
def stratCells_53i (D : Set E) (h : ℝ) : Set (Fin d → ℤ) := {j | cube h j ⊆ D}

/-- The corner `hj` of `Q_j`. -/
noncomputable def corner_53i (h : ℝ) (j : Fin d → ℤ) : E := WithLp.toLp 2 fun i => h * j i

lemma corner_mem_cube_53i {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) : corner_53i h j ∈ cube h j := by
  intro i
  simp only [corner_53i, PiLp.toLp_apply]
  exact ⟨le_rfl, by nlinarith⟩

lemma stratCells_finite_53i {D : Set E} (hDb : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h) :
    (stratCells_53i D h).Finite := by
  obtain ⟨R, hR⟩ := hDb.subset_closedBall (0 : E)
  set B : ℤ := ⌈|R| / h⌉
  refine (Set.finite_Icc (fun _ : Fin d => -B) (fun _ => B)).subset fun j hj => ?_
  have hx := hR (hj (corner_mem_cube_53i hh j))
  rw [mem_closedBall, dist_zero_right] at hx
  have hi : ∀ i, |h * j i| ≤ |R| := fun i => by
    have := PiLp.norm_apply_le (corner_53i h j) i
    simp only [corner_53i, PiLp.toLp_apply, Real.norm_eq_abs] at this
    exact this.trans (hx.trans (le_abs_self R))
  have hj' : ∀ i, |(j i : ℝ)| ≤ |R| / h := fun i => by
    rw [le_div_iff₀ hh, mul_comm, ← abs_of_pos hh, ← abs_mul]; exact hi i
  constructor
  · intro i
    have h1 := (abs_le.1 (hj' i)).1
    have h2 : (-(B : ℝ)) ≤ (j i : ℝ) := by
      have := Int.le_ceil (|R| / h); linarith
    exact_mod_cast h2
  · intro i
    have h1 := (abs_le.1 (hj' i)).2
    have h2 : (j i : ℝ) ≤ (B : ℝ) := h1.trans (Int.le_ceil _)
    exact_mod_cast h2

lemma cube_eq_preimage_53i (h : ℝ) (j : Fin d → ℤ) :
    cube h j = (WithLp.ofLp : E → (Fin d → ℝ)) ⁻¹' Set.pi univ fun i => Ico (h * j i) (h * (j i + 1)) := by
  ext x; simp [cube, Set.mem_pi]

lemma measurableSet_cube_53i (h : ℝ) (j : Fin d → ℤ) : MeasurableSet (cube h j) := by
  rw [cube_eq_preimage_53i]
  exact (MeasurableSet.univ_pi fun i => measurableSet_Ico).preimage (PiLp.volume_preserving_ofLp _).measurable

lemma volume_cube_53i {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) : volume (cube h j) = ENNReal.ofReal (h ^ d) := by
  rw [cube_eq_preimage_53i, (PiLp.volume_preserving_ofLp _).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp only [show ∀ i : Fin d, h * ((j i : ℝ) + 1) - h * j i = h from fun i => by ring, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hh.le]

lemma cube_disjoint_53i {h : ℝ} (hh : 0 < h) {j j' : Fin d → ℤ} (hne : j ≠ j') :
    Disjoint (cube h j) (cube h j') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply hne
  funext i
  obtain ⟨a1, a2⟩ := hx i
  obtain ⟨b1, b2⟩ := hx' i
  have e1 : (j i : ℝ) ≤ x i / h := by rw [le_div_iff₀ hh]; linarith
  have e2 : x i / h < j i + 1 := by rw [div_lt_iff₀ hh]; linarith
  have f1 : (j' i : ℝ) ≤ x i / h := by rw [le_div_iff₀ hh]; linarith
  have f2 : x i / h < j' i + 1 := by rw [div_lt_iff₀ hh]; linarith
  have g1 : j i < j' i + 1 := by exact_mod_cast e1.trans_lt f2
  have g2 : j' i < j i + 1 := by exact_mod_cast f1.trans_lt e2
  omega

/-- The union of the cubes in `D` has volume `#cells·h^d`. -/
lemma volume_iUnion_cells_53i {D : Set E} (hDb : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h) :
    volume (⋃ j ∈ stratCells_53i D h, cube h j) =
      ((stratCells_53i D h).ncard : ℝ≥0∞) * ENNReal.ofReal (h ^ d) := by
  have hfin := stratCells_finite_53i hDb hh
  have e : (⋃ j ∈ stratCells_53i D h, cube h j) = ⋃ j ∈ hfin.toFinset, cube h j := by
    simp only [Set.Finite.mem_toFinset]
  rw [e, measure_biUnion_finset (fun j _ j' _ hne => cube_disjoint_53i hh hne)
    (fun j _ => measurableSet_cube_53i h j)]
  simp only [volume_cube_53i hh, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]


/-- Every point of `D` lies in a cube contained in `D`, or within `√d h` of `∂D`. -/
lemma subset_cells_union_53i {D : Set E} {h : ℝ} (hh : 0 < h) :
    D ⊆ (⋃ j ∈ stratCells_53i D h, cube h j) ∪ cthickening (Real.sqrt d * h) (frontier D) := by
  intro x hx
  have hδ : 0 ≤ Real.sqrt d * h := by positivity
  by_cases hxi : x ∈ interior D
  · by_cases hball : closedBall x (Real.sqrt d * h) ⊆ D
    · left
      refine mem_iUnion₂.2 ⟨fun i => ⌊x i / h⌋, ?_, mem_cube_floor hh x⟩
      intro y hy
      exact hball (by rw [mem_closedBall]; exact dist_le_of_mem_cube hh hy (mem_cube_floor hh x))
    · right
      obtain ⟨y, hy, hyD⟩ := not_subset.1 hball
      set U := interior D
      have hyU : y ∈ Uᶜ := fun h' => hyD (interior_subset h')
      obtain ⟨z, hz, hzd⟩ := isOpen_interior.isClosed_compl.exists_infDist_eq_dist ⟨y, hyU⟩ x
      have hxz : dist x z ≤ Real.sqrt d * h := by
        rw [← hzd]
        exact (infDist_le_dist_of_mem hyU).trans (by rw [dist_comm]; exact mem_closedBall.1 hy)
      have hpos : 0 < dist x z := dist_pos.2 fun e => hz (e ▸ hxi)
      have hballU : ball x (dist x z) ⊆ U := by
        intro w hw
        by_contra hwU
        have h2 : dist x z ≤ dist x w := by
          rw [← hzd]; exact infDist_le_dist_of_mem (show w ∈ Uᶜ from hwU)
        have h3 := mem_ball.1 hw
        rw [dist_comm] at h3
        linarith
      have hzcl : z ∈ closure U := by
        refine closure_mono hballU ?_
        rw [closure_ball x hpos.ne']
        rw [mem_closedBall, dist_comm]
      have hzfr : z ∈ frontier D := by
        refine frontier_interior_subset ⟨hzcl, ?_⟩
        rw [interior_interior]; exact hz
      exact mem_cthickening_of_dist_le x z _ _ hzfr hxz
  · right
    exact self_subset_cthickening _ ⟨subset_closure hx, hxi⟩

/-- **`n ∼ |D|h^{-d}`**: `#{j : Q_j ⊆ D}·h^d → |D̄|` as `h → 0+` (`D` bounded, `|∂D| = 0`). -/
theorem tendsto_card_mul_53i {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0) :
    Tendsto (fun h : ℝ => ((stratCells_53i D h).ncard : ℝ) * h ^ d) (𝓝[>] 0)
      (𝓝 (volume (closure D)).toReal) := by
  set V := volume (closure D)
  have hVt : V ≠ ⊤ := hDb.closure.measure_lt_top.ne
  have hDV : volume D ≤ V := measure_mono subset_closure
  have hVD : V ≤ volume D := by
    have : closure D ⊆ D ∪ frontier D := fun x hx => by
      by_cases h' : x ∈ D
      · exact Or.inl h'
      · exact Or.inr ⟨hx, fun hi => h' (interior_subset hi)⟩
    calc V ≤ volume (D ∪ frontier D) := measure_mono this
      _ ≤ volume D + volume (frontier D) := measure_union_le _ _
      _ = volume D := by rw [hfr, add_zero]
  have hFc : IsCompact (frontier D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (hDb.closure.subset frontier_subset_closure)
  set T : ℝ → ℝ := fun h => (volume (cthickening (Real.sqrt d * h) (frontier D))).toReal
  have hT : Tendsto T (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_measure_cthickening_of_isCompact (μ := volume) hFc
    rw [hfr] at h1
    have h2 : Tendsto (fun h : ℝ => Real.sqrt d * h) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun h : ℝ => Real.sqrt d * h) (𝓝 0) (𝓝 (Real.sqrt d * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h1.comp h2)
    exact h3
  have hup : ∀ h : ℝ, 0 < h → ((stratCells_53i D h).ncard : ℝ) * h ^ d ≤ V.toReal := fun h hh => by
    have e := volume_iUnion_cells_53i hDb hh
    have hle : volume (⋃ j ∈ stratCells_53i D h, cube h j) ≤ V :=
      (measure_mono (iUnion₂_subset fun j (hj : cube h j ⊆ D) => hj)).trans hDV
    rw [e] at hle
    have := ENNReal.toReal_mono hVt hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
  have hlo : ∀ h : ℝ, 0 < h → V.toReal - T h ≤ ((stratCells_53i D h).ncard : ℝ) * h ^ d := fun h hh => by
    have e := volume_iUnion_cells_53i hDb hh
    have hle : V ≤ volume (⋃ j ∈ stratCells_53i D h, cube h j) +
        volume (cthickening (Real.sqrt d * h) (frontier D)) :=
      hVD.trans ((measure_mono (subset_cells_union_53i hh)).trans (measure_union_le _ _))
    have hA : volume (⋃ j ∈ stratCells_53i D h, cube h j) ≠ ⊤ := by
      rw [e]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    have hT' : volume (cthickening (Real.sqrt d * h) (frontier D)) ≠ ⊤ :=
      hFc.isBounded.cthickening.measure_lt_top.ne
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hT'⟩) hle
    rw [ENNReal.toReal_add hA hT', e, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at this
    simp only [T]; linarith
  have hlow : Tendsto (fun h => V.toReal - T h) (𝓝[>] 0) (𝓝 V.toReal) := by
    simpa using (tendsto_const_nhds (x := V.toReal)).sub hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (eventually_nhdsWithin_of_forall fun h hh => hlo h hh)
    (eventually_nhdsWithin_of_forall fun h hh => hup h hh)

end MLEJets.StratInfoR53i
