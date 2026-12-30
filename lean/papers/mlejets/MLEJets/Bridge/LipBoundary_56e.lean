import Mathlib

/-!
# Sets with a Lipschitz boundary: the volume of the tube around the boundary

* `LipBoundary_56e D`: every boundary point has a ball in which `D` is, up to its boundary, the epigraph of a Lipschitz
  function in some orthonormal coordinate system;
* `tube_volume_56e`: for a bounded such `D`, the `w`-neighbourhood of `∂D` has volume at most `C w`, `0 < w ≤ 4`;
* `volume_frontier_56e`: `|∂D| = 0`; `volume_outer_56e`, `volume_inner_56e`: the volumes of the outer and inner
  `w`-neighbourhoods of `D` differ from `|D̄|` by at most `C w`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- **Lipschitz boundary**: near every `x ∈ ∂D` there are a unit vector `e` and a Lipschitz function `φ` of the
coordinates orthogonal to `e` (`φ(y + se) = φ(y)`) such that, in a ball around `x`, the points with `⟨e,y⟩ > φ(y)` are
interior to `D` and those with `⟨e,y⟩ < φ(y)` lie outside the closure of `D`. -/
def LipBoundary_56e (D : Set V) : Prop :=
  ∀ x ∈ frontier D, ∃ (e : V) (r L : ℝ) (φ : V → ℝ), ‖e‖ = 1 ∧ 0 < r ∧ (∀ y z, |φ y - φ z| ≤ L * ‖y - z‖) ∧
    (∀ (y : V) (s : ℝ), φ (y + s • e) = φ y) ∧
    ∀ y ∈ ball x r, (φ y < ⟪e, y⟫_ℝ → y ∈ interior D) ∧ (⟪e, y⟫_ℝ < φ y → y ∉ closure D)

/-- **Slabs**: if `g(y + se) = g(y) + s` for a unit vector `e`, then `{y ∈ B(x,ρ) : |g(y)| ≤ t}` has volume at most
`C t`, `0 < t ≤ T`. -/
theorem slab_volume_56e {e : V} (he : ‖e‖ = 1) {g : V → ℝ} (hg : ∀ (y : V) (s : ℝ), g (y + s • e) = g y + s)
    (hgc : Continuous g) (x : V) (ρ T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ T → volume {y ∈ ball x ρ | |g y| ≤ t} ≤ ENNReal.ofReal (C * t) := by
  set B := ball x (ρ + 3 * (1 + T)) with hB
  have hBf : volume B ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨(volume B).toReal, ENNReal.toReal_nonneg, fun t ht htT => ?_⟩
  set A : Set V := {y ∈ ball x ρ | |g y| ≤ t} with hA
  have hAm : MeasurableSet A := measurableSet_ball.inter (measurableSet_le hgc.abs.measurable measurable_const)
  set N : ℕ := ⌊1 / t⌋₊ + 1
  have hN : 1 / t ≤ N := (Nat.lt_floor_add_one _).le.trans (by push_cast [N]; exact le_rfl)
  have hN2 : ((N : ℝ) - 1) * t ≤ 1 := by
    have : ((⌊1 / t⌋₊ : ℕ) : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
    push_cast [N]
    rw [add_sub_cancel_right]
    calc _ ≤ 1 / t * t := mul_le_mul_of_nonneg_right this ht.le
      _ = 1 := by field_simp
  set S : Fin N → Set V := fun k => (fun y => y + (-(3 * t * k)) • e) ⁻¹' A
  have hSm : ∀ k, MeasurableSet (S k) := fun k => hAm.preimage (measurable_id.add_const _)
  have hSv : ∀ k, volume (S k) = volume A := fun k => measure_preimage_add_right volume _ A
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro y hy hy'
    have h1 := abs_le.1 hy.2
    have h2 := abs_le.1 hy'.2
    rw [hg] at h1 h2
    have hne : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    · have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hsub : (⋃ k, S k) ⊆ B := by
    refine iUnion_subset fun k y hy => ?_
    have h1 : dist (y + (-(3 * t * k)) • e) x < ρ := hy.1
    have hk : ((k : ℕ) : ℝ) ≤ N - 1 := by
      have : (k : ℕ) + 1 ≤ N := k.2
      have : (((k : ℕ) : ℝ)) + 1 ≤ N := by exact_mod_cast this
      linarith
    have h2 : ‖(3 * t * (k : ℕ)) • e‖ ≤ 3 := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith
    rw [hB, mem_ball, dist_eq_norm]
    rw [dist_eq_norm] at h1
    have e1 : y - x = (y + (-(3 * t * (k : ℕ))) • e - x) + (3 * t * (k : ℕ)) • e := by
      rw [neg_smul]; abel
    rw [e1]
    refine (norm_add_le _ _).trans_lt ?_
    have : 0 < T := ht.trans_le htT
    linarith
  have hsum : (N : ℝ≥0∞) * volume A ≤ volume B := by
    calc (N : ℝ≥0∞) * volume A = ∑ k : Fin N, volume (S k) := by simp [hSv]
      _ = volume (⋃ k, S k) := by rw [measure_iUnion hdisj hSm, tsum_fintype]
      _ ≤ volume B := measure_mono hsub
  have hAf : volume A ≠ ⊤ := ((measure_mono (show A ⊆ ball x ρ from fun y hy => hy.1)).trans_lt measure_ball_lt_top).ne
  rw [← ENNReal.ofReal_toReal hAf]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (N : ℝ) * (volume A).toReal ≤ (volume B).toReal := by
    have := ENNReal.toReal_mono hBf hsum
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  have h2 : 1 / t * (volume A).toReal ≤ (volume B).toReal :=
    (mul_le_mul_of_nonneg_right hN ENNReal.toReal_nonneg).trans h1
  rw [one_div, inv_mul_le_iff₀ ht] at h2
  linarith

/-- **Volume of the tube around a Lipschitz boundary.** -/
theorem tube_volume_56e {D : Set V} (hD : Bornology.IsBounded D) (hL : LipBoundary_56e D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, 0 < w → w ≤ 4 → volume {x | ∃ y ∈ frontier D, dist x y ≤ w} ≤ ENNReal.ofReal (C * w) := by
  have hK : IsCompact (frontier D) := hD.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hloc : ∀ x ∈ frontier D, ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ w, 0 < w → w ≤ 4 →
      volume {z | ∃ y ∈ frontier D ∩ ball x r, dist z y ≤ w} ≤ ENNReal.ofReal (C * w) := by
    intro x hx
    obtain ⟨e, r, L, φ, he, hr, hφ, hinv, hloc⟩ := hL x hx
    have hL0 : 0 ≤ L := by
      have h := hφ e 0
      rw [sub_zero, he, mul_one] at h
      exact (abs_nonneg _).trans h
    set g : V → ℝ := fun y => ⟪e, y⟫_ℝ - φ y with hgdef
    have hφc : Continuous φ := by
      refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL0⟩) fun y z => ?_).continuous
      rw [Real.dist_eq, dist_eq_norm]; exact hφ y z
    have hgc : Continuous g := (continuous_const.inner continuous_id).sub hφc
    have hgs : ∀ (y : V) (s : ℝ), g (y + s • e) = g y + s := by
      intro y s
      simp only [hgdef, hinv, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
      ring
    have hg0 : ∀ y ∈ frontier D ∩ ball x r, g y = 0 := by
      rintro y ⟨hy, hyb⟩
      have h := hloc y hyb
      rcases lt_trichotomy (φ y) ⟪e, y⟫_ℝ with h1 | h1 | h1
      · exact absurd (h.1 h1) hy.2
      · simp [hgdef, h1]
      · exact absurd (frontier_subset_closure hy) (h.2 h1)
    have hglip : ∀ y z, |g y - g z| ≤ (1 + L) * ‖y - z‖ := by
      intro y z
      have e1 : g y - g z = ⟪e, y - z⟫_ℝ - (φ y - φ z) := by simp only [hgdef, inner_sub_right]; ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      have h1 := abs_real_inner_le_norm e (y - z)
      rw [he, one_mul] at h1
      linarith [hφ y z]
    obtain ⟨C, hC, hCt⟩ := slab_volume_56e he hgs hgc x (r + 5) ((1 + L) * 4)
    refine ⟨r, hr, C * (1 + L), by positivity, fun w hw hw2 => ?_⟩
    refine (measure_mono ?_).trans ((hCt ((1 + L) * w) (by positivity) (by gcongr)).trans (by rw [mul_assoc]))
    rintro z ⟨y, hy, hzy⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball]
      have := mem_ball.1 hy.2
      linarith [dist_triangle z y x]
    · have h1 := hglip z y
      rw [hg0 y hy, sub_zero, ← dist_eq_norm] at h1
      exact h1.trans (by gcongr)
  choose! r hr C hC hCw using hloc
  obtain ⟨t, htK, htc⟩ := hK.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds x (hr x hx)
  refine ⟨∑ x ∈ t, C x, Finset.sum_nonneg fun x hx => hC x (htK x hx), fun w hw hw2 => ?_⟩
  calc volume {z | ∃ y ∈ frontier D, dist z y ≤ w}
      ≤ volume (⋃ x ∈ t, {z | ∃ y ∈ frontier D ∩ ball x (r x), dist z y ≤ w}) := by
        refine measure_mono ?_
        rintro z ⟨y, hy, hzy⟩
        obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (htc hy)
        exact mem_iUnion₂.2 ⟨x, hx, y, ⟨hy, hyx⟩, hzy⟩
    _ ≤ ∑ x ∈ t, volume {z | ∃ y ∈ frontier D ∩ ball x (r x), dist z y ≤ w} := measure_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ t, ENNReal.ofReal (C x * w) := Finset.sum_le_sum fun x hx => hCw x (htK x hx) w hw hw2
    _ = ENNReal.ofReal ((∑ x ∈ t, C x) * w) := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun x hx => mul_nonneg (hC x (htK x hx)) hw.le]

/-- `|∂D| = 0`. -/
theorem volume_frontier_56e {D : Set V} (hD : Bornology.IsBounded D) (hL : LipBoundary_56e D) :
    volume (frontier D) = 0 := by
  obtain ⟨C, hC, h⟩ := tube_volume_56e hD hL
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (C * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    rw [mul_zero] at this
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp this
    rw [ENNReal.ofReal_zero] at h2
    exact h2
  refine le_antisymm (ge_of_tendsto' h1 fun n => ?_) zero_le
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  refine (measure_mono (show frontier D ⊆ {x | ∃ y ∈ frontier D, dist x y ≤ 1 / ((n : ℝ) + 1)} from
    fun x hx => ⟨x, hx, by rw [dist_self]; exact hn.le⟩)).trans (h _ hn ?_)
  rw [div_le_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A segment from `D` to its complement meets `∂D`. -/
lemma exists_frontier_56e {D : Set V} {x y : V} (hx : x ∈ D) (hy : y ∉ D) :
    ∃ z ∈ frontier D, dist x z ≤ dist x y ∧ dist y z ≤ dist x y := by
  have hc : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  have h : (segment ℝ x y ∩ frontier D).Nonempty := by
    by_contra hne
    have hsub : segment ℝ x y ⊆ interior D ∪ (closure D)ᶜ := fun z hz => by
      by_contra hz'
      rw [mem_union, not_or, notMem_compl_iff] at hz'
      exact hne ⟨z, hz, hz'.2, hz'.1⟩
    have h1 := hc (interior D) (closure D)ᶜ isOpen_interior isClosed_closure.isOpen_compl hsub
      ⟨x, left_mem_segment ℝ x y, ?_⟩ ⟨y, right_mem_segment ℝ x y, ?_⟩
    · obtain ⟨z, -, hz1, hz2⟩ := h1
      exact hz2 (interior_subset_closure hz1)
    · rcases hsub (left_mem_segment ℝ x y) with h | h
      · exact h
      · exact absurd (subset_closure hx) h
    · rcases hsub (right_mem_segment ℝ x y) with h | h
      · exact absurd (interior_subset h) hy
      · exact h
  obtain ⟨z, hz, hzf⟩ := h
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have e1 : x - (a • x + b • y) = b • (x - y) := by
    have : a = 1 - b := by linarith
    rw [this]; module
  have e2 : y - (a • x + b • y) = a • (y - x) := by
    have : b = 1 - a := by linarith
    rw [this]; module
  refine ⟨_, hzf, ?_, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · rw [dist_eq_norm, dist_eq_norm, e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, norm_sub_rev y x]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- The `w`-neighbourhood of `D` has volume at most `|D̄| + C w`. -/
theorem volume_outer_56e {D : Set V} (hD : Bornology.IsBounded D) (hL : LipBoundary_56e D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, 0 < w → w ≤ 4 →
      volume (thickening w D) ≤ ENNReal.ofReal ((volume (closure D)).toReal + C * w) := by
  obtain ⟨C, hC, h⟩ := tube_volume_56e hD hL
  refine ⟨C, hC, fun w hw hw2 => ?_⟩
  have hsub : thickening w D ⊆ closure D ∪ {x | ∃ y ∈ frontier D, dist x y ≤ w} := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inl (subset_closure hxD)
    · obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx
      obtain ⟨z, hz, -, h2⟩ := exists_frontier_56e hy hxD
      exact Or.inr ⟨z, hz, h2.trans (by rw [dist_comm]; exact hxy.le)⟩
  calc volume (thickening w D) ≤ volume (closure D) + volume {x | ∃ y ∈ frontier D, dist x y ≤ w} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (volume (closure D)).toReal + ENNReal.ofReal (C * w) :=
        add_le_add (by rw [ENNReal.ofReal_toReal hD.isCompact_closure.measure_lt_top.ne]) (h w hw hw2)
    _ = _ := (ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)).symm

/-- The points of `D` whose closed `w`-ball lies in `D` have volume at least `|D̄| - C w`. -/
theorem volume_inner_56e {D : Set V} (hD : Bornology.IsBounded D) (hL : LipBoundary_56e D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, 0 < w → w ≤ 4 →
      ENNReal.ofReal ((volume (closure D)).toReal - C * w) ≤ volume {x | closedBall x w ⊆ D} := by
  obtain ⟨C, hC, h⟩ := tube_volume_56e hD hL
  refine ⟨C, hC, fun w hw hw2 => ?_⟩
  have hsub : closure D ⊆ {x | closedBall x w ⊆ D} ∪ {x | ∃ y ∈ frontier D, dist x y ≤ w} := by
    intro x hx
    by_cases hxf : x ∈ frontier D
    · exact Or.inr ⟨x, hxf, by rw [dist_self]; exact hw.le⟩
    have hxi : x ∈ interior D := by by_contra h'; exact hxf ⟨hx, h'⟩
    by_cases hb : closedBall x w ⊆ D
    · exact Or.inl hb
    · obtain ⟨y, hy, hyD⟩ := not_subset.1 hb
      obtain ⟨z, hz, h1, -⟩ := exists_frontier_56e (interior_subset hxi) hyD
      exact Or.inr ⟨z, hz, h1.trans (by rw [dist_comm]; exact hy)⟩
  have hf := hD.isCompact_closure.measure_lt_top (μ := (volume : Measure V))
  have h1 : volume (closure D) ≤ volume {x | closedBall x w ⊆ D} + ENNReal.ofReal (C * w) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl (h w hw hw2)))
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_toReal hf.ne]
  exact tsub_le_iff_right.2 h1

end MLEJets.Bridge
