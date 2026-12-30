import MLEJets.Bridge.P1CorVerifyPeriodicCard

/-!
# the number of points of a periodic design, `n ∼ |D|h^{-d}`

Paper: `supp/part1.tex`, Section `sec:gdperiodic` ("`T_h = {h(x_r+λ)} ∩ D`, `n ∼ |D|h^{-d}`").

* **`pattern_count_56n`**: for a pattern with `|det B| = p` points per cell and a bounded `D` with `|∂D| = 0`,
  `nh^d → |D|` as `h → 0`. The boxes `h(x_r + B(l+[0,1)^d))` of the points tile the space for each `r`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false

set_option linter.deprecated false

open MeasureTheory Filter Metric Set Matrix GaussianLean
open scoped Topology ENNReal

namespace MLEJets.Periodic

variable {d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A point of `interior D` with a point outside it at distance at most `δ` is within `δ` of `∂D`. -/
lemma mem_cthickening_frontier_56n {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {D : Set V} {x y : V} {δ : ℝ}
    (hx : x ∈ interior D) (hy : y ∉ interior D) (hxy : dist y x ≤ δ) : x ∈ cthickening δ (frontier D) := by
  have hs : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  obtain ⟨z, hz, hzf⟩ : (segment ℝ x y ∩ frontier (interior D)).Nonempty := by
    by_contra hne
    have hav : ∀ z ∈ segment ℝ x y, z ∉ frontier (interior D) := fun z hz hzf => hne ⟨z, hz, hzf⟩
    have hyc : y ∈ (closure (interior D))ᶜ := fun h' => hav y (right_mem_segment ℝ x y) ⟨h', by
      rwa [interior_interior]⟩
    obtain ⟨z, -, hz1, hz2⟩ := hs (interior D) (closure (interior D))ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun z hz => by
        by_cases h' : z ∈ interior D
        · exact Or.inl h'
        · exact Or.inr fun hc => hav z hz ⟨hc, by rwa [interior_interior]⟩)
      ⟨x, left_mem_segment ℝ x y, hx⟩ ⟨y, right_mem_segment ℝ x y, hyc⟩
    exact hz2 (subset_closure hz1)
  refine mem_cthickening_of_dist_le x z _ _ (frontier_interior_subset hzf) ?_
  have := (convex_closedBall x δ).segment_subset (mem_closedBall_self (dist_nonneg.trans hxy)) (mem_closedBall.2 hxy) hz
  rw [dist_comm]; exact this

namespace PerPattern

variable (P : PerPattern d p)

/-- The box `h(x_r + B(l+[0,1)^d))` of a point. -/
def box_56n (h : ℝ) (r : Fin p) (l : Fin d → ℤ) : Set (Fin d → ℝ) :=
  (Matrix.toLin' (h⁻¹ • P.B⁻¹)) ⁻¹' Set.pi univ fun i => Ico ((P.B⁻¹ *ᵥ P.x r) i + l i) ((P.B⁻¹ *ᵥ P.x r) i + l i + 1)

lemma box_disjoint_56n (h : ℝ) (r : Fin p) {l l' : Fin d → ℤ} (hne : l ≠ l') :
    Disjoint (P.box_56n h r l) (P.box_56n h r l') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply hne
  funext i
  have h1 := hx i (mem_univ i)
  have h2 := hx' i (mem_univ i)
  have g1 : (l i : ℝ) < l' i + 1 := by linarith [h1.1, h2.2]
  have g2 : (l' i : ℝ) < l i + 1 := by linarith [h1.2, h2.1]
  have g1' : l i < l' i + 1 := by exact_mod_cast g1
  have g2' : l' i < l i + 1 := by exact_mod_cast g2
  omega

lemma measurableSet_box_56n (h : ℝ) (r : Fin p) (l : Fin d → ℤ) : MeasurableSet (P.box_56n h r l) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (LinearMap.continuous_of_finiteDimensional _).measurable

lemma volume_box_56n {h : ℝ} (hh : 0 < h) (r : Fin p) (l : Fin d → ℤ) :
    volume (P.box_56n h r l) = ENNReal.ofReal (h ^ d * |P.B.det|) := by
  have hdet : LinearMap.det (Matrix.toLin' (h⁻¹ • P.B⁻¹)) = (h ^ d * P.B.det)⁻¹ := by
    rw [LinearMap.det_toLin', Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_pow,
      mul_inv]
  have hne : LinearMap.det (Matrix.toLin' (h⁻¹ • P.B⁻¹)) ≠ 0 := by
    rw [hdet]; exact inv_ne_zero (mul_ne_zero (by positivity) P.B_det)
  rw [box_56n, Measure.addHaar_preimage_linearMap _ hne, hdet, Real.volume_pi_Ico, inv_inv, abs_mul,
    abs_of_pos (by positivity : 0 < h ^ d)]
  simp

/-- The size of a box is of order `h`. -/
def Mb_56n : ℝ := ∑ i, ∑ j, |P.B i j|

lemma Mb_nonneg_56n : 0 ≤ P.Mb_56n := by unfold Mb_56n; positivity

lemma dist_box_56n {h : ℝ} (hh : 0 < h) {r : Fin p} {l : Fin d → ℤ} {x : Fin d → ℝ} (hx : x ∈ P.box_56n h r l) :
    dist (P.tpt h r l) x ≤ P.Mb_56n * h := by
  set u : Fin d → ℝ := (h⁻¹ • P.B⁻¹) *ᵥ x - P.B⁻¹ *ᵥ P.x r - intVec l with hu
  have hB : P.B * P.B⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 P.B_det)
  have e : x - P.tpt h r l = h • (P.B *ᵥ u) := by
    rw [hu, mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, hB, one_mulVec, Matrix.mul_smul, hB, smul_mulVec,
      one_mulVec, tpt, smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hh.ne', one_smul, smul_add]
    abel
  have hu1 : ‖u‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h1 := hx i (mem_univ i)
    rw [Matrix.toLin'_apply] at h1
    simp only [hu, Pi.sub_apply, intVec, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  rw [dist_comm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hh.le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hh.le
  refine (pi_norm_le_iff_of_nonneg P.Mb_nonneg_56n).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine (abs_mulVec_le _ _ i).trans ?_
  have h1 : ∑ j, |P.B i j| ≤ P.Mb_56n :=
    Finset.single_le_sum (f := fun i => ∑ j, |P.B i j|) (fun i _ => by positivity) (Finset.mem_univ i)
  calc _ ≤ (∑ j, |P.B i j|) * 1 := mul_le_mul_of_nonneg_left hu1 (by positivity)
    _ ≤ _ := by rw [mul_one]; exact h1

/-- Every point is in a box. -/
lemma exists_box_56n (h : ℝ) (r : Fin p) (x : Fin d → ℝ) : ∃ l, x ∈ P.box_56n h r l := by
  refine ⟨fun i => ⌊((h⁻¹ • P.B⁻¹) *ᵥ x) i - (P.B⁻¹ *ᵥ P.x r) i⌋, fun i _ => ?_⟩
  rw [Matrix.toLin'_apply]
  have h1 := Int.floor_le (((h⁻¹ • P.B⁻¹) *ᵥ x) i - (P.B⁻¹ *ᵥ P.x r) i)
  have h2 := Int.lt_floor_add_one (((h⁻¹ • P.B⁻¹) *ᵥ x) i - (P.B⁻¹ *ᵥ P.x r) i)
  constructor <;> linarith

/-- The two volume bounds for the points of one offset. -/
lemma count_bounds_56n {D : Set (Fin d → ℝ)} (hDb : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h) (r : Fin p)
    (S : Finset (Fin d → ℤ)) (hS : ∀ l ∈ S, P.tpt h r l ∈ D) (hS' : ∀ l, P.tpt h r l ∈ interior D → l ∈ S) :
    (volume (interior D)).toReal - (volume (cthickening (P.Mb_56n * h) (frontier D))).toReal ≤
      S.card * (h ^ d * |P.B.det|) ∧
    S.card * (h ^ d * |P.B.det|) ≤ (volume (cthickening (P.Mb_56n * h) (closure D))).toReal := by
  have hδ : 0 ≤ P.Mb_56n * h := mul_nonneg P.Mb_nonneg_56n hh.le
  have hv0 : 0 ≤ h ^ d * |P.B.det| := by positivity
  have hvol : volume (⋃ l ∈ S, P.box_56n h r l) = ENNReal.ofReal (S.card * (h ^ d * |P.B.det|)) := by
    rw [measure_biUnion_finset (fun l _ l' _ hne => P.box_disjoint_56n h r hne)
      (fun l _ => P.measurableSet_box_56n h r l)]
    simp only [P.volume_box_56n hh, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (p := (S.card : ℝ)) (by positivity), ENNReal.ofReal_natCast]
  have hfb : volume (cthickening (P.Mb_56n * h) (frontier D)) ≠ ⊤ :=
    (hDb.closure.subset frontier_subset_closure).cthickening.measure_lt_top.ne
  have hcb : volume (cthickening (P.Mb_56n * h) (closure D)) ≠ ⊤ := hDb.closure.cthickening.measure_lt_top.ne
  constructor
  · have hsub : interior D ⊆ (⋃ l ∈ S, P.box_56n h r l) ∪ cthickening (P.Mb_56n * h) (frontier D) := by
      intro x hx
      obtain ⟨l, hl⟩ := P.exists_box_56n h r x
      by_cases hin : P.tpt h r l ∈ interior D
      · exact Or.inl (mem_iUnion₂.2 ⟨l, hS' l hin, hl⟩)
      · exact Or.inr (mem_cthickening_frontier_56n hx hin (P.dist_box_56n hh hl))
    have := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
    rw [hvol] at this
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfb⟩) this
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfb, ENNReal.toReal_ofReal (by positivity)] at h2
    linarith
  · have hsub : (⋃ l ∈ S, P.box_56n h r l) ⊆ cthickening (P.Mb_56n * h) (closure D) := by
      refine iUnion₂_subset fun l hl x hx => ?_
      refine mem_cthickening_of_dist_le x _ _ _ (subset_closure (hS l hl)) ?_
      rw [dist_comm]; exact P.dist_box_56n hh hx
    have h2 := ENNReal.toReal_mono hcb (measure_mono (μ := volume) hsub)
    rwa [hvol, ENNReal.toReal_ofReal (by positivity)] at h2

end PerPattern

/-- **`n ∼ |D|h^{-d}`** for the design `T_h = {h(x_r+λ)} ∩ D` of a pattern with `|det B| = p`. -/
theorem pattern_count_56n (Pat : PerPattern d p) (hp : |Pat.B.det| = p) {Dd : Set E} (hDb : Bornology.IsBounded Dd)
    (hfr : volume (frontier Dd) = 0) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n))
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l) :
    Tendsto (fun n => (K n : ℝ) * h n ^ d) atTop (𝓝 (volume (closure Dd)).toReal) := by
  classical
  set e : (Fin d → ℝ) ≃ₜ E := (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph with he
  have hea : ∀ v, e v = WithLp.toLp 2 v := fun _ => rfl
  have hmp : MeasurePreserving (e : (Fin d → ℝ) → E) volume volume := PiLp.volume_preserving_toLp (Fin d)
  set D : Set (Fin d → ℝ) := e ⁻¹' Dd with hD
  have hint : interior D = e ⁻¹' interior Dd := (e.preimage_interior Dd).symm
  have hfrD : frontier D = e ⁻¹' frontier Dd := (e.preimage_frontier Dd).symm
  have hclD : closure D = e ⁻¹' closure Dd := (e.preimage_closure Dd).symm
  have hDbd : Bornology.IsBounded D := by
    have hc : IsCompact (closure Dd) := hDb.isCompact_closure
    have : IsCompact (e ⁻¹' closure Dd) := e.isCompact_preimage.2 hc
    exact this.isBounded.subset (preimage_mono subset_closure)
  have hfr0 : volume (frontier D) = 0 := by
    rw [hfrD, hmp.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet, hfr]
  have hVc : volume (closure D) = volume (closure Dd) := by
    rw [hclD, hmp.measure_preimage isClosed_closure.measurableSet.nullMeasurableSet]
  have hVi : volume (interior D) = volume (closure D) := by
    refine le_antisymm (measure_mono (interior_subset.trans subset_closure)) ?_
    have : closure D ⊆ interior D ∪ frontier D := by rw [closure_eq_interior_union_frontier]
    exact (measure_mono this).trans ((measure_union_le _ _).trans (by rw [hfr0, add_zero]))
  have hp0 : (0 : ℝ) < p := by rw [← hp]; exact abs_pos.2 Pat.B_det
  -- the points of each offset
  set S : ∀ n, Fin p → Finset (Fin d → ℤ) := fun n r₀ => (Finset.univ.filter fun j => r n j = r₀).image (lam n) with hS
  have hcard : ∀ n, (K n : ℝ) = ∑ r₀, ((S n r₀).card : ℝ) := by
    intro n
    have h1 : ∀ r₀, (S n r₀).card = (Finset.univ.filter fun j => r n j = r₀).card := fun r₀ =>
      Finset.card_image_of_injOn fun j hj j' hj' hjj => by
        apply hx n
        have e1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
        have e2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj')).2
        rw [hxe, hxe, e1, e2, hjj]
    simp_rw [h1]
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun j _ => Finset.mem_coe.2 (Finset.mem_univ (r n j)))]
    simp
  have hb : ∀ n r₀, _ := fun n r₀ => Pat.count_bounds_56n hDbd (hh n) r₀ (S n r₀)
    (fun l hl => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hl
      have hj' := (Finset.mem_filter.1 hj).2
      show e _ ∈ Dd
      rw [hea, ← hj', ← hxe]; exact hxD n j)
    (fun l hl => by
      rw [hint] at hl
      obtain ⟨j, hj, hj'⟩ := hfull n r₀ l hl
      exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, hj'⟩)
  have hδ : Tendsto (fun n => Pat.Mb_56n * h n) atTop (𝓝 0) := by simpa using hh0.const_mul Pat.Mb_56n
  have hFc : IsCompact (frontier D) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (hDbd.closure.subset frontier_subset_closure)
  have hCc : IsCompact (closure D) := hDbd.isCompact_closure
  have hT : Tendsto (fun n => (volume (cthickening (Pat.Mb_56n * h n) (frontier D))).toReal) atTop (𝓝 0) := by
    have h1 := tendsto_measure_cthickening_of_isCompact (μ := volume) hFc
    rw [hfr0] at h1
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h1.comp hδ)
  have hT' : Tendsto (fun n => (volume (cthickening (Pat.Mb_56n * h n) (closure D))).toReal) atTop
      (𝓝 (volume (closure Dd)).toReal) := by
    have h1 := tendsto_measure_cthickening_of_isCompact (μ := volume) hCc
    rw [hVc] at h1
    exact (ENNReal.tendsto_toReal hDb.closure.measure_lt_top.ne).comp (h1.comp hδ)
  have hlow : Tendsto (fun n => (volume (closure Dd)).toReal -
      (volume (cthickening (Pat.Mb_56n * h n) (frontier D))).toReal) atTop (𝓝 (volume (closure Dd)).toReal) := by
    simpa using tendsto_const_nhds.sub hT
  rw [hVi, hVc, hp] at hb
  have hsum : ∀ n, (K n : ℝ) * h n ^ d * p = ∑ r₀, ((S n r₀).card : ℝ) * (h n ^ d * p) := fun n => by
    rw [hcard n, mul_assoc, Finset.sum_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hT' (fun n => ?_) (fun n => ?_)
  · refine le_of_mul_le_mul_right ?_ hp0
    dsimp only
    rw [hsum n]
    have := Finset.sum_le_sum fun r₀ (_ : r₀ ∈ Finset.univ) => (hb n r₀).1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  · refine le_of_mul_le_mul_right ?_ hp0
    dsimp only
    rw [hsum n]
    have := Finset.sum_le_sum fun r₀ (_ : r₀ ∈ Finset.univ) => (hb n r₀).2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith

end MLEJets.Periodic
