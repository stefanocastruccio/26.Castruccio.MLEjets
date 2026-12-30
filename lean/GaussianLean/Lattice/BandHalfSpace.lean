import GaussianLean.Lattice.AnnulusCells

/-!
# Lattice cells over a band in a half-space

Geometry for Riemann sums over `𝒦 = sℤ^d ∩ B ∩ H`, `B = {K/2 ≤ |ω| ≤ K}`, `H` an open half-space through `0` or the
lexicographically positive half-space (`lem:far-lattice` of the MLE-jets paper):

* `HalfSpaceLike H u`: `H ∩ -H = ∅`, `ℝ^d \ (H ∪ -H) ⊆ u^⊥`, and a point of `H` within `r` of a point outside `H` is
  within `r` of `u^⊥`; instances `halfSpaceLike_open` (`H = {⟨u,ω⟩ > 0}`, `|u| = 1`) and `halfSpaceLike_lex`
  (`lexHalf`, `u = e₀`);
* `setIntegral_inter_half`: `∫_{B∩H} φ = ½ ∫_B φ` for `B = -B` and `φ` even on `B`;
* `volume_shell_le`: `|{a-r ≤ |ω| ≤ a+r}| ≤ |B_1| d 2r (a+r)^{d-1}`; `volume_slab_ball_le`:
  `|{|⟨u,ω⟩| ≤ r, |ω| ≤ K}| ≤ 2r(2K)^{d-1}` (reflection of `u` to `e₀`);
* `bandIdx`, `band_half_cover`: the cells of `sℤ^d ∩ B ∩ H` cover `B ∩ H` up to `R = B ∩ (shells ∪ slab)`,
  `|R| ≤ C_b s K^{d-1}` (`volume_bandRest_le`), and the counting bounds `bandIdx_card_le`, `bandIdx_card_ge`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Set Metric
open scoped Classical RealInnerProductSpace

variable {d : ℕ}

/-! ### Half-spaces -/

/-- A half-space `H` with normal `u`: `H ∩ -H = ∅`, the complement of `H ∪ -H` lies in `u^⊥`, and a point of `H` within
`r` of a point outside `H` is within `r` of `u^⊥`. -/
structure HalfSpaceLike (H : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) : Prop where
  meas : MeasurableSet H
  unit : ‖u‖ = 1
  disj : ∀ ω ∈ H, -ω ∉ H
  compl : ∀ ω, ω ∉ H → -ω ∉ H → ⟪u, ω⟫ = 0
  near : ∀ ω ∈ H, ∀ k, k ∉ H → |⟪u, ω⟫| ≤ ‖ω - k‖

/-- The open half-space `{⟨u,ω⟩ > 0}`. -/
def openHalf (u : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) := {ω | 0 < ⟪u, ω⟫}

theorem halfSpaceLike_open {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) : HalfSpaceLike (openHalf u) u where
  meas := measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable
  unit := hu
  disj ω hω h := by
    simp only [openHalf, mem_ofPred_eq, inner_neg_right] at hω h; linarith
  compl ω h1 h2 := by
    simp only [openHalf, mem_ofPred_eq, inner_neg_right, not_lt] at h1 h2; linarith
  near ω hω k hk := by
    simp only [openHalf, mem_ofPred_eq, not_lt] at hω hk
    rw [abs_of_pos hω]
    have := real_inner_le_norm u (ω - k)
    rw [inner_sub_right, hu, one_mul] at this
    linarith

/-- The lexicographically positive half-space: the first nonzero coordinate is positive. -/
def lexHalf (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {ω | ∃ i, 0 < ω i ∧ ∀ j, j < i → ω j = 0}

/-- The first basis vector `e₀`. -/
def e0 (hd : 0 < d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1

lemma inner_e0 (hd : 0 < d) (ω : EuclideanSpace ℝ (Fin d)) : ⟪e0 hd, ω⟫ = ω ⟨0, hd⟩ := by
  simp [e0, EuclideanSpace.inner_single_left]

lemma lexHalf_nonneg (hd : 0 < d) {ω : EuclideanSpace ℝ (Fin d)} (hω : ω ∈ lexHalf d) : 0 ≤ ω ⟨0, hd⟩ := by
  obtain ⟨i, hi, hj⟩ := hω
  rcases eq_or_ne i ⟨0, hd⟩ with h | h
  · subst h; exact hi.le
  · have : (⟨0, hd⟩ : Fin d) < i := by
      rw [Fin.lt_def]; exact Nat.pos_of_ne_zero fun h0 => h (Fin.ext h0)
    exact (hj _ this).ge

theorem halfSpaceLike_lex (hd : 0 < d) : HalfSpaceLike (lexHalf d) (e0 hd) where
  meas := by
    have : lexHalf d = ⋃ i : Fin d, ({ω : EuclideanSpace ℝ (Fin d) | 0 < ω i} ∩
        ⋂ j : Fin d, ⋂ (_ : j < i), {ω | ω j = 0}) := by
      ext ω; simp [lexHalf]
    rw [this]
    refine MeasurableSet.iUnion fun i => (measurableSet_lt measurable_const ?_).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_eq_fun ?_ measurable_const)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  unit := by simp [e0]
  disj ω hω h := by
    obtain ⟨i, hi, hj⟩ := hω
    obtain ⟨i', hi', hj'⟩ := h
    simp only [PiLp.neg_apply] at hi' hj'
    rcases lt_trichotomy i i' with h | h | h
    · have := hj' i h; linarith
    · subst h; linarith
    · have := hj i' h; linarith
  compl ω h1 h2 := by
    rw [inner_e0]
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact h2 ⟨⟨0, hd⟩, by simp only [PiLp.neg_apply]; linarith, fun j hj => absurd hj (by simp [Fin.lt_def])⟩
    · exact h1 ⟨⟨0, hd⟩, h, fun j hj => absurd hj (by simp [Fin.lt_def])⟩
  near ω hω k hk := by
    rw [inner_e0, abs_of_nonneg (lexHalf_nonneg hd hω)]
    by_contra hlt
    push Not at hlt
    have h1 := PiLp.norm_apply_le (ω - k) ⟨0, hd⟩
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
    have : 0 < k ⟨0, hd⟩ := by
      have := (abs_le.1 (h1.trans hlt.le)); linarith [abs_le.1 h1]
    exact hk ⟨⟨0, hd⟩, this, fun j hj => absurd hj (by simp [Fin.lt_def])⟩

/-- **Half of a symmetric set**: `∫_{B∩H} φ = ½∫_B φ` for `B = -B` and `φ` even on `B`. -/
theorem setIntegral_inter_half {H : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)}
    (hH : HalfSpaceLike H u) {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (hBs : ∀ ω, -ω ∈ B ↔ ω ∈ B) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IntegrableOn φ B)
    (heven : ∀ ω ∈ B, φ (-ω) = φ ω) :
    ∫ ω in B ∩ H, φ ω = (1 / 2) * ∫ ω in B, φ ω := by
  set nH := (fun ω : EuclideanSpace ℝ (Fin d) => -ω) ⁻¹' H
  have hnH : MeasurableSet nH := hH.meas.preimage measurable_neg
  -- the remainder lies in `u^⊥`, a null set
  have hZ : volume {ω : EuclideanSpace ℝ (Fin d) | ⟪u, ω⟫ = 0} = 0 := by
    have hker : ({ω : EuclideanSpace ℝ (Fin d) | ⟪u, ω⟫ = 0} : Set _) =
        (LinearMap.ker (innerₛₗ ℝ u) : Set (EuclideanSpace ℝ (Fin d))) := by
      ext ω; simp
    rw [hker]
    refine Measure.addHaar_submodule _ _ fun h => ?_
    have : u ∈ LinearMap.ker (innerₛₗ ℝ u) := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, innerₛₗ_apply_apply, real_inner_self_eq_norm_sq, hH.unit] at this
    norm_num at this
  have hrest : volume ((B \ H) \ nH) = 0 :=
    measure_mono_null (fun ω hω => hH.compl ω hω.1.2 hω.2) hZ
  -- the reflected part
  have hneg : ∫ ω in B ∩ nH, φ ω = ∫ ω in B ∩ H, φ ω := by
    have hmp := (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))).measurePreserving
    have hemb : MeasurableEmbedding (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))) :=
      (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))).toHomeomorph.measurableEmbedding
    have hpre : (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))) ⁻¹' (B ∩ H) = B ∩ nH := by
      ext ω; simp [nH, hBs]
    have := hmp.setIntegral_preimage_emb hemb φ (B ∩ H)
    rw [hpre] at this
    rw [← this]
    refine setIntegral_congr_fun (hB.inter hnH) fun ω hω => ?_
    simp only [LinearIsometryEquiv.coe_neg]
    exact (heven ω hω.1).symm
  have hdisj : Disjoint (B ∩ H) (B ∩ nH) := by
    rw [Set.disjoint_left]; intro ω h1 h2; exact hH.disj ω h1.2 h2.2
  have hsplit1 : ∫ ω in B, φ ω = (∫ ω in B ∩ H, φ ω) + ∫ ω in B \ H, φ ω := by
    rw [← setIntegral_union (disjoint_sdiff_inter.symm) (hB.diff hH.meas) (hφ.mono_set inter_subset_left)
      (hφ.mono_set sdiff_subset), inter_union_sdiff]
  have e1 : (B ∩ nH) ∪ ((B \ H) \ nH) = B \ H := by
    ext ω; constructor
    · rintro (⟨h1, h3⟩ | ⟨⟨h1, h2⟩, _⟩)
      · exact ⟨h1, fun h2 => hH.disj ω h2 h3⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : ω ∈ nH
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
  have hd2 : Disjoint (B ∩ nH) ((B \ H) \ nH) := by
    rw [Set.disjoint_left]; rintro ω ⟨_, h3⟩ ⟨_, h4⟩; exact h4 h3
  have hsplit2 : ∫ ω in B \ H, φ ω = (∫ ω in B ∩ nH, φ ω) + ∫ ω in (B \ H) \ nH, φ ω := by
    rw [← setIntegral_union hd2 ((hB.diff hH.meas).diff hnH) (hφ.mono_set inter_subset_left)
      (hφ.mono_set (sdiff_subset.trans sdiff_subset)), e1]
  rw [setIntegral_measure_zero _ hrest, add_zero] at hsplit2
  rw [hsplit1, hsplit2, hneg]
  ring

/-! ### Measures of shells and slabs -/

lemma pow_sub_pow_le_mul {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (n : ℕ) :
    x ^ n - y ^ n ≤ n * (x - y) * x ^ (n - 1) := by
  rw [← geom_sum₂_mul]
  have hsum : ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ≤ ∑ _i ∈ Finset.range n, x ^ (n - 1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.1 hi)
    calc x ^ i * y ^ (n - 1 - i) ≤ x ^ i * x ^ (n - 1 - i) := by
          have : 0 ≤ x ^ i := pow_nonneg (hy.trans hyx) i
          gcongr
      _ = x ^ (n - 1) := by rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have : 0 ≤ x - y := by linarith
  nlinarith

/-- `|{a - r ≤ |ω| ≤ a + r}| ≤ |B_1| d 2r (a+r)^{d-1}` for `0 ≤ r ≤ a`. -/
theorem volume_shell_le [Nonempty (Fin d)] {a r : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) :
    volume.real {ω : EuclideanSpace ℝ (Fin d) | |‖ω‖ - a| ≤ r} ≤
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (d * (2 * r) * (a + r) ^ (d - 1)) := by
  have hsub : {ω : EuclideanSpace ℝ (Fin d) | |‖ω‖ - a| ≤ r} ⊆ closedBall 0 (a + r) \ ball 0 (a - r) := by
    intro ω hω
    rw [mem_ofPred_eq, abs_le] at hω
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]; linarith
    · rw [mem_ball, dist_zero_right, not_lt]; linarith
  have hB1 : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := measureReal_nonneg
  have h1 := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne)
  rw [measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) measurableSet_ball measure_closedBall_lt_top.ne,
    ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    Measure.addHaar_real_closedBall _ _ (by linarith), Measure.addHaar_real_closedBall _ _ (by linarith),
    finrank_euclideanSpace_fin] at h1
  have h2 := pow_sub_pow_le_mul (x := a + r) (y := a - r) (by linarith) (by linarith) d
  have e : a + r - (a - r) = 2 * r := by ring
  rw [e] at h2
  nlinarith

/-- `|{|⟨u,ω⟩| ≤ r, |ω| ≤ K}| ≤ 2r (2K)^{d-1}` for a unit vector `u` (reflect `u` to `e₀`, then a box). -/
theorem volume_slab_ball_le (hd : 0 < d) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {r K : ℝ} (hr : 0 ≤ r)
    (hK : 0 ≤ K) :
    volume.real ({ω : EuclideanSpace ℝ (Fin d) | |⟪u, ω⟫| ≤ r} ∩ closedBall 0 K) ≤ 2 * r * (2 * K) ^ (d - 1) := by
  set i0 : Fin d := ⟨0, hd⟩
  set Rf := Submodule.reflection (ℝ ∙ (u - e0 hd))ᗮ
  have hRu : Rf u = e0 hd := Submodule.reflection_sub (by rw [hu]; simp [e0])
  set S0 : Set (EuclideanSpace ℝ (Fin d)) := {ω | |ω i0| ≤ r} ∩ closedBall 0 K
  have hpre : {ω : EuclideanSpace ℝ (Fin d) | |⟪u, ω⟫| ≤ r} ∩ closedBall 0 K = Rf ⁻¹' S0 := by
    ext ω
    simp only [S0, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map]
    have : ⟪u, ω⟫ = (Rf ω) i0 := by
      rw [← Rf.inner_map_map u ω, hRu, inner_e0]
    rw [this]
  set w : Fin d → ℝ := Function.update (fun _ => K) i0 r
  have hbox : S0 ⊆ (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹' Icc (-w) w := by
    intro ω hω
    simp only [mem_preimage, mem_Icc]
    have hb : ∀ i, |ω i| ≤ w i := by
      intro i
      by_cases hi : i = i0
      · subst hi; simp only [w, Function.update_self]; exact hω.1
      · simp only [w, Function.update_of_ne hi]
        have := PiLp.norm_apply_le ω i
        rw [Real.norm_eq_abs] at this
        have h2 := hω.2; rw [mem_closedBall, dist_zero_right] at h2
        linarith
    exact ⟨fun i => by have := abs_le.1 (hb i); simpa using this.1, fun i => (abs_le.1 (hb i)).2⟩
  have hw : -w ≤ w := fun i => by
    have : 0 ≤ w i := by
      by_cases hi : i = i0
      · subst hi; simp [w, hr]
      · simp [w, Function.update_of_ne hi, hK]
    simp only [Pi.neg_apply]; linarith
  have hvol : volume.real ((WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹' Icc (-w) w) =
      2 * r * (2 * K) ^ (d - 1) := by
    rw [measureReal_def, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi_toReal hw]
    have e : (fun i => w i - (-w) i) = Function.update (fun _ => 2 * K) i0 (2 * r) := by
      funext i
      by_cases hi : i = i0
      · subst hi; simp [w]; ring
      · simp [w, Function.update_of_ne hi]; ring
    rw [e, Finset.prod_update_of_mem (Finset.mem_univ _), Finset.prod_const, Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.2 (Finset.mem_univ _)), Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  have hS0 : MeasurableSet S0 := by
    refine MeasurableSet.inter ?_ measurableSet_closedBall
    exact measurableSet_le (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i0).continuous).measurable
      measurable_const
  rw [hpre, measureReal_def, Rf.measurePreserving.measure_preimage hS0.nullMeasurableSet, ← measureReal_def,
    ← hvol]
  refine measureReal_mono hbox ?_
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  exact measure_Icc_lt_top.ne

/-! ### Cells over a band in a half-space -/

/-- The indices `m ∈ ℤ^d` with `sm ∈ B ∩ H`, `B = {K/2 ≤ |ω| ≤ K}`. -/
def bandIdx (d : ℕ) (s K : ℝ) (H : Set (EuclideanSpace ℝ (Fin d))) : Finset (Fin d → ℤ) :=
  (annIdx d s (K / 2) K).filter fun m => lcPt d s m ∈ H

lemma mem_bandIdx {s K : ℝ} (hs : 0 < s) {H : Set (EuclideanSpace ℝ (Fin d))} (m : Fin d → ℤ) :
    m ∈ bandIdx d s K H ↔ lcPt d s m ∈ closedAnnulus (K / 2) K ∧ lcPt d s m ∈ H := by
  rw [bandIdx, Finset.mem_filter, mem_annIdx hs]; rfl

/-- The exceptional set: points of `B` within `r` of `∂B` or of `u^⊥`. -/
def bandRest (d : ℕ) (K r : ℝ) (u : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  closedAnnulus (K / 2) K ∩ ({ω | |‖ω‖ - K / 2| ≤ r} ∪ {ω | |‖ω‖ - K| ≤ r} ∪ {ω | |⟪u, ω⟫| ≤ r})

lemma bandRest_measurableSet (K r : ℝ) (u : EuclideanSpace ℝ (Fin d)) : MeasurableSet (bandRest d K r u) :=
  (closedAnnulus_measurableSet _ _).inter
    (((measurableSet_le ((measurable_norm.sub_const _).abs) measurable_const).union
      (measurableSet_le ((measurable_norm.sub_const _).abs) measurable_const)).union
      (measurableSet_le (continuous_const.inner continuous_id).measurable.abs measurable_const))

/-- **Cover**: the cells of `bandIdx` cover `B ∩ H` up to `bandRest` (with `r = s√d/2`). -/
theorem band_half_cover {s K : ℝ} (hs : 0 < s) {H : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} (hH : HalfSpaceLike H u) :
    closedAnnulus (K / 2) K ∩ H ⊆ (⋃ m ∈ bandIdx d s K H, latticeCell d s m) ∪ bandRest d K (s * √d / 2) u := by
  intro ω hω
  obtain ⟨m, hm⟩ := latticeCell_cover (d := d) hs ω
  have hωm := norm_sub_lcPt_le hs hm
  by_cases hk : m ∈ bandIdx d s K H
  · exact Or.inl (mem_iUnion₂.2 ⟨m, hk, hm⟩)
  · right
    refine ⟨hω.1, ?_⟩
    rw [mem_bandIdx hs] at hk
    have h2 := abs_norm_sub_norm_le ω (lcPt d s m)
    have h12 : |‖ω‖ - ‖lcPt d s m‖| ≤ s * √d / 2 := h2.trans hωm
    rw [abs_le] at h12
    obtain ⟨⟨hω1, hω2⟩, hωH⟩ := hω
    by_cases hA : lcPt d s m ∈ closedAnnulus (K / 2) K
    · have hH' : lcPt d s m ∉ H := fun h => hk ⟨hA, h⟩
      exact Or.inr ((hH.near ω hωH _ hH').trans hωm)
    · left
      simp only [closedAnnulus, mem_ofPred_eq, not_and_or, not_le] at hA
      rcases hA with hA | hA
      · left; show |‖ω‖ - K / 2| ≤ s * √d / 2; rw [abs_le]; constructor <;> linarith
      · right; show |‖ω‖ - K| ≤ s * √d / 2; rw [abs_le]; constructor <;> linarith

/-- `|bandRest| ≤ (2|B_1|d + 1) 2r (2K)^{d-1}` for `0 ≤ r ≤ K/2`. -/
theorem volume_bandRest_le (hd : 0 < d) {K r : ℝ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hr : 0 ≤ r)
    (hrK : r ≤ K / 2) :
    volume.real (bandRest d K r u) ≤
      (2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * d + 1) * (2 * r) * (2 * K) ^ (d - 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hK : 0 ≤ K := by linarith
  set V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have hsub : bandRest d K r u ⊆ ({ω | |‖ω‖ - K / 2| ≤ r} ∪ {ω | |‖ω‖ - K| ≤ r}) ∪
      ({ω : EuclideanSpace ℝ (Fin d) | |⟪u, ω⟫| ≤ r} ∩ closedBall 0 K) := by
    rintro ω ⟨hB, (h | h) | h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨h, by rw [mem_closedBall, dist_zero_right]; exact hB.2⟩
  have hfin1 : volume {ω : EuclideanSpace ℝ (Fin d) | |‖ω‖ - K / 2| ≤ r} ≠ ⊤ :=
    measure_ne_top_of_subset (fun ω (h : |‖ω‖ - K / 2| ≤ r) => by
      rw [mem_closedBall, dist_zero_right]; linarith [(abs_le.1 h).2]) (measure_closedBall_lt_top (x := 0) (r := K / 2 + r)).ne
  have hfin2 : volume {ω : EuclideanSpace ℝ (Fin d) | |‖ω‖ - K| ≤ r} ≠ ⊤ :=
    measure_ne_top_of_subset (fun ω (h : |‖ω‖ - K| ≤ r) => by
      rw [mem_closedBall, dist_zero_right]; linarith [(abs_le.1 h).2]) (measure_closedBall_lt_top (x := 0) (r := K + r)).ne
  have hfin3 : volume ({ω : EuclideanSpace ℝ (Fin d) | |⟪u, ω⟫| ≤ r} ∩ closedBall 0 K) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  have h0 := measureReal_mono hsub (measure_union_ne_top (measure_union_ne_top hfin1 hfin2) hfin3)
  have h1 := measureReal_union_le (μ := volume) ({ω : EuclideanSpace ℝ (Fin d) | |‖ω‖ - K / 2| ≤ r} ∪
    {ω | |‖ω‖ - K| ≤ r}) ({ω : EuclideanSpace ℝ (Fin d) | |⟪u, ω⟫| ≤ r} ∩ closedBall 0 K)
  have h2 := measureReal_union_le (μ := volume) {ω : EuclideanSpace ℝ (Fin d) | |‖ω‖ - K / 2| ≤ r}
    {ω | |‖ω‖ - K| ≤ r}
  have s1 := volume_shell_le (d := d) hr hrK
  have s2 := volume_shell_le (d := d) hr (by linarith : r ≤ K)
  have s3 := volume_slab_ball_le hd hu hr hK
  have p1 : (K / 2 + r) ^ (d - 1) ≤ (2 * K) ^ (d - 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have p2 : (K + r) ^ (d - 1) ≤ (2 * K) ^ (d - 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hP : 0 ≤ (2 * K) ^ (d - 1) := by positivity
  have hdr : 0 ≤ (d : ℝ) * (2 * r) := by positivity
  have q1 : V * (d * (2 * r) * (K / 2 + r) ^ (d - 1)) ≤ V * (d * (2 * r) * (2 * K) ^ (d - 1)) := by gcongr
  have q2 : V * (d * (2 * r) * (K + r) ^ (d - 1)) ≤ V * (d * (2 * r) * (2 * K) ^ (d - 1)) := by gcongr
  nlinarith

/-! ### Counting -/

lemma lcPt_mem_latticeCell {a : ℝ} (ha : 0 < a) (m : Fin d → ℤ) : lcPt d a m ∈ latticeCell d a m := by
  rw [mem_latticeCell_iff ha]
  intro i
  have e : lcPt d a m i / a + 1 / 2 = (m i : ℝ) + 1 / 2 := by
    show a * (m i : ℝ) / a + 1 / 2 = _; field_simp
  rw [e, eq_comm, Int.floor_eq_iff]; constructor <;> linarith

lemma latticeCell_convex (a : ℝ) (m : Fin d → ℤ) : Convex ℝ (latticeCell d a m) := by
  intro x hx y hy p q hp hq hpq i
  obtain ⟨hx1, hx2⟩ := hx i
  obtain ⟨hy1, hy2⟩ := hy i
  have hc : (p • x + q • y) i = p * x i + q * y i := rfl
  show _ ≤ (p • x + q • y) i ∧ (p • x + q • y) i < _
  rw [hc]
  have hA : a * ((m i : ℝ) - 1 / 2) = p * (a * ((m i : ℝ) - 1 / 2)) + q * (a * ((m i : ℝ) - 1 / 2)) := by
    rw [← add_mul, hpq, one_mul]
  have hB : a * ((m i : ℝ) + 1 / 2) = p * (a * ((m i : ℝ) + 1 / 2)) + q * (a * ((m i : ℝ) + 1 / 2)) := by
    rw [← add_mul, hpq, one_mul]
  have e1 := mul_le_mul_of_nonneg_left hx1 hp
  have e2 := mul_le_mul_of_nonneg_left hy1 hq
  have e3 := mul_le_mul_of_nonneg_left hx2.le hp
  have e4 := mul_le_mul_of_nonneg_left hy2.le hq
  constructor
  · nlinarith
  · rcases hp.lt_or_eq with hp' | hp'
    · have e5 := mul_lt_mul_of_pos_left hx2 hp'
      nlinarith
    · subst hp'; simp only [zero_add] at hpq; subst hpq; simpa using hy2

lemma closedAnnulus_eq (r₁ r₂ : ℝ) :
    (closedAnnulus r₁ r₂ : Set (EuclideanSpace ℝ (Fin d))) = closedBall 0 r₂ \ ball 0 r₁ := by
  ext ω; simp [closedAnnulus, mem_ofPred_eq, dist_zero_right, and_comm]

/-- `|{K/2 ≤ |ω| ≤ K}| = |B_1|(K^d - (K/2)^d)`. -/
lemma volume_band (hd : 0 < d) {K : ℝ} (hK : 0 ≤ K) :
    volume.real (closedAnnulus (K / 2) K : Set (EuclideanSpace ℝ (Fin d))) =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (K ^ d - (K / 2) ^ d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [closedAnnulus_eq, measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
    measurableSet_ball measure_closedBall_lt_top.ne, ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    Measure.addHaar_real_closedBall _ _ hK, Measure.addHaar_real_closedBall _ _ (by linarith),
    finrank_euclideanSpace_fin]
  ring

/-- Upper count: `s^d #bandIdx ≤ (2K)^d|B_1|` for `s√d/2 ≤ K`. -/
theorem bandIdx_card_le {s K : ℝ} (hs : 0 < s) (hsK : s * √d / 2 ≤ K) (H : Set (EuclideanSpace ℝ (Fin d))) :
    s ^ d * (bandIdx d s K H).card ≤ (2 * K) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  refine le_trans ?_ (card_annIdx_le (ρ := K / 2) hs hsK)
  gcongr
  exact Finset.filter_subset _ _

/-- Lower count: `|B ∩ H| ≤ s^d #bandIdx + |bandRest|`, with `|B ∩ H| = ½|B|`. -/
theorem bandIdx_card_ge (hd : 0 < d) {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K) {H : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d)} (hH : HalfSpaceLike H u) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (K ^ d - (K / 2) ^ d) / 2 ≤
      s ^ d * (bandIdx d s K H).card + volume.real (bandRest d K (s * √d / 2) u) := by
  set B := (closedAnnulus (K / 2) K : Set (EuclideanSpace ℝ (Fin d)))
  have hBm : MeasurableSet B := closedAnnulus_measurableSet _ _
  have hBfin : volume B < ⊤ := (closedAnnulus_isCompact _ _).measure_lt_top
  have hhalf := setIntegral_inter_half hH hBm (fun ω => by simp [B, closedAnnulus])
    (φ := fun _ => (1 : ℝ)) (integrableOn_const hBfin.ne) (fun _ _ => rfl)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hhalf
  rw [← volume_band hd hK]
  have e : volume.real B / 2 = volume.real (B ∩ H) := by rw [hhalf]; ring
  rw [e]
  have hcov := band_half_cover (s := s) (K := K) hs hH
  have hR : volume (bandRest d K (s * √d / 2) u) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left hBfin.ne
  have hU : volume (⋃ m ∈ bandIdx d s K H, latticeCell d s m) ≠ ⊤ :=
    (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun m _ => latticeCell_volume_lt_top hs m) |>.ne
  refine (measureReal_mono hcov (measure_union_ne_top hU hR)).trans ((measureReal_union_le _ _).trans ?_)
  gcongr
  rw [measureReal_def, measure_biUnion_finset (fun m _ m' _ h => latticeCell_disjoint hs h)
    (fun m _ => latticeCell_measurableSet s m), ENNReal.toReal_sum (fun m _ => (latticeCell_volume_lt_top hs m).ne)]
  simp only [← measureReal_def, latticeCell_real_volume hs, Finset.sum_const, nsmul_eq_mul]
  ring_nf; rfl

end GaussianLean
