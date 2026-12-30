import MLEJets.Bridge.ShiftedLattice_56f
import GaussianLean.Fourier.TaperInterior
import GaussianLean.Tapers.CloseTestVectors

/-!
# the reduction to cubes in the proof of `prop:density`(b)

* **`pd_cubes_56f`**: `D` bounded, `|∂D| = 0`, `ρ ≥ c_ρ > 0` continuous on `D̄`: for `η, δ > 0` there are finitely many closed cubes
  `Q_i ⊂ D°` of one side `L`, with disjoint interiors, `|D ∖ ⋃Q_i| ≤ δ`, `ρ_{i-} ≤ ρ ≤ (1+η)ρ_{i-}` on `Q_i`, and tapers `χ_i` with support
  in `Q_i°`, `0 ≤ χ_i ≤ 1`, `∫χ_i² ≥ (1-η)L^d`, `χ_iχ_j = 0`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Set Metric Module GaussianLean GaussianLean.Taper

namespace MLEJets.DensityR56f

open MLEJets.DensCounterR56f

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The half-open cell with corner `Lk`. -/
def cellK_56f (L : ℝ) (k : Fin d → ℤ) : Set E := cellPt_56f L ⁻¹' {latPt_56f L k}

lemma mem_cellK_56f {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ) (x : E) :
    x ∈ cellK_56f L k ↔ ∀ i, L * k i ≤ x i ∧ x i < L * k i + L := by
  unfold cellK_56f
  rw [mem_preimage, mem_singleton_iff]
  constructor
  · intro h i
    have h1 := congrFun (latPt_injective_56f hL h) i
    simp only at h1
    rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL] at h1
    constructor <;> nlinarith [h1.1, h1.2]
  · intro h
    refine congrArg (latPt_56f L) (funext fun i => ?_)
    rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL]
    constructor <;> nlinarith [(h i).1, (h i).2]

lemma cellK_meas_56f (L : ℝ) (k : Fin d → ℤ) : MeasurableSet (cellK_56f (d := d) L k) :=
  measurable_cellPt_56f L (measurableSet_singleton _)

lemma cellK_vol_56f {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ) : volume (cellK_56f (d := d) L k) = ENNReal.ofReal (L ^ d) := by
  rw [← MLEJets.StratInfoR53i.volume_cube_53i hL k]
  congr 1; ext x
  simpa [cellK_56f] using cellPt_eq_iff_56f hL x k

lemma cellK_sub_56f {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ) : cellK_56f (d := d) L k ⊆ Taper.cube (fun i => L * k i) L :=
  fun x hx i => ⟨((mem_cellK_56f hL k x).1 hx i).1, ((mem_cellK_56f hL k x).1 hx i).2.le⟩

lemma cube_dist_56f {L : ℝ} (hL : 0 < L) {a : Fin d → ℝ} {x y : E} (hx : x ∈ Taper.cube a L) (hy : y ∈ Taper.cube a L) :
    dist x y ≤ Real.sqrt d * L := by
  rw [EuclideanSpace.dist_eq]
  calc Real.sqrt (∑ i, dist (x i) (y i) ^ 2) ≤ Real.sqrt (∑ _i : Fin d, L ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
        rw [Real.dist_eq]
        refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) 2 <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
    _ = Real.sqrt d * L := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d),
          Real.sqrt_sq hL.le]

lemma interior_cube_sub_56f {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ) :
    interior (Taper.cube (fun i => L * k i) L) ⊆ cellK_56f (d := d) L k := by
  classical
  intro x hx
  rw [mem_cellK_56f hL]
  intro i
  have h0 := interior_subset hx i
  refine ⟨h0.1, lt_of_le_of_ne h0.2 fun he => ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have h1 : x + EuclideanSpace.single i (ε / 2) ∈ ball x ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    linarith
  have h2 := (interior_subset (hb h1) i).2
  simp at h2
  linarith

lemma convex_cube_56f (a : Fin d → ℝ) (L : ℝ) : Convex ℝ (Taper.cube a L) := by
  intro x hx y hy s t hs ht hst i
  have h1 := hx i; have h2 := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have e : t = 1 - s := by linarith
  subst e
  constructor <;> nlinarith

/-- **Cubes and tapers.** -/
theorem pd_cubes_56f {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0) {ρ : E → ℝ} (hρc : ContinuousOn ρ (closure D))
    {cρ : ℝ} (hcρ : 0 < cρ) (hρ : ∀ y ∈ closure D, cρ ≤ ρ y) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ (L : ℝ) (_ : 0 < L) (I : Finset (Fin d → ℤ)) (ρm : (Fin d → ℤ) → ℝ) (χ : (Fin d → ℤ) → E → ℝ),
      (∀ k ∈ I, Taper.cube (fun i => L * k i) L ⊆ interior D) ∧
      volume.real (D \ ⋃ k ∈ I, cellK_56f L k) ≤ δ ∧
      (∀ k ∈ I, cρ ≤ ρm k ∧ ∀ y ∈ Taper.cube (fun i => L * k i) L, ρm k ≤ ρ y ∧ ρ y ≤ (1 + η) * ρm k) ∧
      (∀ k, IsTaper (χ k) ∧ tsupport (χ k) ⊆ interior (Taper.cube (fun i => L * k i) L) ∧ (∀ x, 0 ≤ χ k x ∧ χ k x ≤ 1) ∧
        (1 - η) * L ^ d ≤ ∫ x, χ k x ^ 2) := by
  classical
  have hDi : volume (interior D) = volume D := measure_congr (interior_ae_eq_of_null_frontier hfr)
  have hfin : volume (interior D) ≠ ⊤ := (hD.subset interior_subset).measure_lt_top.ne
  obtain ⟨K, hKD, hK, hKv⟩ : ∃ K ⊆ interior D, IsCompact K ∧ volume (interior D) < volume K + ENNReal.ofReal δ :=
    isOpen_interior.measurableSet.exists_isCompact_lt_add hfin (by simpa using hδ)
  obtain ⟨δ₀, hδ₀, hδs⟩ := hK.exists_cthickening_subset_open isOpen_interior hKD
  have hK' : IsCompact (cthickening δ₀ K) := hK.cthickening
  have huc := hK'.uniformContinuousOn_of_continuous (hρc.mono (hδs.trans (interior_subset.trans subset_closure)))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δu, hδu, hu⟩ := huc (η * cρ) (by positivity)
  set L := min δ₀ (δu / 2) / (Real.sqrt d + 1) with hLd
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hL : 0 < L := div_pos (lt_min hδ₀ (by positivity)) (by positivity)
  have hdL : Real.sqrt d * L ≤ min δ₀ (δu / 2) := by
    have h0 : 0 < min δ₀ (δu / 2) := lt_min hδ₀ (by positivity)
    simp only [L]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  set IS : Set (Fin d → ℤ) := {k | (cellK_56f (d := d) L k ∩ K).Nonempty} with hIS
  have hISf : IS.Finite := by
    have hB : Bornology.IsBounded (cthickening (Real.sqrt d * L) K) := hK.isBounded.cthickening
    have h := latSet_finite_56f (d := d) hL hB
    refine Set.Finite.of_finite_image (f := latPt_56f (d := d) L) (h.subset ?_) (latPt_injective_56f hL).injOn
    rintro _ ⟨k, ⟨y, hy, hyK⟩, rfl⟩
    refine ⟨mem_cthickening_of_dist_le _ y _ _ hyK ?_, k, rfl⟩
    have : cellPt_56f L y = latPt_56f L k := hy
    rw [← this]; exact dist_cellPt_le_56f hL y
  have hcubeK : ∀ k ∈ IS, Taper.cube (fun i => L * k i) L ⊆ cthickening δ₀ K := by
    rintro k ⟨y, hy, hyK⟩ x hx
    exact mem_cthickening_of_dist_le x y _ _ hyK ((cube_dist_56f hL hx (cellK_sub_56f hL k hy)).trans (hdL.trans (min_le_left _ _)))
  have hcubeD : ∀ k ∈ IS, Taper.cube (fun i => L * k i) L ⊆ closure D := fun k hk =>
    (hcubeK k hk).trans (hδs.trans (interior_subset.trans subset_closure))
  have hmin : ∀ k, ∃ m : ℝ, k ∈ IS → cρ ≤ m ∧ ∀ y ∈ Taper.cube (fun i => L * k i) L, m ≤ ρ y ∧ ρ y ≤ (1 + η) * m := by
    intro k
    by_cases hk : k ∈ IS
    · obtain ⟨y, hy, hyK⟩ := id hk
      have hy' := cellK_sub_56f hL k hy
      obtain ⟨z, hz, hzm⟩ := (isCompact_cube (fun i => L * k i) L).exists_isMinOn ⟨y, hy'⟩ (hρc.mono (hcubeD k hk))
      refine ⟨ρ z, fun _ => ⟨hρ z (hcubeD k hk hz), fun w hw => ⟨hzm hw, ?_⟩⟩⟩
      have h1 := hu w (hcubeK k hk hw) z (hcubeK k hk hz) (lt_of_le_of_lt ((cube_dist_56f hL hw hz).trans (hdL.trans (min_le_right _ _))) (by linarith))
      rw [Real.dist_eq] at h1
      have h2 := (abs_lt.1 h1).2
      have h3 := hρ z (hcubeD k hk hz)
      nlinarith
    · exact ⟨0, fun h => absurd h hk⟩
  choose ρm hρm using hmin
  have htap : ∀ k : Fin d → ℤ, ∃ χ : E → ℝ, IsTaper χ ∧ tsupport χ ⊆ interior (Taper.cube (fun i => L * k i) L) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (1 - η) * L ^ d ≤ ∫ x, χ x ^ 2 := by
    intro k
    have hcb := isCompact_cube (fun i => L * (k i : ℝ)) L
    obtain ⟨χ, h1, h2, h3, h4⟩ := TaperChristoffel.exists_taper_interior hcb.isBounded ((convex_cube_56f (fun i => L * (k i : ℝ)) L).addHaar_frontier volume)
      (ε := η * L ^ d) (by positivity)
    refine ⟨χ, h1, h2, h3, le_trans ?_ h4⟩
    have h5 : L ^ d ≤ (volume (closure (Taper.cube (fun i => L * (k i : ℝ)) L))).toReal := by
      have h6 : volume (cellK_56f (d := d) L k) ≤ volume (closure (Taper.cube (fun i => L * (k i : ℝ)) L)) :=
        measure_mono ((cellK_sub_56f hL k).trans subset_closure)
      rw [cellK_vol_56f hL] at h6
      have := ENNReal.toReal_mono (hcb.closure.measure_lt_top).ne h6
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  choose χ hχ using htap
  refine ⟨L, hL, hISf.toFinset, ρm, χ, fun k hk => ?_, ?_, fun k hk => hρm k (hISf.mem_toFinset.1 hk), hχ⟩
  · exact (hcubeK k (hISf.mem_toFinset.1 hk)).trans hδs
  · have hKU : K ⊆ ⋃ k ∈ hISf.toFinset, cellK_56f (d := d) L k := by
      intro y hy
      rw [mem_iUnion₂]
      refine ⟨fun i => ⌊y i / L⌋, hISf.mem_toFinset.2 ⟨y, rfl, hy⟩, rfl⟩
    have h1 : volume (D \ ⋃ k ∈ hISf.toFinset, cellK_56f (d := d) L k) ≤ ENNReal.ofReal δ := by
      calc volume (D \ ⋃ k ∈ hISf.toFinset, cellK_56f (d := d) L k) ≤ volume (D \ K) := measure_mono (sdiff_subset_sdiff_right hKU)
        _ ≤ volume (interior D \ K) := by
            refine measure_mono_ae ?_
            filter_upwards [(interior_ae_eq_of_null_frontier hfr).mem_iff] with y hy h2
            exact ⟨hy.2 h2.1, h2.2⟩
        _ = volume (interior D) - volume K := measure_sdiff hKD hK.isClosed.measurableSet.nullMeasurableSet hK.measure_lt_top.ne
        _ ≤ ENNReal.ofReal δ := by rw [tsub_le_iff_left]; exact hKv.le
    exact ENNReal.toReal_le_of_le_ofReal hδ.le h1

end MLEJets.DensityR56f
