import Mathlib
import AsymptoticStats.RandomDesign

/-!
# The two random designs of `prop:quad` (class 1)

Paper: `part1.tex`, proof of Proposition `prop:quad`, paragraph "Designs".

* Design (II), stratified points (`strat_fill_distance`): with one point in each cube `Q_j = h(j + [0,1)^d)` contained
  in `D`, on a compact `K ⊆ D°` and for `h` small, every `y ∈ K` is within `√d h` of a design point. Deterministic: it
  holds for every realization.
* Design (I), independent points (`iid_fill_ae`): for `n` i.i.d. points with a density `≥ c > 0` on `D` and a compact
  `K ⊆ D°`, there is `L` such that, almost surely, eventually every `y ∈ K` is within `2 r_n` of one of the first
  `n` points, `r_n = (L log n/n)^{1/d}` (the radius of `AsymptoticStats.RandomDesign`), so the fill distance on `K` is
  `n^{-1/d + o(1)}` (`log_radius_div_log`). The proof is the paper's: a net of `K` at scale `r_n` with `O(n)` points
  (`AsymptoticStats.exists_finite_net`), the binomial tail `cnt_lower` for each ball, a union bound `O(n^{-2})`,
  and Borel–Cantelli (`MeasureTheory.ae_eventually_notMem`). `iid_fill_ae_seq` is the version for a countable exhausting
  sequence of compacts.
-/

open MeasureTheory ProbabilityTheory Real Set Metric Filter Topology Module
open scoped ENNReal

namespace AsymptoticStats.RandomDesign

open AsymptoticStats

variable {d : ℕ}

/-! ### Design (II) -/

/-- The cube `Q_j = h(j + [0,1)^d)`. -/
def cube (h : ℝ) (j : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, h * j i ≤ x i ∧ x i < h * (j i + 1)}

/-- Two points of one cube are at most `√d h` apart. -/
theorem dist_le_of_mem_cube {h : ℝ} (hh : 0 < h) {j : Fin d → ℤ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ cube h j) (hy : y ∈ cube h j) : dist x y ≤ Real.sqrt d * h := by
  rw [EuclideanSpace.dist_eq]
  have hb : ∀ i, dist (x i) (y i) ^ 2 ≤ h ^ 2 := by
    intro i
    obtain ⟨hx1, hx2⟩ := hx i
    obtain ⟨hy1, hy2⟩ := hy i
    rw [Real.dist_eq, sq_abs]
    have : |x i - y i| ≤ h := by rw [abs_le]; constructor <;> nlinarith
    nlinarith [abs_nonneg (x i - y i), sq_abs (x i - y i)]
  calc Real.sqrt (∑ i, dist (x i) (y i) ^ 2) ≤ Real.sqrt (∑ _i : Fin d, h ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hb i)
    _ = Real.sqrt d * h := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hh.le]

/-- Every point lies in the cube of index `⌊x/h⌋`. -/
theorem mem_cube_floor {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ cube h (fun i => ⌊x i / h⌋) := by
  intro i
  constructor
  · have := Int.floor_le (x i / h)
    rw [le_div_iff₀ hh] at this; linarith
  · have := Int.lt_floor_add_one (x i / h)
    rw [div_lt_iff₀ hh] at this; linarith

/-- **Design (II): fill distance.** Let `K ⊆ D°` be compact. There is `h₀ > 0` such that for `0 < h < h₀` and every
choice `T j ∈ Q_j` of one point in each cube `Q_j ⊆ D`, every `y ∈ K` lies in a cube `Q_j ⊆ D` with
`|y - T j| ≤ √d h`. -/
theorem strat_fill_distance {D K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ interior D) :
    ∃ h₀ > 0, ∀ h, 0 < h → h < h₀ → ∀ T : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d),
      (∀ j, cube h j ⊆ D → T j ∈ cube h j) →
      ∀ y ∈ K, ∃ j, cube h j ⊆ D ∧ dist y (T j) ≤ Real.sqrt d * h := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open isOpen_interior hKD
  refine ⟨δ / (Real.sqrt d + 1), by positivity, fun h hh hh0 T hT y hy => ?_⟩
  set j : Fin d → ℤ := fun i => ⌊y i / h⌋
  have hyj := mem_cube_floor hh y
  have hsd : Real.sqrt d * h ≤ δ := by
    rw [lt_div_iff₀ (by positivity)] at hh0
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  have hcube : cube h j ⊆ D := by
    intro x hx
    have h1 : x ∈ closedBall y (Real.sqrt d * h) := by
      rw [mem_closedBall]; exact dist_le_of_mem_cube hh hx hyj
    exact interior_subset (hsub (cthickening_mono hsd K (closedBall_subset_cthickening hy _ h1)))
  exact ⟨j, hcube, dist_le_of_mem_cube hh hyj (hT j hcube)⟩

/-! ### Design (I) -/

/-- **Design (I): fill distance, almost surely.** Let `X 0, X 1, …` be independent points of `ℝ^d` with common law
`ν ≥ c vol|_D`, `c > 0`, and `K ⊆ D°` compact. There is `L > 0` such that almost surely, for all large `n`, every
`y ∈ K` is within `2 r_n` of one of `X 0, …, X (n-1)`, `r_n = (L log n/n)^{1/d}`. -/
theorem iid_fill_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hd : d ≠ 0)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hlaw : ∀ i, P.map (X i) = ν)
    {c : ℝ} (hc : 0 < c) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ν)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ interior D) :
    ∃ L > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ y ∈ K, ∃ i < n, dist y (X i ω) ≤ 2 * radius d L n := by
  have hvb := vb_pos d
  set L : ℝ := 24 / (c * vb d) with hL
  have hL0 : 0 < L := by positivity
  refine ⟨L, hL0, ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set R' := max R 0
  have hKR : K ⊆ closedBall 0 R' := hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open isOpen_interior hKD
  set r : ℕ → ℝ := radius d L
  -- eventually: `0 < r_n ≤ min δ 1`, `L log n ≥ 1`, `n ≥ 2`
  have hev : ∀ᶠ n : ℕ in atTop, 0 < r n ∧ r n ≤ min δ 1 ∧ 1 ≤ L * Real.log n ∧ 2 ≤ n := by
    have h1 := (tendsto_radius hd L).eventually (ge_mem_nhds (lt_min hδ one_pos))
    have h2 : ∀ᶠ n : ℕ in atTop, 1 ≤ L * Real.log n := by
      have : Tendsto (fun n : ℕ => L * Real.log n) atTop atTop :=
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hL0
      exact this.eventually_ge_atTop 1
    filter_upwards [h1, h2, eventually_ge_atTop 2] with n hn1 hn2 hn3
    refine ⟨?_, hn1, hn2, hn3⟩
    have : 0 < L * Real.log n / n := by
      have : (1 : ℝ) < n := by exact_mod_cast hn3
      have := Real.log_pos this
      positivity
    exact rpow_pos_of_pos this _
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  -- nets
  have hnet : ∀ n, ∃ Z : Finset (EuclideanSpace ℝ (Fin d)), N0 ≤ n →
      ((Z : Set _) ⊆ K ∧ (∀ x ∈ K, ∃ y ∈ Z, dist x y ≤ r n) ∧
        (Z.card : ℝ) ≤ (1 + 2 * R' / r n) ^ d) := by
    intro n
    by_cases hn : N0 ≤ n
    · obtain ⟨Z, h1, h2, h3⟩ := exists_finite_net (le_max_right R 0) (hN0 n hn).1 hKR
      refine ⟨Z, fun _ => ⟨h1, h2, ?_⟩⟩
      simpa [finrank_euclideanSpace_fin] using h3
    · exact ⟨∅, fun h => absurd h hn⟩
  choose Z hZ using hnet
  set μn : ℕ → ℝ := fun n => n * (c * (r n ^ d * vb d)) with hμn
  set B : ℕ → Set Ω := fun n =>
    if N0 ≤ n then ⋃ z ∈ Z n, {ω | cnt X n (closedBall z (r n)) ω ≤ μn n / 2} else ∅ with hB
  set C : ℝ := (1 + 2 * R') ^ d
  have hbound : ∀ n, P (B n) ≤ ENNReal.ofReal (C / (n : ℝ) ^ 2) := by
    intro n
    by_cases hn : N0 ≤ n
    · obtain ⟨hr0, hr1, hlog, hn2⟩ := hN0 n hn
      obtain ⟨hZK, -, hcard⟩ := hZ n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hrd : r n ^ d = L * Real.log n / n := radius_pow hd hL0.le n
      have hμ : μn n = 24 * Real.log n := by
        simp only [hμn, hrd, hL]; field_simp
      -- each ball
      have hball : ∀ z ∈ Z n, P {ω | cnt X n (closedBall z (r n)) ω ≤ μn n / 2} ≤
          ENNReal.ofReal (((n : ℝ) ^ 3)⁻¹) := by
        intro z hz
        have hzK : z ∈ K := hZK hz
        have hBD : closedBall z (r n) ⊆ D := fun x hx => interior_subset
          (hsub (cthickening_mono (hr1.trans (min_le_left _ _)) K (closedBall_subset_cthickening hzK _ hx)))
        have hνB : c * (r n ^ d * vb d) ≤ ν.real (closedBall z (r n)) := by
          have h1 := hlow (closedBall z (r n))
          rw [smul_apply, Measure.restrict_apply measurableSet_closedBall,
            inter_eq_left.mpr hBD, smul_eq_mul] at h1
          have h2 := ENNReal.toReal_mono (measure_ne_top ν _) h1
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h2
          rw [← volume_real_closedBall z hr0.le]
          exact h2
        have hcl := cnt_lower hind hm hlaw n measurableSet_closedBall (μ := μn n) (by positivity)
          (by simp only [hμn]; exact mul_le_mul_of_nonneg_left hνB hn0.le)
        rw [← ofReal_measureReal]
        refine ENNReal.ofReal_le_ofReal (hcl.trans (le_of_eq ?_))
        rw [hμ, show -(24 * Real.log n) / 8 = ((3 : ℕ) : ℝ) * (-Real.log n) by push_cast; ring,
          Real.exp_natCast_mul, Real.exp_neg, Real.exp_log hn0, inv_pow]
      simp only [hB, ite_eq_left hn]
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum hball).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcardn : ((Z n).card : ℝ) ≤ C * n := by
        refine hcard.trans ?_
        have h1 : 1 + 2 * R' / r n ≤ (1 + 2 * R') / r n := by
          rw [le_div_iff₀ hr0, add_mul, div_mul_cancel₀ _ hr0.ne']
          have := hr1.trans (min_le_right _ _)
          have : 0 ≤ R' := le_max_right _ _
          nlinarith
        calc (1 + 2 * R' / r n) ^ d ≤ ((1 + 2 * R') / r n) ^ d :=
              pow_le_pow_left₀ (by have : 0 ≤ R' := le_max_right _ _; positivity) h1 d
          _ = C / r n ^ d := by rw [div_pow]
          _ ≤ C * n := by
              rw [hrd, div_le_iff₀ (by positivity)]
              have hC : 0 ≤ C := by have : 0 ≤ R' := le_max_right _ _; positivity
              calc C = C * 1 := (mul_one C).symm
                _ ≤ C * (L * Real.log n) := mul_le_mul_of_nonneg_left hlog hC
                _ = C * n * (L * Real.log n / n) := by field_simp
      calc ((Z n).card : ℝ≥0∞) * ENNReal.ofReal (((n : ℝ) ^ 3)⁻¹)
          = ENNReal.ofReal ((Z n).card * ((n : ℝ) ^ 3)⁻¹) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (C / (n : ℝ) ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc ((Z n).card : ℝ) * ((n : ℝ) ^ 3)⁻¹ ≤ C * n * ((n : ℝ) ^ 3)⁻¹ := by gcongr
              _ = C / (n : ℝ) ^ 2 := by field_simp
    · simp [hB, ite_eq_right hn]
  have hsum : ∑' n, P (B n) ≠ ∞ := by
    have hs : Summable fun n : ℕ => C / (n : ℝ) ^ 2 := by
      have := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C
      simpa [div_eq_mul_inv] using this
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by have : 0 ≤ R' := le_max_right _ _; positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop N0] with n hnB hn y hy
  obtain ⟨hr0, -, -, hn2⟩ := hN0 n hn
  obtain ⟨-, hcov, -⟩ := hZ n hn
  obtain ⟨z, hz, hyz⟩ := hcov y hy
  simp only [hB, ite_eq_left hn, mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnB
  have hpos : 0 < cnt X n (closedBall z (r n)) ω :=
    lt_of_le_of_lt (by simp only [hμn]; positivity) (hnB z hz)
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hXi : X i ω ∈ closedBall z (r n) := by
    by_contra hc'
    exact hne (Set.indicator_of_notMem hc' _)
  refine ⟨i, Finset.mem_range.mp hi, ?_⟩
  calc dist y (X i ω) ≤ dist y z + dist z (X i ω) := dist_triangle _ _ _
    _ ≤ r n + r n := add_le_add hyz (by rw [dist_comm]; exact mem_closedBall.mp hXi)
    _ = 2 * radius d L n := by ring

/-- `iid_fill_ae` for a countable family of compacts `K m ⊆ D°` (an exhausting sequence): almost surely, for every
`m`, eventually every point of `K m` is within `2 r_n` of the design (with `L` depending on nothing but `c`, `d`). -/
theorem iid_fill_ae_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hd : d ≠ 0)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hlaw : ∀ i, P.map (X i) = ν)
    {c : ℝ} (hc : 0 < c) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ν)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ m, IsCompact (K m)) (hKD : ∀ m, K m ⊆ interior D) :
    ∀ᵐ ω ∂P, ∀ m, ∃ L > 0, ∀ᶠ n in atTop, ∀ y ∈ K m, ∃ i < n, dist y (X i ω) ≤ 2 * radius d L n := by
  rw [ae_all_iff]
  intro m
  obtain ⟨L, hL, h⟩ := iid_fill_ae hd hind hm hlaw hc hlow (hK m) (hKD m)
  filter_upwards [h] with ω hω using ⟨L, hL, hω⟩

/-- The fill distance `2 r_n` is `n^{-1/d + o(1)}`: `log(2 r_n)/log n → -1/d`. -/
theorem log_radius_div_log (hd : d ≠ 0) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun n : ℕ => Real.log (2 * radius d L n) / Real.log n) atTop (𝓝 (-(1 / (d : ℝ)))) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  -- `log(2 r_n) = log 2 + (log L + log log n - log n)/d`
  have hform : ∀ᶠ n : ℕ in atTop, Real.log (2 * radius d L n) / Real.log n =
      Real.log 2 / Real.log n + (Real.log L / Real.log n + Real.log (Real.log n) / Real.log n - 1) / d := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hn0 : (0 : ℝ) < n := by linarith
    have hl : 0 < Real.log n := Real.log_pos hn1
    have hll : 0 < Real.log n := hl
    have hx : 0 < L * Real.log n / n := by positivity
    unfold radius
    rw [Real.log_mul (by norm_num) (rpow_pos_of_pos hx _).ne', Real.log_rpow hx,
      Real.log_div (by positivity) hn0.ne', Real.log_mul hL.ne' hl.ne']
    field_simp
  rw [tendsto_congr' hform]
  have h0 : ∀ a : ℝ, Tendsto (fun n : ℕ => a / Real.log n) atTop (𝓝 0) := fun a =>
    tendsto_const_nhds.div_atTop hlog
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := (this.comp hlog)
    refine h2.congr fun n => ?_
    simp
  have := (h0 (Real.log 2)).add (((h0 (Real.log L)).add hll).sub_const 1 |>.div_const (d : ℝ))
  convert this using 2
  ring

end AsymptoticStats.RandomDesign
