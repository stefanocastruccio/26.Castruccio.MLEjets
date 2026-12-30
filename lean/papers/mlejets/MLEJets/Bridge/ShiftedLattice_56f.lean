import MLEJets.Bridge.StratCells_53i

/-!
# Riemann sums over the shifted lattice `s(ℤ^d + ½)`

Paper: `supp/part2.tex`, `prop:densitycounter` ("both point sets are equidistributed on their parts").

* `latPt_56f s k = s(k + ½)`, `latSet_56f s A = s(ℤ^d + ½) ∩ A`; finite for bounded `A`, `s > 0`.
* **`lat_sum_tendsto_56f`**: `s^d ∑_{t ∈ s(ℤ^d+½) ∩ A} g(t) → ∫_A g` as `s → 0+`, for bounded measurable `A` with
  `|∂A| = 0` and `g` bounded and continuous.
* `lat_card_tendsto_56f`: `s^d #{s(ℤ^d+½) ∩ A} → |A|`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal

namespace MLEJets.DensCounterR56f

open MLEJets.StratInfoR53i AsymptoticStats.RandomDesign

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The point `s(k + ½)` of the shifted lattice. -/
def latPt_56f (s : ℝ) (k : Fin d → ℤ) : E := WithLp.toLp 2 fun i => s * ((k i : ℝ) + 1 / 2)

/-- The points of `s(ℤ^d + ½)` in `A`. -/
def latSet_56f (s : ℝ) (A : Set E) : Set E := {t | t ∈ A ∧ ∃ k : Fin d → ℤ, t = latPt_56f s k}

lemma latPt_apply_56f (s : ℝ) (k : Fin d → ℤ) (i : Fin d) : latPt_56f s k i = s * ((k i : ℝ) + 1 / 2) := rfl

/-- The lattice point of the cell of `x`. -/
def cellPt_56f (s : ℝ) (x : E) : E := latPt_56f s fun i => ⌊x i / s⌋

lemma abs_cellPt_sub_le_56f {s : ℝ} (hs : 0 < s) (x : E) (i : Fin d) : |cellPt_56f s x i - x i| ≤ s / 2 := by
  have h1 := Int.floor_le (x i / s)
  have h2 := Int.lt_floor_add_one (x i / s)
  rw [le_div_iff₀ hs] at h1
  rw [div_lt_iff₀ hs] at h2
  simp only [cellPt_56f, latPt_apply_56f]
  rw [abs_le]; constructor <;> nlinarith

lemma dist_cellPt_le_56f {s : ℝ} (hs : 0 < s) (x : E) : dist (cellPt_56f s x) x ≤ Real.sqrt d * s := by
  rw [EuclideanSpace.dist_eq]
  calc Real.sqrt (∑ i, dist (cellPt_56f s x i) (x i) ^ 2) ≤ Real.sqrt (∑ _i : Fin d, s ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_cellPt_sub_le_56f hs x i).trans (by linarith)) 2
    _ = Real.sqrt d * s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d),
          Real.sqrt_sq hs.le]

lemma latPt_injective_56f {s : ℝ} (hs : 0 < s) : Function.Injective (latPt_56f (d := d) s) := by
  intro k l h
  funext i
  have h1 := congrArg (fun v : E => v i) h
  simp only [latPt_apply_56f] at h1
  have := mul_left_cancel₀ hs.ne' h1
  exact_mod_cast (by linarith : (k i : ℝ) = l i)

lemma cellPt_eq_iff_56f {s : ℝ} (hs : 0 < s) (x : E) (k : Fin d → ℤ) : cellPt_56f s x = latPt_56f s k ↔ x ∈ cube s k := by
  constructor
  · intro h
    have := latPt_injective_56f hs h
    rw [← this]; exact mem_cube_floor hs x
  · intro h
    refine congrArg (latPt_56f s) (funext fun i => ?_)
    have h1 := h i
    rw [Int.floor_eq_iff, le_div_iff₀ hs, div_lt_iff₀ hs]
    constructor <;> nlinarith [h1.1, h1.2]

lemma latSet_finite_56f {s : ℝ} (hs : 0 < s) {A : Set E} (hA : Bornology.IsBounded A) : (latSet_56f s A).Finite := by
  have hB : Bornology.IsBounded (cthickening (Real.sqrt d * s) A) := hA.cthickening
  refine ((stratCells_finite_53i hB hs).image (latPt_56f s)).subset ?_
  rintro t ⟨htA, k, rfl⟩
  refine ⟨k, fun y hy => ?_, rfl⟩
  refine mem_cthickening_of_dist_le y (latPt_56f s k) _ _ htA ?_
  rw [dist_comm, ← (cellPt_eq_iff_56f hs y k).2 hy]
  exact dist_cellPt_le_56f hs y

lemma measurable_cellPt_56f (s : ℝ) : Measurable (cellPt_56f (d := d) s) := by
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => ?_)
  have h1 : Measurable fun x : E => x i / s := by fun_prop
  have h2 : Measurable fun x : E => ((⌊x i / s⌋ : ℤ) : ℝ) :=
    (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (Int.measurable_floor.comp h1)
  exact (h2.add_const _).const_mul s

/-- `∫ (1_A g)(cell point of x) dx = s^d ∑_{t ∈ s(ℤ^d+½) ∩ A} g(t)`. -/
lemma integral_cell_56f {s : ℝ} (hs : 0 < s) {A : Set E} (hA : Bornology.IsBounded A) (g : E → ℝ) :
    ∫ x : E, A.indicator g (cellPt_56f s x) = s ^ d * ∑ t ∈ (latSet_finite_56f hs hA).toFinset, g t := by
  classical
  set S := (latSet_finite_56f hs hA).toFinset with hS
  have hmem : ∀ t, t ∈ S ↔ t ∈ latSet_56f s A := fun t => Set.Finite.mem_toFinset _
  have e : (fun x : E => A.indicator g (cellPt_56f s x)) =
      fun x => ∑ t ∈ S, (cellPt_56f s ⁻¹' {t}).indicator (fun _ => g t) x := by
    funext x
    by_cases hx : cellPt_56f s x ∈ A
    · have hxS : cellPt_56f s x ∈ S := (hmem _).2 ⟨hx, _, rfl⟩
      rw [Finset.sum_eq_single_of_mem _ hxS, Set.indicator_of_mem hx, Set.indicator_of_mem (by simp)]
      intro t _ ht
      exact Set.indicator_of_notMem (by simpa using Ne.symm ht) _
    · rw [Set.indicator_of_notMem hx, Finset.sum_eq_zero]
      intro t ht
      refine Set.indicator_of_notMem (fun h => hx ?_) _
      rw [show cellPt_56f s x = t by simpa using h]
      exact ((hmem t).1 ht).1
  have hvol : ∀ t ∈ S, volume (cellPt_56f s ⁻¹' {t}) = ENNReal.ofReal (s ^ d) := by
    intro t ht
    obtain ⟨-, k, rfl⟩ := (hmem t).1 ht
    rw [← volume_cube_53i hs k]
    congr 1; ext x
    simpa using cellPt_eq_iff_56f hs x k
  have hmeas : ∀ t : E, MeasurableSet (cellPt_56f s ⁻¹' {t}) := fun t =>
    measurable_cellPt_56f s (measurableSet_singleton t)
  rw [e, integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [integral_indicator_const _ (hmeas t), Measure.real, hvol t ht, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  · intro t ht
    exact (integrable_indicator_iff (hmeas t)).2 (integrableOn_const (by rw [hvol t ht]; exact ENNReal.ofReal_ne_top))

/-- **Riemann sums over the shifted lattice**: `s^d ∑_{t ∈ s(ℤ^d+½) ∩ A} g(t) → ∫_A g` as `s → 0+`. -/
theorem lat_sum_tendsto_56f {A : Set E} (hA : Bornology.IsBounded A) (hAm : MeasurableSet A)
    (hfr : volume (frontier A) = 0) {g : E → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n) (hs0 : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => s n ^ d * ∑ᶠ t ∈ latSet_56f (s n) A, g t) atTop (𝓝 (∫ x in A, g x)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set B := cthickening (Real.sqrt d * 1) A
  have hBb : Bornology.IsBounded B := hA.cthickening
  have hBm : MeasurableSet B := isClosed_cthickening.measurableSet
  have hlim : Tendsto (fun n => ∫ x : E, A.indicator g (cellPt_56f (s n) x)) atTop (𝓝 (∫ x, A.indicator g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (B.indicator fun _ => M) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n =>
        ((hg.measurable.indicator hAm).comp (measurable_cellPt_56f (s n))).aestronglyMeasurable
    · filter_upwards [hs, hs0.eventually_le_const one_pos] with n hn hn1
      refine Eventually.of_forall fun x => ?_
      by_cases hx : cellPt_56f (s n) x ∈ A
      · have hxB : x ∈ B := by
          refine mem_cthickening_of_dist_le x _ _ _ hx ?_
          rw [dist_comm]
          exact (dist_cellPt_le_56f hn x).trans (mul_le_mul_of_nonneg_left hn1 (Real.sqrt_nonneg _))
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxB]; exact hM _
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hM0) _
    · exact (integrable_indicator_iff hBm).2 (integrableOn_const hBb.measure_lt_top.ne)
    · have : ∀ᵐ x : E, x ∉ frontier A := measure_eq_zero_iff_ae_notMem.1 hfr
      filter_upwards [this] with x hx
      have hc : Tendsto (fun n => cellPt_56f (s n) x) atTop (𝓝 x) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
          (hs.mono fun n hn => dist_cellPt_le_56f hn x) ?_
        simpa using hs0.const_mul (Real.sqrt d)
      by_cases hxi : x ∈ interior A
      · have hev : ∀ᶠ n in atTop, cellPt_56f (s n) x ∈ interior A := hc.eventually (isOpen_interior.mem_nhds hxi)
        rw [Set.indicator_of_mem (interior_subset hxi)]
        refine ((hg.tendsto x).comp hc).congr' (hev.mono fun n hn => ?_)
        exact (Set.indicator_of_mem (interior_subset hn) g).symm
      · have hxc : x ∈ (closure A)ᶜ := fun h => hx ⟨h, hxi⟩
        have hev : ∀ᶠ n in atTop, cellPt_56f (s n) x ∈ (closure A)ᶜ :=
          hc.eventually (isClosed_closure.isOpen_compl.mem_nhds hxc)
        rw [Set.indicator_of_notMem fun h => hxc (subset_closure h)]
        refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
        exact (Set.indicator_of_notMem (fun h => hn (subset_closure h)) g).symm
  rw [integral_indicator hAm] at hlim
  refine hlim.congr' (hs.mono fun n hn => ?_)
  show _ = s n ^ d * ∑ᶠ t ∈ latSet_56f (s n) A, g t
  rw [integral_cell_56f hn hA, finsum_mem_eq_finite_toFinset_sum _ (latSet_finite_56f hn hA)]

/-- `s^d #{s(ℤ^d+½) ∩ A} → |A|`. -/
theorem lat_card_tendsto_56f {A : Set E} (hA : Bornology.IsBounded A) (hAm : MeasurableSet A)
    (hfr : volume (frontier A) = 0) {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n) (hs0 : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => s n ^ d * ((latSet_56f (s n) A).ncard : ℝ)) atTop (𝓝 (volume A).toReal) := by
  have h := lat_sum_tendsto_56f hA hAm hfr (g := fun _ => 1) continuous_const (M := 1) (by simp) hs hs0
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  refine h.congr' (hs.mono fun n hn => ?_)
  rw [finsum_mem_eq_finite_toFinset_sum _ (latSet_finite_56f hn hA), Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card _ (latSet_finite_56f hn hA)]

end MLEJets.DensCounterR56f
