import MLEJets.Bridge.DensityUpper_56f
import GaussianLean.Approximation.LPRIsWeights

/-!
# `ass:nlequi` and a criterion by cell counts

Paper: `supp/part2.tex`, Assumption `ass:nlequi` and the proof of `prop:density`(d).

* **`AssNlequi_56f s D ρ m rr x`**: `ass:nlequi`, (E1)–(E2), with `m`, `P`, `G_x` as in `ass:nlregular`, `s = 2β`; designs of
  `K_n` locations with multiplicity.
* `CellEqui_56f`: for every `ε`, on cells of side `s_n ≤ εr_n` the counts are `≤ (ρ₊+ε)ns_n^d`, and `nρ(x)s_n^d(1+O(ε))` near `x`.
* `cells_sum_56f`: `|∑_jF(t_j) - c∫F|` for `F = 1_{B(x,r)}φ((·-x)/r)` from the cell counts.
* **`meso_sum_56f`**: `∑_{t∈B(x,r_n)}φ((t-x)/r_n) = nr_n^d{ρ(x)∫_{B₁}φ + o(1)}` uniformly on compacts;
  **`equi_E1a_56f`, `equi_E1b_56f`, `equi_E2_56f`**: (E1), (E2).

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Matrix Set Metric Module GaussianLean
open scoped ENNReal

namespace MLEJets.DensityR56f

open MLEJets.DensCounterR56f

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `G_o = |B₁|⁻¹∫_{B₁}PPᵀ`. -/
def Go_56f (d m : ℕ) : Matrix (MultiIdx d m) (MultiIdx d m) ℝ := fun α β =>
  (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
    ∫ u in closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, mono α u * mono β u

/-- `G_x = N_x⁻¹∑_{t∈B(x,r)}P((t-x)/r)P((t-x)/r)ᵀ`. -/
def Gx_56f (m : ℕ) {N : ℕ} (t : Fin N → E) (r : ℝ) (x : E) : Matrix (MultiIdx d m) (MultiIdx d m) ℝ :=
  ((ballIdx t r x).card : ℝ)⁻¹ • gramMat (scaledFeat d m t r x) (ballIdx t r x)

/-- **`ass:nlequi`** (mesoscopic equidistribution), `s = 2β`, `K_n` locations `x n` in `D` counted with multiplicity: `m` as in
`ass:nlregular`; `ρ` a continuous density on `D̄`, `ρ ≥ c_ρ > 0`; radii `r_n → 0`, `nr_n^d → ∞`, `r_n ≤ n^{-1/d+o(1)}`; (E1) on every
compact subset of `D°`, (E2) with `ρ₊ = max ρ`. -/
structure AssNlequi_56f (s : ℝ) (D : Set E) (ρ : E → ℝ) (m : ℕ) (rr : ℕ → ℝ) {Kn : ℕ → ℕ}
    (x : ∀ n : ℕ, Fin (Kn n) → E) : Prop where
  mem : ∀ n j, x n j ∈ D
  deg1 : max d 1 ≤ m
  deg2 : s < 2 * (m : ℝ) + 2 + d
  deg3 : 2 * (d : ℝ) / ((m : ℝ) + 1 + d) < 1 - d / s
  rho_cont : ContinuousOn ρ (closure D)
  rho_pos : ∃ cρ : ℝ, 0 < cρ ∧ ∀ y ∈ closure D, cρ ≤ ρ y
  rho_int : ∫ y in D, ρ y = 1
  r_pos : ∀ᶠ n in atTop, 0 < rr n
  r_lim : Tendsto rr atTop (𝓝 0)
  r_many : Tendsto (fun n => (Kn n : ℝ) * rr n ^ d) atTop atTop
  r_rate : ∀ δ > 0, ∀ᶠ n in atTop, rr n ≤ (Kn n : ℝ) ^ (-(1 / (d : ℝ)) + δ)
  E1a : ∀ K : Set E, IsCompact K → K ⊆ interior D → ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
    |((ballIdx (x n) (rr n) y).card : ℝ) / (Kn n * ρ y * volume.real (closedBall (0 : E) (rr n))) - 1| ≤ ε
  E1b : ∀ K : Set E, IsCompact K → K ⊆ interior D → ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K, ∀ α β : MultiIdx d m,
    |Gx_56f m (x n) (rr n) y α β - Go_56f d m α β| ≤ ε
  E2 : BallCount_56f x rr (sSup (ρ '' closure D))

/-! ### Cell counts -/

/-- The number of locations in the cell (side `s`) of `y`. -/
def cellCnt_56f {N : ℕ} (t : Fin N → E) (s : ℝ) (y : E) : ℕ :=
  by classical exact (Finset.univ.filter fun j => cellPt_56f s (t j) = cellPt_56f s y).card

/-- Equidistribution over cells of side `≤ εr_n`. -/
def CellEqui_56f (D : Set E) (ρ : E → ℝ) (ρp : ℝ) (rr : ℕ → ℝ) {Kn : ℕ → ℕ} (x : ∀ n : ℕ, Fin (Kn n) → E) : Prop :=
  ∀ ε > 0, ∃ s : ℕ → ℝ, (∀ᶠ n in atTop, 0 < s n ∧ s n ≤ ε * rr n ∧
      ∀ y, (cellCnt_56f (x n) (s n) y : ℝ) ≤ (ρp + ε) * (Kn n * s n ^ d)) ∧
    ∀ K : Set E, IsCompact K → K ⊆ interior D → ∀ᶠ n in atTop, ∀ z ∈ K, ∀ y, dist y z ≤ rr n →
      |(cellCnt_56f (x n) (s n) y : ℝ) - Kn n * ρ z * s n ^ d| ≤ ε * (Kn n * s n ^ d)

lemma cell_meas_56f (s : ℝ) (t : E) : MeasurableSet {y : E | cellPt_56f s t = cellPt_56f s y} := by
  have : {y : E | cellPt_56f s t = cellPt_56f s y} = cellPt_56f s ⁻¹' {cellPt_56f s t} := by
    ext y; simp [eq_comm]
  rw [this]; exact measurable_cellPt_56f s (measurableSet_singleton _)

lemma cell_vol_56f {s : ℝ} (hs : 0 < s) (t : E) : volume {y : E | cellPt_56f s t = cellPt_56f s y} = ENNReal.ofReal (s ^ d) := by
  rw [← MLEJets.StratInfoR53i.volume_cube_53i hs fun i => ⌊t i / s⌋]
  congr 1; ext y
  rw [Set.mem_ofPred_eq, eq_comm]
  exact cellPt_eq_iff_56f hs y _

lemma cell_dist_56f {s : ℝ} (hs : 0 < s) {t y : E} (h : cellPt_56f s t = cellPt_56f s y) : dist t y ≤ 2 * Real.sqrt d * s := by
  have h1 := dist_cellPt_le_56f hs t
  have h2 := dist_cellPt_le_56f hs y
  rw [← h] at h2
  calc dist t y ≤ dist t (cellPt_56f s t) + dist (cellPt_56f s t) y := dist_triangle _ _ _
    _ ≤ _ := by rw [dist_comm t]; linarith

/-- `∑_jF(t_j) = ∫ s^{-d}∑_j1[t_j in the cell of y]F(t_j)dy`. -/
lemma sum_eq_cell_56f {N : ℕ} (t : Fin N → E) {s : ℝ} (hs : 0 < s) (F : E → ℝ) :
    Integrable (fun y : E => ∑ j, {y : E | cellPt_56f s (t j) = cellPt_56f s y}.indicator (fun _ => (s ^ d)⁻¹ * F (t j)) y) ∧
    ∑ j, F (t j) = ∫ y : E, ∑ j, {y : E | cellPt_56f s (t j) = cellPt_56f s y}.indicator (fun _ => (s ^ d)⁻¹ * F (t j)) y := by
  have hi : ∀ j, Integrable ({y : E | cellPt_56f s (t j) = cellPt_56f s y}.indicator fun _ => (s ^ d)⁻¹ * F (t j)) := fun j =>
    (integrable_indicator_iff (cell_meas_56f s _)).2 (integrableOn_const (by rw [cell_vol_56f hs]; exact ENNReal.ofReal_ne_top))
  refine ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hi j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ (cell_meas_56f s _), Measure.real, cell_vol_56f hs, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **Sums over the design from cell counts.** -/
theorem cells_sum_56f {N : ℕ} (t : Fin N → E) {s : ℝ} (hs : 0 < s) {F W : E → ℝ} (hF : Integrable F) (hW : Integrable W)
    {a b c : ℝ} (hW0 : ∀ y, 0 ≤ W y) (hWF : ∀ z y, cellPt_56f s z = cellPt_56f s y → |F z - F y| ≤ W y)
    (ha : ∀ y, (cellCnt_56f t s y : ℝ) ≤ a * s ^ d)
    (hb : ∀ y, F y ≠ 0 → |(cellCnt_56f t s y : ℝ) - c * s ^ d| ≤ b * s ^ d) :
    |∑ j, F (t j) - c * ∫ y, F y| ≤ a * (∫ y, W y) + b * ∫ y, |F y| := by
  classical
  obtain ⟨hi, he⟩ := sum_eq_cell_56f t hs F
  rw [he, ← integral_const_mul, ← integral_sub hi (hF.const_mul c), ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hW.const_mul a) (hF.abs.const_mul b)]
  refine (abs_integral_le_integral_abs).trans (integral_mono (hi.sub (hF.const_mul c)).abs
    ((hW.const_mul a).add (hF.abs.const_mul b)) fun y => ?_)
  have hsd : 0 < s ^ d := by positivity
  have hcnt : (cellCnt_56f t s y : ℝ) = ∑ j, if cellPt_56f s (t j) = cellPt_56f s y then (1 : ℝ) else 0 := by
    unfold cellCnt_56f
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
  have e : ∑ j, {y : E | cellPt_56f s (t j) = cellPt_56f s y}.indicator (fun _ => (s ^ d)⁻¹ * F (t j)) y - c * F y =
      (s ^ d)⁻¹ * (∑ j, if cellPt_56f s (t j) = cellPt_56f s y then F (t j) - F y else 0) +
        (s ^ d)⁻¹ * (((cellCnt_56f t s y : ℝ) - c * s ^ d) * F y) := by
    have e1 : ∀ j, {y : E | cellPt_56f s (t j) = cellPt_56f s y}.indicator (fun _ => (s ^ d)⁻¹ * F (t j)) y =
        (s ^ d)⁻¹ * (if cellPt_56f s (t j) = cellPt_56f s y then F (t j) - F y else 0) +
        (s ^ d)⁻¹ * ((if cellPt_56f s (t j) = cellPt_56f s y then (1 : ℝ) else 0) * F y) := fun j => by
      by_cases h : cellPt_56f s (t j) = cellPt_56f s y
      · simp only [Set.indicator, Set.mem_ofPred_eq, h, ite_true]; ring
      · simp only [Set.indicator, Set.mem_ofPred_eq, h, ite_false]; ring
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
      ← hcnt]
    field_simp; ring
  show |_ - _| ≤ a * W y + b * |F y|
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (inv_pos.2 hsd)]
    have h1 : |∑ j, if cellPt_56f s (t j) = cellPt_56f s y then F (t j) - F y else 0| ≤ (cellCnt_56f t s y : ℝ) * W y := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hcnt, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : cellPt_56f s (t j) = cellPt_56f s y
      · simp only [h, ite_true, one_mul]; exact hWF _ _ h
      · simp [h]
    calc _ ≤ (s ^ d)⁻¹ * (a * s ^ d * W y) := mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_right (ha y) (hW0 y))) (by positivity)
      _ = a * W y := by field_simp
  · rw [abs_mul, abs_of_pos (inv_pos.2 hsd), abs_mul]
    by_cases h : F y = 0
    · simp [h]
    · calc _ ≤ (s ^ d)⁻¹ * (b * s ^ d * |F y|) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hb y h) (abs_nonneg _)) (by positivity)
        _ = b * |F y| := by field_simp

/-! ### The test functions `1_{B(x,r)}φ((·-x)/r)` -/

/-- `F(y) = φ((y-x)/r)1{|y-x| ≤ r}`. -/
def testF_56f (φ : E → ℝ) (r : ℝ) (x y : E) : ℝ := (closedBall (0 : E) 1).indicator φ (r⁻¹ • (y - x))

lemma mem_scaled_56f {r : ℝ} (hr : 0 < r) (x y : E) : r⁻¹ • (y - x) ∈ closedBall (0 : E) 1 ↔ dist y x ≤ r := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le, inv_mul_le_iff₀ hr, mul_one, dist_eq_norm]

lemma integral_scaled_56f {r : ℝ} (hr : 0 < r) (x : E) (g : E → ℝ) : ∫ y, g (r⁻¹ • (y - x)) = r ^ d * ∫ u, g u := by
  rw [integral_sub_right_eq_self (fun y => g (r⁻¹ • y)) x, Measure.integral_comp_inv_smul_of_nonneg _ _ hr.le,
    finrank_euclideanSpace_fin, smul_eq_mul]

lemma integrable_scaled_56f {r : ℝ} (hr : 0 < r) (x : E) {g : E → ℝ} (hg : Integrable g) :
    Integrable fun y => g (r⁻¹ • (y - x)) :=
  (hg.comp_smul (inv_pos.2 hr).ne').comp_sub_right x

lemma sum_testF_56f {N : ℕ} (t : Fin N → E) {r : ℝ} (hr : 0 < r) (x : E) (φ : E → ℝ) :
    ∑ j, testF_56f φ r x (t j) = ∑ j ∈ ballIdx t r x, φ (r⁻¹ • (t j - x)) := by
  classical
  have : ballIdx t r x = Finset.univ.filter fun j => dist (t j) x ≤ r := by ext j; simp [mem_ballIdx]
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold testF_56f
  by_cases h : dist (t j) x ≤ r
  · rw [Set.indicator_of_mem ((mem_scaled_56f hr _ _).2 h), ite_eq_left h]
  · rw [Set.indicator_of_notMem (fun h' => h ((mem_scaled_56f hr _ _).1 h')), ite_eq_right h]

/-- `|B_{1+η}∖B_{1-η}| → 0`. -/
lemma shell_small_56f {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, η ≤ 1 ∧ volume.real {u : E | 1 - η ≤ ‖u‖ ∧ ‖u‖ ≤ 1 + η} ≤ ε := by
  have hcomp : IsCompact (sphere (0 : E) 1) := isCompact_sphere _ _
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    have : {u : EuclideanSpace ℝ (Fin 0) | 1 - (1 / 2 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ 1 + 1 / 2} = ∅ := by
      ext u; rw [Subsingleton.elim u 0]; simp; norm_num
    rw [this]; simpa using hε.le
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have h1 : Tendsto (fun η : ℝ => (1 + η) ^ d * volume.real (closedBall (0 : E) 1) - (1 - η) ^ d * volume.real (closedBall (0 : E) 1))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun η : ℝ => (1 + η) ^ d * volume.real (closedBall (0 : E) 1) -
      (1 - η) ^ d * volume.real (closedBall (0 : E) 1) := by fun_prop
    have := hc.tendsto 0
    simp only [add_zero, sub_zero, one_pow, sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨η, hη, hη0⟩ := ((h1.eventually (ge_mem_nhds hε)).and (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
  refine ⟨η, hη0.1, hη0.2.le, le_trans ?_ hη⟩
  have hv : ∀ R : ℝ, 0 ≤ R → volume.real (closedBall (0 : E) R) = R ^ d * volume.real (closedBall (0 : E) 1) := fun R hR => by
    rw [Measure.real, Measure.addHaar_closedBall' _ _ hR, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      finrank_euclideanSpace_fin]; rfl
  have hsub : {u : E | 1 - η ≤ ‖u‖ ∧ ‖u‖ ≤ 1 + η} ⊆ closedBall 0 (1 + η) \ ball 0 (1 - η) := fun u hu =>
    ⟨mem_closedBall_zero_iff.2 hu.2, fun h => absurd (mem_ball_zero_iff.1 h) (not_lt.2 hu.1)⟩
  have hbb : volume.real (ball (0 : E) (1 - η)) = (1 - η) ^ d * volume.real (closedBall (0 : E) 1) := by
    rw [← hv _ (by linarith [hη0.2]), Measure.real, Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball]
  refine (measureReal_mono hsub ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne).trans (le_of_eq ?_)
  rw [measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hη0.1]))) measurableSet_ball
    measure_closedBall_lt_top.ne, hbb, hv _ (by linarith [hη0.1])]

/-- **Mesoscopic sums from cell counts**: for `φ` continuous there is, for every `ε > 0`, an `ε₁ > 0` such that cell counts at
precision `ε₁` on cells of side `s ≤ ε₁r` give `|∑_{t∈B(x,r)}φ((t-x)/r) - nρ(x)r^d∫_{B₁}φ| ≤ ε nr^d`. -/
theorem meso_step_56f {φ : E → ℝ} (hφ : Continuous φ) (ρp : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₁ > 0, ε₁ ≤ 1 ∧ ∀ {N : ℕ} (t : Fin N → E) (r s ρx : ℝ) (x : E), 0 < s → s ≤ ε₁ * r → 0 < r →
      (∀ y, (cellCnt_56f t s y : ℝ) ≤ (ρp + ε₁) * (N * s ^ d)) →
      (∀ y, dist y x ≤ r → |(cellCnt_56f t s y : ℝ) - N * ρx * s ^ d| ≤ ε₁ * (N * s ^ d)) →
      |∑ j ∈ ballIdx t r x, φ (r⁻¹ • (t j - x)) - N * ρx * (r ^ d * ∫ u in closedBall (0 : E) 1, φ u)| ≤ ε * (N * r ^ d) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn hφ.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  set V1 := volume.real (closedBall (0 : E) 1)
  set V2 := volume.real (closedBall (0 : E) 2)
  have hV1 : 0 ≤ V1 := measureReal_nonneg
  have hV2 : 0 ≤ V2 := measureReal_nonneg
  set A := |ρp| + 1 with hA
  have hA0 : 0 < A := by positivity
  set δ := ε / (4 * A * (V2 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have huc := (isCompact_closedBall (0 : E) 2).uniformContinuousOn_of_continuous hφ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η₁, hη₁, hη₁b⟩ := huc δ hδ0
  obtain ⟨η₂, hη₂, hη₂1, hη₂b⟩ := shell_small_56f (d := d) (ε := ε / (4 * A * (2 * M + 1))) (by positivity)
  set η := min (η₁ / 2) η₂ with hη
  have hη0 : 0 < η := lt_min (by positivity) hη₂
  have hη1 : η ≤ 1 := (min_le_right _ _).trans hη₂1
  set ε₁ := min (min (η / (2 * Real.sqrt d + 1)) (ε / (4 * (M * V1 + 1)))) 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁a : ε₁ * (2 * Real.sqrt d + 1) ≤ η := by
    have := (min_le_left _ _).trans (min_le_left (η / (2 * Real.sqrt d + 1)) (ε / (4 * (M * V1 + 1)))) (a := ε₁)
    rwa [le_div_iff₀ (by positivity)] at this
  have hε₁b : ε₁ * (4 * (M * V1 + 1)) ≤ ε := by
    have := (min_le_left _ _).trans (min_le_right (η / (2 * Real.sqrt d + 1)) (ε / (4 * (M * V1 + 1)))) (a := ε₁)
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨ε₁, hε₁0, hε₁1, fun {N} t r s ρx x hs hsr hr ha hb => ?_⟩
  set Sh := {u : E | 1 - η ≤ ‖u‖ ∧ ‖u‖ ≤ 1 + η} with hSh
  have hShm : MeasurableSet Sh := (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)
  have hShb : Sh ⊆ closedBall 0 2 := fun u hu => mem_closedBall_zero_iff.2 (by linarith [hu.2])
  have hShv : volume.real Sh ≤ ε / (4 * A * (2 * M + 1)) := by
    refine (measureReal_mono (fun u hu => ?_) ?_).trans hη₂b
    · have : η ≤ η₂ := min_le_right _ _
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · exact ((measure_mono (show {u : E | 1 - η₂ ≤ ‖u‖ ∧ ‖u‖ ≤ 1 + η₂} ⊆ closedBall 0 2 from fun u hu =>
        mem_closedBall_zero_iff.2 (by linarith [hu.2]))).trans_lt measure_closedBall_lt_top).ne
  -- the majorant of the oscillation
  set w : E → ℝ := fun u => (closedBall (0 : E) 2).indicator (fun _ => δ) u + Sh.indicator (fun _ => 2 * M) u with hw
  have hShfin : volume Sh ≠ ⊤ := ((measure_mono hShb).trans_lt measure_closedBall_lt_top).ne
  have hwi : Integrable w := ((integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const measure_closedBall_lt_top.ne)).add ((integrable_indicator_iff hShm).2 (integrableOn_const hShfin))
  have hw0 : ∀ u, 0 ≤ w u := fun u => add_nonneg (Set.indicator_nonneg (fun _ _ => hδ0.le) _)
    (Set.indicator_nonneg (fun _ _ => by positivity) _)
  have hwint : ∫ u, w u ≤ V2 * δ + ε / (4 * A * (2 * M + 1)) * (2 * M) := by
    simp only [hw]
    rw [integral_add ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne))
      ((integrable_indicator_iff hShm).2 (integrableOn_const hShfin)), integral_indicator_const _ measurableSet_closedBall,
      integral_indicator_const _ hShm, smul_eq_mul, smul_eq_mul]
    gcongr
  have hosc : ∀ u u' : E, ‖u - u'‖ ≤ η → |(closedBall (0 : E) 1).indicator φ u - (closedBall (0 : E) 1).indicator φ u'| ≤ w u' := by
    intro u u' huu
    have t1 : ‖u‖ ≤ ‖u'‖ + η := by
      have := norm_add_le u' (u - u'); rw [add_sub_cancel] at this; linarith
    have t2 : ‖u'‖ ≤ ‖u‖ + η := by
      have := norm_sub_le u (u - u'); rw [sub_sub_cancel] at this; linarith
    by_cases h1 : u ∈ closedBall (0 : E) 1 <;> by_cases h2 : u' ∈ closedBall (0 : E) 1
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      have hsub : closedBall (0 : E) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall (by norm_num)
      have h3 : |φ u - φ u'| ≤ δ := by
        have := hη₁b u (hsub h1) u' (hsub h2) (by
          rw [dist_eq_norm]; have : η ≤ η₁ / 2 := min_le_left _ _; linarith)
        rw [Real.dist_eq] at this; exact this.le
      simp only [hw]; rw [Set.indicator_of_mem (hsub h2)]
      exact h3.trans (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => by positivity) _))
    · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero]
      rw [mem_closedBall_zero_iff] at h1 h2
      have h3 : u' ∈ Sh := ⟨by linarith, by linarith⟩
      have h4 := hM u (mem_closedBall_zero_iff.2 (by linarith))
      rw [Real.norm_eq_abs] at h4
      simp only [hw]; rw [Set.indicator_of_mem h3]
      have := Set.indicator_nonneg (s := closedBall (0 : E) 2) (f := fun _ => δ) (fun _ _ => hδ0.le) u'
      linarith
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_sub, abs_neg]
      rw [mem_closedBall_zero_iff] at h1 h2
      have h3 : u' ∈ Sh := ⟨by linarith, by linarith⟩
      have h4 := hM u' (mem_closedBall_zero_iff.2 (by linarith))
      rw [Real.norm_eq_abs] at h4
      simp only [hw]; rw [Set.indicator_of_mem h3]
      have := Set.indicator_nonneg (s := closedBall (0 : E) 2) (f := fun _ => δ) (fun _ _ => hδ0.le) u'
      linarith
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_zero, abs_zero]; exact hw0 _
  have hg1 : Integrable ((closedBall (0 : E) 1).indicator φ) :=
    (integrable_indicator_iff measurableSet_closedBall).2 (hφ.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have key := cells_sum_56f t hs (F := testF_56f φ r x) (W := fun y => w (r⁻¹ • (y - x))) (a := A * N) (b := ε₁ * N)
    (c := N * ρx) (integrable_scaled_56f hr x hg1) (integrable_scaled_56f hr x hwi) (fun y => hw0 _) ?_ ?_ ?_
  · rw [sum_testF_56f t hr] at key
    have e1 : ∫ y, testF_56f φ r x y = r ^ d * ∫ u in closedBall (0 : E) 1, φ u := by
      unfold testF_56f
      rw [integral_scaled_56f hr x, integral_indicator measurableSet_closedBall]
    have e2 : ∫ y, |testF_56f φ r x y| ≤ r ^ d * (M * V1) := by
      unfold testF_56f
      rw [integral_scaled_56f hr x fun u => |(closedBall (0 : E) 1).indicator φ u|]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : ∫ u, |(closedBall (0 : E) 1).indicator φ u| ≤ ∫ u, (closedBall (0 : E) 1).indicator (fun _ => M) u := by
        refine integral_mono hg1.abs ((integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const measure_closedBall_lt_top.ne)) fun u => ?_
        by_cases h : u ∈ closedBall (0 : E) 1
        · simp only [Set.indicator_of_mem h]
          have := hM u (closedBall_subset_closedBall (by norm_num) h)
          rwa [Real.norm_eq_abs] at this
        · simp only [Set.indicator_of_notMem h, abs_zero, le_refl]
      rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul] at h1
      linarith
    have e3 : ∫ y, w (r⁻¹ • (y - x)) = r ^ d * ∫ u, w u := integral_scaled_56f hr x w
    rw [e1, e3] at key
    refine key.trans ?_
    have hrd : 0 ≤ r ^ d := by positivity
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have b1 : A * (∫ u, w u) ≤ ε / 2 := by
      have h1 : A * (V2 * δ) ≤ ε / 4 := by
        rw [hδ]
        calc A * (V2 * (ε / (4 * A * (V2 + 1)))) = ε / 4 * (V2 / (V2 + 1)) := by field_simp
          _ ≤ ε / 4 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
          _ = ε / 4 := mul_one _
      have h2 : A * (ε / (4 * A * (2 * M + 1)) * (2 * M)) ≤ ε / 4 := by
        calc A * (ε / (4 * A * (2 * M + 1)) * (2 * M)) = ε / 4 * (2 * M / (2 * M + 1)) := by field_simp
          _ ≤ ε / 4 * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
          _ = ε / 4 := mul_one _
      calc _ ≤ A * (V2 * δ + ε / (4 * A * (2 * M + 1)) * (2 * M)) := mul_le_mul_of_nonneg_left hwint hA0.le
        _ ≤ ε / 2 := by rw [mul_add]; linarith
    have b2 : ε₁ * (M * V1) ≤ ε / 4 := by nlinarith [mul_nonneg hM0 hV1]
    calc A * N * (r ^ d * ∫ u, w u) + ε₁ * N * ∫ y, |testF_56f φ r x y| ≤
          A * N * (r ^ d * ∫ u, w u) + ε₁ * N * (r ^ d * (M * V1)) := by gcongr
      _ = (A * (∫ u, w u) + ε₁ * (M * V1)) * (N * r ^ d) := by ring
      _ ≤ ε * (N * r ^ d) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro z y hzy
    refine hosc _ _ ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hr).le, sub_sub_sub_cancel_right, ← dist_eq_norm,
      inv_mul_le_iff₀ hr]
    refine (cell_dist_56f hs hzy).trans ?_
    calc 2 * Real.sqrt d * s ≤ (2 * Real.sqrt d + 1) * (ε₁ * r) := by
          have : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
          nlinarith [mul_nonneg hε₁0.le hr.le]
      _ = r * (ε₁ * (2 * Real.sqrt d + 1)) := by ring
      _ ≤ r * η := mul_le_mul_of_nonneg_left hε₁a hr.le
  · intro y
    refine (ha y).trans ?_
    calc (ρp + ε₁) * (N * s ^ d) ≤ A * (N * s ^ d) :=
          mul_le_mul_of_nonneg_right (add_le_add (le_abs_self _) hε₁1) (by positivity)
      _ = _ := by ring
  · intro y hy
    have h1 : dist y x ≤ r := by
      by_contra h
      exact hy (Set.indicator_of_notMem (fun h' => h ((mem_scaled_56f hr _ _).1 h')) _)
    refine (hb y h1).trans (le_of_eq ?_); ring

section Equi


/-- **`∑_{t∈B(y,r_n)}φ((t-y)/r_n) = nr_n^d{ρ(y)∫_{B₁}φ+o(1)}`**, uniformly on compact subsets of `D°`. -/
theorem meso_sum_56f {D : Set E} {ρ : E → ℝ} {ρp : ℝ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E}
    (h : CellEqui_56f D ρ ρp rr x) (hr : ∀ᶠ n in atTop, 0 < rr n) {φ : E → ℝ} (hφ : Continuous φ)
    {K : Set E} (hK : IsCompact K) (hKD : K ⊆ interior D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ K, |∑ j ∈ ballIdx (x n) (rr n) y, φ ((rr n)⁻¹ • (x n j - y)) -
      Kn n * ρ y * (rr n ^ d * ∫ u in closedBall (0 : E) 1, φ u)| ≤ ε * (Kn n * rr n ^ d) := by
  obtain ⟨ε₁, hε₁, -, hstep⟩ := meso_step_56f hφ ρp hε
  obtain ⟨s, hs1, hs2⟩ := h ε₁ hε₁
  filter_upwards [hs1, hs2 K hK hKD, hr] with n ⟨h1, h2, h3⟩ h4 h5 y hy
  exact hstep (x n) (rr n) (s n) (ρ y) y h1 h2 h5 h3 fun z hz => h4 y hy z hz

lemma ballVol_56f {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall (0 : E) r) = r ^ d * volume.real (closedBall (0 : E) 1) := by
  rw [Measure.real, Measure.addHaar_closedBall' _ _ hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    finrank_euclideanSpace_fin]; rfl

lemma V1_pos_56f (d : ℕ) : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne' measure_closedBall_lt_top.ne

/-- (E1), counts. -/
theorem equi_E1a_56f {D : Set E} {ρ : E → ℝ} {ρp : ℝ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E}
    (h : CellEqui_56f D ρ ρp rr x) (hKn : Tendsto Kn atTop atTop) (hr : ∀ᶠ n in atTop, 0 < rr n) {cρ : ℝ}
    (hc : 0 < cρ) (hρ : ∀ y ∈ closure D, cρ ≤ ρ y) {K : Set E} (hK : IsCompact K) (hKD : K ⊆ interior D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ K,
      |((ballIdx (x n) (rr n) y).card : ℝ) / (Kn n * ρ y * volume.real (closedBall (0 : E) (rr n))) - 1| ≤ ε := by
  have hV := V1_pos_56f d
  set V := volume.real (closedBall (0 : E) 1)
  filter_upwards [meso_sum_56f h hr (φ := fun _ => 1) continuous_const hK hKD (ε := ε * cρ * V) (by positivity), hr,
    hKn.eventually_ge_atTop 1] with n hn hrn hKn1 y hy
  have hρy := hρ y (subset_closure (interior_subset (hKD hy)))
  have hρ0 : 0 < ρ y := hc.trans_le hρy
  have hN : (0 : ℝ) < Kn n := by exact_mod_cast hKn1
  have h1 := hn y hy
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [ballVol_56f hrn.le]
  have hden : 0 < Kn n * ρ y * (rr n ^ d * V) := by positivity
  rw [div_sub_one hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
  refine h1.trans ?_
  calc ε * cρ * V * (Kn n * rr n ^ d) = ε * (Kn n * cρ * (rr n ^ d * V)) := by ring
    _ ≤ ε * (Kn n * ρ y * (rr n ^ d * V)) := by gcongr

/-- (E1), moment matrices. -/
theorem equi_E1b_56f {D : Set E} {ρ : E → ℝ} {ρp : ℝ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E}
    (h : CellEqui_56f D ρ ρp rr x) (hKn : Tendsto Kn atTop atTop) (hr : ∀ᶠ n in atTop, 0 < rr n) {cρ : ℝ}
    (hc : 0 < cρ) (hρ : ∀ y ∈ closure D, cρ ≤ ρ y) (m : ℕ) {K : Set E} (hK : IsCompact K) (hKD : K ⊆ interior D) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ y ∈ K, ∀ α β : MultiIdx d m,
      |Gx_56f m (x n) (rr n) y α β - Go_56f d m α β| ≤ ε := by
  have hV := V1_pos_56f d
  set V := volume.real (closedBall (0 : E) 1) with hVd
  suffices hαβ : ∀ α β : MultiIdx d m, ∀ᶠ n in atTop, ∀ y ∈ K, |Gx_56f m (x n) (rr n) y α β - Go_56f d m α β| ≤ ε by
    filter_upwards [eventually_all.2 fun α => eventually_all.2 fun β => hαβ α β] with n hn y hy α β
    exact hn α β y hy
  intro α β
  set I := ∫ u in closedBall (0 : E) 1, mono α u * mono β u with hI
  set ε' := min (cρ * V / 2) (ε * cρ * V ^ 2 / (2 * (V + |I|))) with hε'
  have hε'0 : 0 < ε' := lt_min (by positivity) (by positivity)
  filter_upwards [meso_sum_56f h hr (φ := fun _ => 1) continuous_const hK hKD hε'0,
    meso_sum_56f h hr (φ := fun u => mono α u * mono β u) ((continuous_mono α).mul (continuous_mono β)) hK hKD hε'0, hr,
    hKn.eventually_ge_atTop 1] with n h1 h2 hrn hKn1 y hy
  have hρy := hρ y (subset_closure (interior_subset (hKD hy)))
  have hN : (0 : ℝ) < Kn n := by exact_mod_cast hKn1
  have h1 := h1 y hy
  have h2 := h2 y hy
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, setIntegral_const, smul_eq_mul, mul_one] at h1
  change |((ballIdx (x n) (rr n) y).card : ℝ) - Kn n * ρ y * (rr n ^ d * V)| ≤ _ at h1
  rw [← hI] at h2
  set Z := (Kn n : ℝ) * rr n ^ d with hZ
  have hZ0 : 0 < Z := by positivity
  set c1 := ((ballIdx (x n) (rr n) y).card : ℝ) with hc1
  set S := ∑ j ∈ ballIdx (x n) (rr n) y, mono α ((rr n)⁻¹ • (x n j - y)) * mono β ((rr n)⁻¹ • (x n j - y)) with hS
  have e1 : Kn n * ρ y * (rr n ^ d * V) = Z * (ρ y * V) := by rw [hZ]; ring
  have e2 : Kn n * ρ y * (rr n ^ d * I) = Z * (ρ y * I) := by rw [hZ]; ring
  rw [e1] at h1; rw [e2] at h2
  have hcl : Z * (cρ * V / 2) ≤ c1 := by
    have h3 := (abs_le.1 h1).1
    have h4 : ε' * Z ≤ cρ * V / 2 * Z := mul_le_mul_of_nonneg_right (min_le_left _ _) hZ0.le
    have h5 : Z * (cρ * V) ≤ Z * (ρ y * V) := by gcongr
    linarith
  have hc0 : 0 < c1 := lt_of_lt_of_le (by positivity) hcl
  have hG : Gx_56f m (x n) (rr n) y α β - Go_56f d m α β = (S * V - c1 * I) / (c1 * V) := by
    have g1 : Gx_56f m (x n) (rr n) y α β = c1⁻¹ * S := rfl
    have g2 : Go_56f d m α β = V⁻¹ * I := rfl
    rw [g1, g2]; field_simp
  rw [hG, abs_div, abs_of_pos (by positivity : 0 < c1 * V), div_le_iff₀ (by positivity)]
  have h6 : |S * V - c1 * I| ≤ ε' * Z * (V + |I|) := by
    have e3 : S * V - c1 * I = (S - Z * (ρ y * I)) * V - (c1 - Z * (ρ y * V)) * I := by ring
    rw [e3]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hV, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h2 hV.le) (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
  refine h6.trans ?_
  have h7 : ε' * (V + |I|) ≤ ε * cρ * V ^ 2 / 2 := by
    have := min_le_right (cρ * V / 2) (ε * cρ * V ^ 2 / (2 * (V + |I|)))
    rw [← hε', le_div_iff₀ (by positivity)] at this
    linarith
  calc ε' * Z * (V + |I|) = ε' * (V + |I|) * Z := by ring
    _ ≤ ε * cρ * V ^ 2 / 2 * Z := mul_le_mul_of_nonneg_right h7 hZ0.le
    _ = ε * (Z * (cρ * V / 2) * V) := by ring
    _ ≤ ε * (c1 * V) := by gcongr

/-- (E2). -/
theorem equi_E2_56f {D : Set E} {ρ : E → ℝ} {ρp : ℝ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ} {x : ∀ n : ℕ, Fin (Kn n) → E}
    (h : CellEqui_56f D ρ ρp rr x) (hr : ∀ᶠ n in atTop, 0 < rr n) (hρp : 0 ≤ ρp) :
    BallCount_56f x rr ρp := by
  classical
  intro ε hε
  have hlim : Tendsto (fun e : ℝ => (ρp + e) * (1 + 2 * Real.sqrt d * e) ^ d) (𝓝[>] 0) (𝓝 ρp) := by
    have hc : Continuous fun e : ℝ => (ρp + e) * (1 + 2 * Real.sqrt d * e) ^ d := by fun_prop
    have := hc.tendsto 0
    simp only [add_zero, mul_zero, one_pow, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨e, he, he0⟩ := ((hlim.eventually (ge_mem_nhds (by linarith : ρp < ρp + ε))).and self_mem_nhdsWithin).exists
  have he0' : 0 < e := he0
  obtain ⟨s, hs1, -⟩ := h e he0'
  filter_upwards [hs1, hr] with n ⟨h1, h2, h3⟩ hrn y
  set r := rr n
  set R := r + 2 * Real.sqrt d * s n
  have hR : R ≤ (1 + 2 * Real.sqrt d * e) * r := by
    have : 2 * Real.sqrt d * s n ≤ 2 * Real.sqrt d * (e * r) := by gcongr
    simp only [R]; linarith
  have hR0 : 0 ≤ R := by positivity
  set F : E → ℝ := (closedBall y r).indicator fun _ => 1
  obtain ⟨hi, he'⟩ := sum_eq_cell_56f (x n) h1 F
  have hcard : (((Finset.univ.filter fun k => dist (x n k) y ≤ r).card : ℕ) : ℝ) = ∑ j, F (x n j) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : dist (x n j) y ≤ r
    · simp [F, hj]
    · simp [F, hj]
  rw [hcard, he']
  have hsd : 0 < s n ^ d := by positivity
  set a := (ρp + e) * Kn n
  have hbd : ∀ z : E, ∑ j, {z : E | cellPt_56f (s n) (x n j) = cellPt_56f (s n) z}.indicator
      (fun _ => (s n ^ d)⁻¹ * F (x n j)) z ≤ (closedBall y R).indicator (fun _ => a) z := by
    intro z
    by_cases hz : z ∈ closedBall y R
    · rw [Set.indicator_of_mem hz]
      have h4 : ∑ j, {z : E | cellPt_56f (s n) (x n j) = cellPt_56f (s n) z}.indicator
          (fun _ => (s n ^ d)⁻¹ * F (x n j)) z ≤ (s n ^ d)⁻¹ * (cellCnt_56f (x n) (s n) z : ℝ) := by
        unfold cellCnt_56f
        rw [Finset.card_filter]; push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : cellPt_56f (s n) (x n j) = cellPt_56f (s n) z
        · simp only [Set.indicator, Set.mem_ofPred_eq, hj, ite_true]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp only [F, Set.indicator]; split_ifs <;> norm_num
        · simp [Set.indicator, hj]
      refine h4.trans ?_
      calc _ ≤ (s n ^ d)⁻¹ * ((ρp + e) * (Kn n * s n ^ d)) := mul_le_mul_of_nonneg_left (h3 z) (by positivity)
        _ = a := by simp only [a]; field_simp
    · rw [Set.indicator_of_notMem hz]
      refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
      by_cases hj : cellPt_56f (s n) (x n j) = cellPt_56f (s n) z
      · have h5 : x n j ∉ closedBall y r := fun h6 => hz (by
          have h7 := cell_dist_56f h1 hj
          rw [mem_closedBall] at h6 ⊢
          calc dist z y ≤ dist z (x n j) + dist (x n j) y := dist_triangle _ _ _
            _ ≤ R := by rw [dist_comm z]; simp only [R]; linarith)
        simp [Set.indicator, hj, F, h5]
      · simp [Set.indicator, hj]
  refine (integral_mono hi ((integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const measure_closedBall_lt_top.ne)) hbd).trans ?_
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
  have hvy : volume.real (closedBall y R) = R ^ d * volume.real (closedBall (0 : E) 1) := by
    rw [Measure.real, Measure.addHaar_closedBall' _ _ hR0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      finrank_euclideanSpace_fin]; rfl
  rw [hvy, ballVol_56f hrn.le]
  have hV := (V1_pos_56f d).le
  have hRd : R ^ d ≤ (1 + 2 * Real.sqrt d * e) ^ d * r ^ d := by rw [← mul_pow]; exact pow_le_pow_left₀ hR0 hR d
  calc R ^ d * volume.real (closedBall (0 : E) 1) * a ≤
        (1 + 2 * Real.sqrt d * e) ^ d * r ^ d * volume.real (closedBall (0 : E) 1) * a := by
        have : 0 ≤ a := by positivity
        gcongr
    _ = (ρp + e) * (1 + 2 * Real.sqrt d * e) ^ d * (Kn n * (r ^ d * volume.real (closedBall (0 : E) 1))) := by
        simp only [a]; ring
    _ ≤ (ρp + ε) * (Kn n * (r ^ d * volume.real (closedBall (0 : E) 1))) :=
        mul_le_mul_of_nonneg_right he (by positivity)

end Equi

end MLEJets.DensityR56f
