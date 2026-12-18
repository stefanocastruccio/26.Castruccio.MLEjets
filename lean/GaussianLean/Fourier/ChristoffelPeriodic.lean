import GaussianLean.Fourier.ChristoffelGrid
import GaussianLean.Lattice.FoldingEuclid

/-!
# Periodic local masses (case (b) of `gd-lem:christ`)

Paper: `tool_trace.tex`, proof of `gd-lem:christ`, case (b): `h ≤ 1`, `T ⊂ G_h = hℤ^d ∩ D`, `F` `Λ_h^*`-periodic,
`‖p‖²_F = ∫_{C_h}|p|²F`. For `R < π/h` the ball `B(ω,R)` embeds in `ℝ^d/Λ_h^*`, and
`∫|p(ω-ζ)|²F(ω-ζ)(1+|ζ|)^{-r}dζ = ∫_{C_h}|p|²F(η)∑_q(1+|ω-η-2πq/h|)^{-r}dη` with the lattice sum `≤ C_d` for `h ≤ 1`.

* `wave_add_dual`, `trigPoly_add_dual`: trigonometric polynomials with frequencies in `hℤ^d` are `Λ_h^*`-periodic;
* `exists_sub_dual_mem_Ch`: the translates `C_h + 2πq/h` cover `ℝ^d`;
* `lintegral_le_tsum_cell`: `∫g ≤ ∑_q∫_{C_h}g(·+2πq/h)`;
* `lintegral_periodic_mul_le`: `∫gw ≤ S∫_{C_h}g` for periodic `g` and `∑_q w(y+2πq/h) ≤ S` on `C_h`;
* `tsum_indicator_ball_le_one`: a ball of radius `R < π/h` meets each `Λ_h^*`-orbit at most once;
* `tsum_lattice_rpow_le`: `∑_q(1+|x+2πq/h|)^{-r} ≤ C₁ = foldOneConst 1 r d` for `r > d`, `0 < h ≤ 1` (`fold_one`);
* `localMass_gridNorm`: **the periodic local masses** `LocalMass F T (gridNorm ·) R r C₁` for every `R < π/h`
  (the remaining input of case (b) of `gd-lem:christ` and of `lem:christoffel`);
* `foldE_add_dual`, `measurable_foldE`, `localMass_foldE`: the instance `F = f_h`;
* `christoffel_periodic`: **`gd-lem:christ` case (b)** with no remaining input;
* `christoffel_grid_periodic`, `christoffel_grid_weight_periodic`, `christoffel_grid_periodic_unif`: **`lem:christoffel`**
  (general periodic `F`; the last with constants uniform over all families with the same `C_F`, `M`, `C_g`);
* `setLIntegral_ball_mul_le`, `setLIntegral_far_mul_le`, `gridChrist`, `gridChrist_le`, `pc_facts_ii_integrals`:
  the integral consequences of `μ ≤ C₀dω` in `lem:pc-facts`(ii) (merge of round 27).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Christoffel

open MeasureTheory Set Module GaussianLean.TaperGrid
open scoped ENNReal Real InnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The dual-lattice point `2πq/h`. -/
abbrev dualPt (h : ℝ) (q : Fin d → ℤ) : E := GaussianLean.latticePt d (2 * π / h) q

lemma ofLp_latticePt (a : ℝ) (q : Fin d → ℤ) :
    WithLp.ofLp (GaussianLean.latticePt d a q) = a • GaussianLean.intVec q := by
  funext i; simp [GaussianLean.latticePt, GaussianLean.intVec]

/-- Plane waves with frequency in `hℤ^d` are `Λ_h^*`-periodic. -/
lemma wave_add_dual {h : ℝ} (hh : h ≠ 0) (k q : Fin d → ℤ) (ω : E) :
    wave (GaussianLean.latticePt d h k) (ω + dualPt h q) = wave (GaussianLean.latticePt d h k) ω := by
  unfold wave
  rw [inner_add_right]
  have hin : ⟪GaussianLean.latticePt d h k, dualPt h q⟫_ℝ = 2 * π * ((∑ i, k i * q i : ℤ) : ℝ) := by
    simp only [dualPt, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, GaussianLean.latticePt_apply]
    simp only [star_trivial, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (GaussianLean.latticePt d h k).ofLp i = h * k i := rfl
    rw [e]
    field_simp
  rw [hin]
  push_cast
  rw [add_mul, Complex.exp_add]
  have : Complex.exp (2 * π * (∑ i, (k i : ℂ) * (q i : ℂ)) * Complex.I) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨∑ i, k i * q i, by push_cast; ring⟩
  rw [this, mul_one]

/-- Trigonometric polynomials with frequencies in `hℤ^d` are `Λ_h^*`-periodic. -/
lemma trigPoly_add_dual {h : ℝ} (hh : h ≠ 0) {T : Finset E}
    (hT : ∀ t ∈ T, ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k) (a : E → ℂ) (q : Fin d → ℤ) (ω : E) :
    trigPoly T a (ω + dualPt h q) = trigPoly T a ω := by
  unfold trigPoly
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨k, rfl⟩ := hT t ht
  rw [wave_add_dual hh]

/-- The translates `C_h + 2πq/h` cover `ℝ^d`. -/
lemma exists_sub_dual_mem_Ch {h : ℝ} (hh : 0 < h) (x : E) : ∃ q : Fin d → ℤ, x - dualPt h q ∈ Ch h := by
  obtain ⟨q, hq⟩ := GaussianLean.exists_rep_cell hh (WithLp.ofLp x)
  refine ⟨q, fun i => ?_⟩
  have := (norm_le_pi_norm (WithLp.ofLp x - (2 * π / h) • GaussianLean.intVec q) i).trans hq
  simpa [dualPt, GaussianLean.latticePt, GaussianLean.intVec, Real.norm_eq_abs] using this

/-- **Covering bound**: `∫g ≤ ∑_q ∫_{C_h} g(· + 2πq/h)`. -/
theorem lintegral_le_tsum_cell {h : ℝ} (hh : 0 < h) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ≤ ∑' q : Fin d → ℤ, ∫⁻ y in Ch h, g (y + dualPt h q) := by
  set S : (Fin d → ℤ) → Set E := fun q => (fun x => x - dualPt h q) ⁻¹' Ch h
  have hS : ∀ q, MeasurableSet (S q) := fun q =>
    (measurable_id.sub_const _) (GaussianLean.TaperGrid.measurableSet_Ch h)
  calc ∫⁻ x, g x ≤ ∫⁻ x, ∑' q, (S q).indicator g x := by
        refine lintegral_mono fun x => ?_
        obtain ⟨q, hq⟩ := exists_sub_dual_mem_Ch hh x
        calc g x = (S q).indicator g x := (indicator_of_mem (show x ∈ S q from hq) g).symm
          _ ≤ _ := le_tsum (fun q => (S q).indicator g x) q
    _ = ∑' q, ∫⁻ x, (S q).indicator g x :=
        lintegral_tsum fun q => (hg.indicator (hS q)).aemeasurable
    _ = ∑' q, ∫⁻ y in Ch h, g (y + dualPt h q) := by
        refine tsum_congr fun q => ?_
        rw [← lintegral_add_right_eq_self _ (dualPt h q), ← lintegral_indicator
          (GaussianLean.TaperGrid.measurableSet_Ch h)]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ Ch h
        · rw [indicator_of_mem hy, indicator_of_mem (show y + dualPt h q ∈ S q by simpa [S] using hy)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (show y + dualPt h q ∉ S q by simpa [S] using hy)]

/-- **Periodic unfolding bound**: for `Λ_h^*`-periodic `g` and `w` with `∑_q w(y + 2πq/h) ≤ S` on `C_h`,
`∫ g w ≤ S ∫_{C_h} g`. -/
theorem lintegral_periodic_mul_le {h : ℝ} (hh : 0 < h) {g w : E → ℝ≥0∞} (hg : Measurable g) (hw : Measurable w)
    (hper : ∀ q y, g (y + dualPt h q) = g y) {S : ℝ≥0∞}
    (hS : ∀ y ∈ Ch h, ∑' q : Fin d → ℤ, w (y + dualPt h q) ≤ S) :
    ∫⁻ x, g x * w x ≤ S * ∫⁻ y in Ch h, g y := by
  calc ∫⁻ x, g x * w x ≤ ∑' q : Fin d → ℤ, ∫⁻ y in Ch h, g (y + dualPt h q) * w (y + dualPt h q) :=
        lintegral_le_tsum_cell hh (hg.mul hw)
    _ = ∑' q : Fin d → ℤ, ∫⁻ y in Ch h, g y * w (y + dualPt h q) := by simp_rw [hper]
    _ = ∫⁻ y in Ch h, ∑' q : Fin d → ℤ, g y * w (y + dualPt h q) :=
        (lintegral_tsum fun q => (hg.mul (hw.comp (measurable_add_const _))).aemeasurable).symm
    _ = ∫⁻ y in Ch h, g y * ∑' q : Fin d → ℤ, w (y + dualPt h q) := by simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∫⁻ y in Ch h, g y * S := by
        refine setLIntegral_mono_ae (hg.mul_const S).aemeasurable ?_
        exact ae_of_all _ fun y hy => by gcongr; exact hS y hy
    _ = S * ∫⁻ y in Ch h, g y := by rw [lintegral_mul_const _ hg, mul_comm]

/-- Distinct dual-lattice points are `2π/h` apart. -/
lemma le_norm_dualPt_sub {h : ℝ} (hh : 0 < h) {q q' : Fin d → ℤ} (hq : q ≠ q') :
    2 * π / h ≤ ‖dualPt h q - dualPt h q'‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
  refine le_trans ?_ (GaussianLean.abs_apply_le_norm _ i)
  have h1 : (1 : ℝ) ≤ |((q i - q' i : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi : q i - q' i ≠ 0)
  have e : (dualPt h q - dualPt h q') i = 2 * π / h * ((q i - q' i : ℤ) : ℝ) := by
    simp [dualPt]; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / h)]
  nlinarith [(by positivity : (0 : ℝ) < 2 * π / h)]

/-- A closed ball of radius `R < π/h` meets each `Λ_h^*`-orbit at most once. -/
lemma tsum_indicator_ball_le_one {h : ℝ} (hh : 0 < h) (c : E) {R : ℝ} (hR : R < π / h) (y : E) :
    ∑' q : Fin d → ℤ, (Metric.closedBall c R).indicator (fun _ => (1 : ℝ≥0∞)) (y + dualPt h q) ≤ 1 := by
  by_cases hex : ∃ q₀, y + dualPt h q₀ ∈ Metric.closedBall c R
  · obtain ⟨q₀, hq₀⟩ := hex
    rw [tsum_eq_single q₀]
    · exact indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
    · intro q hq
      refine indicator_of_notMem (fun hmem => ?_) _
      have h1 := le_norm_dualPt_sub hh hq
      have h2 : ‖dualPt h q - dualPt h q₀‖ ≤ 2 * R := by
        have : dualPt h q - dualPt h q₀ = (y + dualPt h q - c) - (y + dualPt h q₀ - c) := by abel
        rw [this]
        refine (norm_sub_le _ _).trans ?_
        rw [Metric.mem_closedBall, dist_eq_norm] at hmem hq₀
        linarith
      have : 2 * π / h = 2 * (π / h) := by ring
      linarith
  · push Not at hex
    simp [indicator_of_notMem (hex _)]

/-- **Lattice sum** (`lem:fold`(1) with `f = (1+|·|_∞)^{-r}`): for `r > d`, `0 < h ≤ 1`,
`∑_q (1+|x+2πq/h|)^{-r} ≤ foldOneConst 1 r d`. -/
theorem tsum_lattice_rpow_le {h r : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (x : E) :
    ∑' q : Fin d → ℤ, ENNReal.ofReal ((1 + ‖x + dualPt h q‖) ^ (-r)) ≤
      ENNReal.ofReal (GaussianLean.foldOneConst 1 r d) := by
  set f : (Fin d → ℝ) → ℝ := fun η => (1 + ‖η‖) ^ (-r)
  have hlo : ∀ η, 1 * (1 + ‖η‖) ^ (-r) ≤ f η := fun η => by simp [f]
  have hhi : ∀ η, f η ≤ 1 * (1 + ‖η‖) ^ (-r) := fun η => by simp [f]
  obtain ⟨hl, hu⟩ := GaussianLean.fold_one one_pos hlo hhi hr hh hh1 (WithLp.ofLp x)
  have hm0 : 0 < GaussianLean.mEnv h r (WithLp.ofLp x) := by
    have hid : 0 ≤ Metric.infDist (WithLp.ofLp x) (GaussianLean.dualLattice (d := d) h) :=
      Metric.infDist_nonneg
    unfold GaussianLean.mEnv
    exact Real.rpow_pos_of_pos (by linarith) _
  have hsum : Summable fun q : Fin d → ℤ => f (WithLp.ofLp x + (2 * π / h) • GaussianLean.intVec q) := by
    by_contra hns
    have : GaussianLean.foldSum h f (WithLp.ofLp x) = 0 := tsum_eq_zero_of_not_summable hns
    linarith
  have hr0 : 0 ≤ r := (Nat.cast_nonneg d).trans hr.le
  have hterm : ∀ q : Fin d → ℤ, (1 + ‖x + dualPt h q‖) ^ (-r) ≤
      f (WithLp.ofLp x + (2 * π / h) • GaussianLean.intVec q) := by
    intro q
    have e : WithLp.ofLp x + (2 * π / h) • GaussianLean.intVec q = WithLp.ofLp (x + dualPt h q) := by
      rw [WithLp.ofLp_add, ofLp_latticePt]
    rw [e]
    simp only [f]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    have := (pi_norm_le_iff_of_nonneg (norm_nonneg (x + dualPt h q))).2
      (fun i => by rw [Real.norm_eq_abs]; exact GaussianLean.abs_apply_le_norm (x + dualPt h q) i)
    linarith
  calc ∑' q : Fin d → ℤ, ENNReal.ofReal ((1 + ‖x + dualPt h q‖) ^ (-r))
      ≤ ∑' q : Fin d → ℤ, ENNReal.ofReal (f (WithLp.ofLp x + (2 * π / h) • GaussianLean.intVec q)) :=
        ENNReal.tsum_le_tsum (f := fun q => ENNReal.ofReal ((1 + ‖x + dualPt h q‖) ^ (-r)))
          fun q => ENNReal.ofReal_le_ofReal (hterm q)
    _ = ENNReal.ofReal (GaussianLean.foldSum h f (WithLp.ofLp x)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) hsum).symm
    _ ≤ ENNReal.ofReal (GaussianLean.foldOneConst 1 r d) := by
        refine ENNReal.ofReal_le_ofReal (hu.trans ?_)
        have := GaussianLean.mEnv_le_one (h := h) hr0 (WithLp.ofLp x)
        have hC : 0 ≤ GaussianLean.foldOneConst 1 r d := GaussianLean.foldOneConst_nonneg zero_le_one
        nlinarith

/-- **Periodic local masses** (case (b) of `gd-lem:christ`): for `0 < h ≤ 1`, a measurable `Λ_h^*`-periodic `F`,
frequencies `T ⊂ hℤ^d`, `R < π/h` and `r > d`, the local-mass inputs `LocalMass F T (gridNorm ·) R r C₁` hold with
`C₁ = foldOneConst 1 r d` (depending only on `r`, `d`). -/
theorem localMass_gridNorm {Fh : ℝ → E → ℝ} {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hmeas : Measurable (Fh h))
    (hper : ∀ q ω, Fh h (ω + dualPt h q) = Fh h ω) {T : Finset E}
    (hT : ∀ t ∈ T, ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k) {R r : ℝ} (hR : R < π / h)
    (hr : (d : ℝ) < r) :
    LocalMass (Fh h) T (gridNorm Fh h) R r (GaussianLean.foldOneConst 1 r d) := by
  intro a ω
  set G : E → ℝ≥0∞ := fun x => ‖trigPoly T a x‖ₑ ^ 2 * ENNReal.ofReal (Fh h x)
  have hGm : Measurable G :=
    ((continuous_trigPoly T a).eNorm.measurable.pow_const 2).mul (ENNReal.measurable_ofReal.comp hmeas)
  have hGper : ∀ q y, G (y + dualPt h q) = G y := fun q y => by
    simp only [G, trigPoly_add_dual hh.ne' hT, hper]
  have hnrm : gridNorm Fh h (trigPoly T a) = ∫⁻ y in Ch h, G y := rfl
  constructor
  · -- `B(ω,R)` embeds in the torus
    set w : E → ℝ≥0∞ := (Metric.closedBall ω R).indicator fun _ => 1
    have hw : Measurable w := measurable_const.indicator measurableSet_closedBall
    calc ∫⁻ ζ in Metric.closedBall 0 R, ‖trigPoly T a (ω - ζ)‖ₑ ^ 2 * ENNReal.ofReal (Fh h (ω - ζ))
        = ∫⁻ ζ, G (ω - ζ) * w (ω - ζ) := by
          rw [← lintegral_indicator measurableSet_closedBall]
          refine lintegral_congr fun ζ => ?_
          have hiff : ω - ζ ∈ Metric.closedBall ω R ↔ ζ ∈ Metric.closedBall (0 : E) R := by
            simp [Metric.mem_closedBall, dist_eq_norm]
          by_cases hζ : ζ ∈ Metric.closedBall (0 : E) R
          · simp [w, indicator_of_mem hζ, indicator_of_mem (hiff.2 hζ), G]
          · simp [w, indicator_of_notMem hζ, indicator_of_notMem (fun h' => hζ (hiff.1 h'))]
      _ = ∫⁻ x, G x * w x := lintegral_sub_left_eq_self (fun x => G x * w x) ω
      _ ≤ 1 * ∫⁻ y in Ch h, G y :=
          lintegral_periodic_mul_le hh hGm hw hGper fun y _ => tsum_indicator_ball_le_one hh ω hR y
      _ = gridNorm Fh h (trigPoly T a) := by rw [one_mul, hnrm]
  · -- the lattice sum
    set w : E → ℝ≥0∞ := fun x => ENNReal.ofReal ((1 + ‖ω - x‖) ^ (-r))
    have hw : Measurable w := ENNReal.measurable_ofReal.comp (by fun_prop)
    calc ∫⁻ ζ, ‖trigPoly T a (ω - ζ)‖ₑ ^ 2 * ENNReal.ofReal (Fh h (ω - ζ) * (1 + ‖ζ‖) ^ (-r))
        = ∫⁻ ζ, G (ω - ζ) * w (ω - ζ) := by
          refine lintegral_congr fun ζ => ?_
          simp only [G, w, sub_sub_cancel]
          rw [ENNReal.ofReal_mul' (by positivity), mul_assoc]
      _ = ∫⁻ x, G x * w x := lintegral_sub_left_eq_self (fun x => G x * w x) ω
      _ ≤ ENNReal.ofReal (GaussianLean.foldOneConst 1 r d) * ∫⁻ y in Ch h, G y := by
          refine lintegral_periodic_mul_le hh hGm hw hGper fun y _ => ?_
          have := tsum_lattice_rpow_le (d := d) hh hh1 hr (y - ω)
          refine le_of_eq_of_le (tsum_congr fun q => ?_) this
          simp only [w]
          congr 3
          rw [← norm_neg]; congr 1; abel
      _ = _ := by rw [hnrm]

/-- The Euclidean folding `f_h = foldE h f` is `Λ_h^*`-periodic. -/
lemma foldE_add_dual (h : ℝ) (f : (Fin d → ℝ) → ℝ) (q : Fin d → ℤ) (ω : E) :
    GaussianLean.foldE h f (ω + dualPt h q) = GaussianLean.foldE h f ω := by
  unfold GaussianLean.foldE
  rw [WithLp.ofLp_add, ofLp_latticePt, GaussianLean.foldSum_periodic]

lemma measurable_foldE {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) (h : ℝ) :
    Measurable (GaussianLean.foldE (d := d) h f) :=
  (GaussianLean.measurable_foldSum hf h).comp (WithLp.measurable_ofLp 2 _)

/-- **Periodic local masses for `F_h = f_h`** (E2): for measurable `f`, `0 < h ≤ 1`, `T ⊂ hℤ^d`, `R < π/h`, `r > d`. -/
theorem localMass_foldE {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {T : Finset E} (hT : ∀ t ∈ T, ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k) {R r : ℝ}
    (hR : R < π / h) (hr : (d : ℝ) < r) :
    LocalMass (GaussianLean.foldE h f) T (gridNorm (fun h => GaussianLean.foldE h f) h) R r
      (GaussianLean.foldOneConst 1 r d) :=
  localMass_gridNorm (Fh := fun h => GaussianLean.foldE h f) hh hh1
    (measurable_foldE hf h) (foldE_add_dual h f) hT hR hr

/-- **`gd-lem:christ`, case (b)** (`h ≤ 1`, `T ⊂ G_h = hℤ^d ∩ D`, `F` `Λ_h^*`-periodic, `‖p‖²_F = ∫_{C_h}|p|²F`), with
no remaining input. For bounded `D` with `|D̄| > 0`, `C_F ≥ 0`, `M`:
(1) there is `C₀` (depending only on `D`, `C_F`, `M`, `d`) with `F(ω)|p(ω)|² ≤ C₀N` whenever `‖p‖²_F ≤ N`;
(2) for every `ε > 0` there are `R ≥ 0`, `η > 0` (depending only on `ε`, `D`, `C_F`, `M`, `d`) with
`F(ω)|p(ω)|² ≤ (1+ε)|D̄|(2π)^{-d}N` wherever `κ_R(ω) ≤ 1+η`, provided `R < π/h`. -/
theorem christoffel_periodic {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (CF M : ℝ) (hCF : 0 ≤ CF) :
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h, 0 < h → h ≤ 1 → ∀ F : E → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ q ω, F (ω + dualPt h q) = F ω) → (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset E), (∀ t ∈ T, t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k) →
      ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N → gridNorm (fun _ => F) h (trigPoly T a) ≤ ENNReal.ofReal N →
      ∀ ω, F ω * ‖trigPoly T a ω‖ ^ 2 ≤ C₀ * N) ∧
    (∀ ε > 0, ∃ R η : ℝ, 0 ≤ R ∧ 0 < η ∧ ∀ h, 0 < h → h ≤ 1 → R < π / h →
      ∀ F : E → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ q ω, F (ω + dualPt h q) = F ω) → (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset E), (∀ t ∈ T, t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k) →
      ∀ ω, (∀ ζ, ‖ζ‖ ≤ R → F ω ≤ (1 + η) * F (ω - ζ)) →
      ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N → gridNorm (fun _ => F) h (trigPoly T a) ≤ ENNReal.ofReal N →
      F ω * ‖trigPoly T a ω‖ ^ 2 ≤ (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ E) * N) := by
  have hr : (d : ℝ) < d + 1 := by linarith
  have hCd : 0 ≤ GaussianLean.foldOneConst 1 ((d : ℝ) + 1) d := GaussianLean.foldOneConst_nonneg zero_le_one
  have hπ : 0 < π := Real.pi_pos
  refine ⟨?_, fun ε hε => ?_⟩
  · obtain ⟨C₀, hC₀, hb⟩ := christoffel_bound_gen hD CF M _ _ hCF hCd
    refine ⟨C₀, hC₀, fun h hh hh1 F hF hFm hper hratio T hT a N hN0 hN ω => ?_⟩
    exact hb F hF hFm hratio T (fun t ht => (hT t ht).1) _
      (localMass_gridNorm (Fh := fun _ => F) hh hh1 hFm hper (fun t ht => (hT t ht).2)
        (by have : (0 : ℝ) < π / h := by positivity
            linarith) hr) a N hN0 hN ω
  · obtain ⟨R, η, hR, hη, hs⟩ := christoffel_sharp_gen hD hD0 CF M _ _ hCF hCd ε hε
    refine ⟨R, η, hR, hη, fun h hh hh1 hRh F hF hFm hper hratio T hT ω hκ a N hN0 hN => ?_⟩
    exact hs F hF hFm hratio T (fun t ht => (hT t ht).1) _
      (localMass_gridNorm (Fh := fun _ => F) hh hh1 hFm hper (fun t ht => (hT t ht).2) hRh hr) ω hκ a N hN0 hN

/-- **`lem:christoffel` for every periodic `F`** (no remaining input): `christoffel_grid` with the periodic local
masses discharged, for `Λ_h^*`-periodic `F_h > 0` with the ratio bound and `GridGrad`, and designs `T ⊂ D ∩ hℤ^d`. -/
theorem christoffel_grid_periodic {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (F : ℝ → E → ℝ) {Cg CF M : ℝ} (hCF : 0 ≤ CF)
    (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω) (hmeas : ∀ h, Measurable (F h))
    (hper : ∀ h, 0 < h → ∀ q ω, F h (ω + dualPt h q) = F h ω)
    (hratio : ∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, F h ω ≤ CF * (1 + ‖ζ‖) ^ M * F h (ω - ζ))
    (hg : GridGrad F Cg) :
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h, 0 < h → h ≤ 1 → ∀ (T : Finset E),
      (∀ t ∈ T, t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k) →
      ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N → gridNorm F h (trigPoly T a) ≤ ENNReal.ofReal N →
      ∀ ω, F h ω * ‖trigPoly T a ω‖ ^ 2 ≤ C₀ * N) ∧
    (∀ ε > 0, ∃ ρ₀ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ h, 0 < h → h ≤ h₀ → ∀ (T : Finset E),
      (∀ t ∈ T, t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k) →
      ∀ ω ∈ Ch h, ρ₀ ≤ ‖ω‖ → ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N → gridNorm F h (trigPoly T a) ≤ ENNReal.ofReal N →
      F h ω * ‖trigPoly T a ω‖ ^ 2 ≤ (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ E) * N) := by
  have hr : (d : ℝ) < d + 1 := by linarith
  have hCd : 0 ≤ GaussianLean.foldOneConst 1 ((d : ℝ) + 1) d := GaussianLean.foldOneConst_nonneg zero_le_one
  have hπ : 0 < π := Real.pi_pos
  obtain ⟨h1, h2⟩ := christoffel_grid hD hD0 F (r := (d : ℝ) + 1) hCF hCd hpos hmeas hratio hg
  refine ⟨?_, fun ε hε => ?_⟩
  · obtain ⟨C₀, hC₀, hb⟩ := h1
    exact ⟨C₀, hC₀, fun h hh hh1 T hT => hb h hh hh1 T (fun t ht => (hT t ht).1)
      (localMass_gridNorm hh hh1 (hmeas h) (hper h hh) (fun t ht => (hT t ht).2)
        (by have : (0 : ℝ) < π / h := by positivity
            linarith) hr)⟩
  · obtain ⟨ρ₀, h₀, R, hh₀, hh₀1, -, hRh, hs⟩ := h2 ε hε
    refine ⟨ρ₀, h₀, hh₀, hh₀1, fun h hh hhh₀ T hT => hs h hh hhh₀ T (fun t ht => (hT t ht).1) ?_⟩
    refine localMass_gridNorm hh (hhh₀.trans hh₀1) (hmeas h) (hper h hh) (fun t ht => (hT t ht).2)
      (hRh.trans_le ?_) hr
    exact div_le_div_of_nonneg_left hπ.le hh hhh₀

/-- **Weighted Christoffel bound for periodic `F`** (`lem:pc-facts`(ii), first part, no remaining input):
`christoffel_grid_weight` with the periodic local masses discharged. -/
theorem christoffel_grid_weight_periodic {D : Set E} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal)
    (F : ℝ → E → ℝ) {Cg CF M : ℝ} (hCF : 0 ≤ CF)
    (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω) (hmeas : ∀ h, Measurable (F h))
    (hper : ∀ h, 0 < h → ∀ q ω, F h (ω + dualPt h q) = F h ω)
    (hratio : ∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, F h ω ≤ CF * (1 + ‖ζ‖) ^ M * F h (ω - ζ))
    (hg : GridGrad F Cg) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h, 0 < h → h ≤ 1 → ∀ (T : Finset E),
      (∀ t ∈ T, t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k) → ∀ (ω : E) (μ lam : ℝ),
      (∀ κ : ℝ, (∀ a : E → ℂ, gridNorm F h (trigPoly T a) ≤ 1 → F h ω * ‖trigPoly T a ω‖ ^ 2 ≤ κ) →
        μ ≤ κ * lam) → μ ≤ C₀ * lam := by
  obtain ⟨C₀, hC₀, hb⟩ := (christoffel_grid_periodic hD hD0 F hCF hpos hmeas hper hratio hg).1
  refine ⟨C₀, hC₀, fun h hh hh1 T hT ω μ lam hμ => hμ C₀ fun a ha => ?_⟩
  have := hb h hh hh1 T hT a 1 zero_le_one (by rwa [ENNReal.ofReal_one]) ω
  rwa [mul_one] at this

/-- **`lem:christoffel`, uniform form** (no remaining input): the constants depend only on `D`, `C_F`, `M`, `C_g`
(and `d`), not on the family. (1) There is `C₀` with `F_h(ω)|p(ω)|² ≤ C₀N` for every `0 < h ≤ 1`, every measurable
`Λ_h^*`-periodic `F_h > 0` with the ratio bound `(C_F, M)`, `T ⊂ D ∩ hℤ^d`, `‖p‖²_{F,h} ≤ N`; (2) for every `ε > 0`
there are `ρ₀`, `h₀` with `F_h(ω)|p(ω)|² ≤ (1+ε)|D̄|(2π)^{-d}N` for every family `F` with these properties and
`GridGrad F C_g`, `0 < h ≤ h₀`, `ω ∈ C_h`, `|ω| ≥ ρ₀`. Applied to `F = f_{θ,h}`, `θ ∈ Θ'`, this is the uniformity in
`θ` of `lem:christoffel`. -/
theorem christoffel_grid_periodic_unif {D : Set E} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) {CF M Cg : ℝ} (hCF : 0 ≤ CF) (hCg : 0 ≤ Cg) :
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h, 0 < h → h ≤ 1 → ∀ F : E → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ q ω, F (ω + dualPt h q) = F ω) → (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset E), (∀ t ∈ T, t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k) →
      ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N → gridNorm (fun _ => F) h (trigPoly T a) ≤ ENNReal.ofReal N →
      ∀ ω, F ω * ‖trigPoly T a ω‖ ^ 2 ≤ C₀ * N) ∧
    (∀ ε > 0, ∃ ρ₀ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ F : ℝ → E → ℝ, (∀ h, 0 < h → ∀ ω, 0 < F h ω) →
      (∀ h, Measurable (F h)) → (∀ h, 0 < h → ∀ q ω, F h (ω + dualPt h q) = F h ω) →
      (∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, F h ω ≤ CF * (1 + ‖ζ‖) ^ M * F h (ω - ζ)) → GridGrad F Cg →
      ∀ h, 0 < h → h ≤ h₀ → ∀ (T : Finset E),
      (∀ t ∈ T, t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k) →
      ∀ ω ∈ Ch h, ρ₀ ≤ ‖ω‖ → ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N → gridNorm F h (trigPoly T a) ≤ ENNReal.ofReal N →
      F h ω * ‖trigPoly T a ω‖ ^ 2 ≤ (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ E) * N) := by
  obtain ⟨hb1, hb2⟩ := christoffel_periodic hD hD0 CF M hCF
  refine ⟨hb1, fun ε hε => ?_⟩
  obtain ⟨R, η, hR, hη, hs⟩ := hb2 ε hε
  obtain ⟨ρ, -, hρ⟩ := kappa_of_gridGrad_unif hCg hR hη
  have hπ : 0 < π := Real.pi_pos
  set h₀ := min 1 (π / (R + 1))
  have hh₀ : 0 < h₀ := lt_min one_pos (by positivity)
  have hRh : R < π / h₀ := by
    have : π / (π / (R + 1)) ≤ π / h₀ := div_le_div_of_nonneg_left hπ.le hh₀ (min_le_right _ _)
    rw [div_div_cancel₀ hπ.ne'] at this
    linarith
  refine ⟨ρ, h₀, hh₀, min_le_left _ _, fun F hF hFm hper hratio hg h hh hhh₀ T hT ω hω hωρ a N hN0 hN => ?_⟩
  have hh1 : h ≤ 1 := hhh₀.trans (min_le_left _ _)
  exact hs h hh hh1 (hRh.trans_le (div_le_div_of_nonneg_left hπ.le hh hhh₀)) (F h) (hF h hh) (hFm h)
    (hper h hh) (hratio h hh hh1) T hT ω (fun ζ hζ => hρ F hg hF h hh ω hω hωρ ζ hζ) a N hN0 hN

/-! ### Integral consequences of the Christoffel bound (`lem:pc-facts`(ii)) -/

/-- **Mass of a ball under a bounded density**: if `k ≤ C₀` on `S` and `g ≤ M` on `S ∩ B̄(0,A)`, then
`∫_{S∩B̄(0,A)} g k ≤ C₀|B₁|A^dM` (`|B₁| = volume (ball 0 1)`). -/
theorem setLIntegral_ball_mul_le {S : Set E} (hS : MeasurableSet S) {k g : E → ℝ≥0∞} {C₀ M : ℝ≥0∞}
    (hk : ∀ ω ∈ S, k ω ≤ C₀) {A : ℝ} (hA : 0 ≤ A) (hg : ∀ ω ∈ S ∩ Metric.closedBall 0 A, g ω ≤ M) :
    ∫⁻ ω in S ∩ Metric.closedBall 0 A, g ω * k ω ≤
      C₀ * volume (Metric.ball (0 : E) 1) * ENNReal.ofReal (A ^ d) * M := by
  have hm : MeasurableSet (S ∩ Metric.closedBall (0 : E) A) := hS.inter Metric.isClosed_closedBall.measurableSet
  calc ∫⁻ ω in S ∩ Metric.closedBall 0 A, g ω * k ω ≤ ∫⁻ _ in S ∩ Metric.closedBall 0 A, M * C₀ :=
        setLIntegral_mono' hm fun ω hω => mul_le_mul' (hg ω hω) (hk ω hω.1)
    _ = M * C₀ * volume (S ∩ Metric.closedBall (0 : E) A) := setLIntegral_const _ _
    _ ≤ M * C₀ * volume (Metric.closedBall (0 : E) A) := by gcongr; exact inter_subset_right
    _ = C₀ * volume (Metric.ball (0 : E) 1) * ENNReal.ofReal (A ^ d) * M := by
        rw [Measure.addHaar_closedBall _ _ hA, finrank_euclideanSpace, Fintype.card_fin]; ring

/-- **Tail under a bounded density**: if `k ≤ C₀ < ∞` on `S`, then `∫_{S∩{|ω|>A}} g k ≤ C₀∫_{S∩{|ω|>A}} g`. -/
theorem setLIntegral_far_mul_le {S : Set E} (hS : MeasurableSet S) {k : E → ℝ≥0∞} {C₀ : ℝ≥0∞} (hC₀ : C₀ ≠ ⊤)
    (hk : ∀ ω ∈ S, k ω ≤ C₀) (A : ℝ) (g : E → ℝ≥0∞) :
    ∫⁻ ω in S ∩ {ω | A < ‖ω‖}, g ω * k ω ≤ C₀ * ∫⁻ ω in S ∩ {ω | A < ‖ω‖}, g ω := by
  have hm : MeasurableSet (S ∩ {ω : E | A < ‖ω‖}) :=
    hS.inter (measurableSet_lt measurable_const measurable_norm)
  rw [← lintegral_const_mul' _ _ hC₀]
  exact setLIntegral_mono' hm fun ω hω => by rw [mul_comm]; exact mul_le_mul' (hk ω hω.1) le_rfl

/-- The grid Christoffel density `F_h(ω)k_F(ω) = F_h(ω) sup{|p(ω)|² : ‖p‖²_{F,h} ≤ 1}`, `p` with frequencies in `T`
(so `Π(ω,ω) = gridChrist F h T (-ω)` for even `F`, `lem:christoffel`); `μ = Π(ω,ω)dω` on `C_h`. -/
def gridChrist (F : ℝ → E → ℝ) (h : ℝ) (T : Finset E) (ω : E) : ℝ≥0∞ :=
  ENNReal.ofReal (F h ω) * ⨆ (a : E → ℂ) (_ : gridNorm F h (trigPoly T a) ≤ 1), ‖trigPoly T a ω‖ₑ ^ 2

/-- A pointwise bound `F_h(ω)|p(ω)|² ≤ C₀N` for `‖p‖²_{F,h} ≤ N` bounds the grid Christoffel density by `C₀`. -/
lemma gridChrist_le {F : ℝ → E → ℝ} {h : ℝ} {T : Finset E} {ω : E} {C₀ : ℝ} (hF : 0 ≤ F h ω)
    (hb : ∀ (a : E → ℂ) (N : ℝ), 0 ≤ N → gridNorm F h (trigPoly T a) ≤ ENNReal.ofReal N →
      F h ω * ‖trigPoly T a ω‖ ^ 2 ≤ C₀ * N) :
    gridChrist F h T ω ≤ ENNReal.ofReal C₀ := by
  unfold gridChrist
  rw [ENNReal.mul_iSup]
  refine iSup_le fun a => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun ha => ?_
  have := hb a 1 zero_le_one (by rwa [ENNReal.ofReal_one])
  rw [mul_one] at this
  calc ENNReal.ofReal (F h ω) * ‖trigPoly T a ω‖ₑ ^ 2 = ENNReal.ofReal (F h ω * ‖trigPoly T a ω‖ ^ 2) := by
        rw [ENNReal.ofReal_mul hF, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ ENNReal.ofReal C₀ := ENNReal.ofReal_le_ofReal this

/-- **`lem:pc-facts`(ii), integral consequences** (no remaining input): for every periodic `F` as in
`christoffel_grid_periodic` there is `C₀` such that, for `0 < h ≤ 1`, every design `T ⊂ D ∩ hℤ^d` and
`μ = F_hk_F dω` on `C_h`: `μ ≤ C₀dω`, `∫_{|ω|≤A}|g|dμ ≤ C₀|B₁|A^d sup_{|ω|≤A}|g|` and
`∫_{|ω|>A}g²dμ ≤ C₀∫_{C_h∩{|ω|>A}}g²dω`. -/
theorem pc_facts_ii_integrals {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (F : ℝ → E → ℝ) {Cg CF M : ℝ} (hCF : 0 ≤ CF)
    (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω) (hmeas : ∀ h, Measurable (F h))
    (hper : ∀ h, 0 < h → ∀ q ω, F h (ω + dualPt h q) = F h ω)
    (hratio : ∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, F h ω ≤ CF * (1 + ‖ζ‖) ^ M * F h (ω - ζ))
    (hg : GridGrad F Cg) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h, 0 < h → h ≤ 1 → ∀ (T : Finset E),
      (∀ t ∈ T, t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k) →
      (∀ ω, gridChrist F h T ω ≤ ENNReal.ofReal C₀) ∧
      (∀ (g : E → ℝ) (A Mg : ℝ), 0 ≤ A → (∀ ω ∈ Ch h ∩ Metric.closedBall 0 A, |g ω| ≤ Mg) →
        ∫⁻ ω in Ch h ∩ Metric.closedBall 0 A, ‖g ω‖ₑ * gridChrist F h T ω ≤
          ENNReal.ofReal C₀ * volume (Metric.ball (0 : E) 1) * ENNReal.ofReal (A ^ d) * ENNReal.ofReal Mg) ∧
      (∀ (g : E → ℝ) (A : ℝ),
        ∫⁻ ω in Ch h ∩ {ω | A < ‖ω‖}, ‖g ω‖ₑ ^ 2 * gridChrist F h T ω ≤
          ENNReal.ofReal C₀ * ∫⁻ ω in Ch h ∩ {ω | A < ‖ω‖}, ‖g ω‖ₑ ^ 2) := by
  obtain ⟨C₀, hC₀, hb⟩ := (christoffel_grid_periodic hD hD0 F hCF hpos hmeas hper hratio hg).1
  refine ⟨C₀, hC₀, fun h hh hh1 T hT => ?_⟩
  have hk : ∀ ω, gridChrist F h T ω ≤ ENNReal.ofReal C₀ := fun ω =>
    gridChrist_le (hpos h hh ω).le fun a N hN hN' => hb h hh hh1 T hT a N hN hN' ω
  refine ⟨hk, fun g A Mg hA hgM => ?_, fun g A => ?_⟩
  · refine setLIntegral_ball_mul_le (measurableSet_Ch h) (fun ω _ => hk ω) hA fun ω hω => ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hgM ω hω)
  · exact setLIntegral_far_mul_le (measurableSet_Ch h) ENNReal.ofReal_ne_top (fun ω _ => hk ω) A _

end GaussianLean.Christoffel
