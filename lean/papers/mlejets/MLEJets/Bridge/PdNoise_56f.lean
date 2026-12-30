import MLEJets.Bridge.PdWeights_56f
import GaussianLean.Tapers.CloseTestVectors

/-!
# `lem:pd-weights`, `eq:pd-AA`, the noise part of the test vectors

Paper: `supp/part2.tex`, Lemma `lem:pd-weights`, second claim.

* **`noise_form_56f`**: `|n∑_t|a_t(H)|² - ∫|H|²/ρ| ≤ (ε/c_ρ)‖H‖₂² + C‖H‖₂ sup_{|z|≤2r}‖H(·+z)-H‖₂` (`eq:pd-AA` with `g = g'` and the
  shift in place of the gradient).
* **`noise_taper_56f`**: for `H = χ∑_kc_ke^{-i⟨k,·⟩}`, `|k| ≤ K_n`, `r_nK_n → 0`: `|n∑_t|a_t(H)|² - ∫|H|²/ρ| ≤ ζ∑|c_k|²` eventually.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Set Metric Module GaussianLean GaussianLean.Taper
open scoped ENNReal ComplexConjugate

namespace MLEJets.DensityR56f

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The double integral of the shift. -/
lemma shift_double_56f {H : E → ℂ} (hH : Continuous H) (hHc : HasCompactSupport H) {R s : ℝ} (hs : 0 ≤ s)
    (hsh : ∀ z : E, ‖z‖ ≤ R → ∫ x, ‖H (x + z) - H x‖ ^ 2 ≤ s ^ 2) :
    Integrable (fun x => ‖H x‖ * ∫ z in closedBall (0 : E) R, ‖H (x + z) - H x‖) ∧
    ∫ x, ‖H x‖ * ∫ z in closedBall (0 : E) R, ‖H (x + z) - H x‖ ≤
      volume.real (closedBall (0 : E) R) * (Real.sqrt (∫ x, ‖H x‖ ^ 2) * s) := by
  obtain ⟨M, hM⟩ := hHc.exists_bound_of_continuous hH
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfin : volume (closedBall (0 : E) R) < ⊤ := measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : E) R)) := ⟨by simpa using hfin⟩
  have hi0 : Integrable fun x => ‖H x‖ := (hH.norm).integrable_of_hasCompactSupport hHc.norm
  have hint : Integrable (Function.uncurry fun (x z : E) => ‖H x‖ * ‖H (x + z) - H x‖)
      (volume.prod (volume.restrict (closedBall (0 : E) R))) := by
    have hb : Integrable (fun p : E × E => ‖H p.1‖ * (2 * M)) (volume.prod (volume.restrict (closedBall (0 : E) R))) :=
      Integrable.mul_prod (f := fun x => ‖H x‖) (g := fun _ => 2 * M) hi0 (integrable_const _)
    refine hb.mono' (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    linarith [norm_sub_le (H (p.1 + p.2)) (H p.1), hM (p.1 + p.2), hM p.1]
  have e : ∀ x, ‖H x‖ * ∫ z in closedBall (0 : E) R, ‖H (x + z) - H x‖ =
      ∫ z in closedBall (0 : E) R, ‖H x‖ * ‖H (x + z) - H x‖ := fun x => (integral_const_mul _ _).symm
  simp_rw [e]
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  have hcs : ∀ z : E, ‖z‖ ≤ R → ∫ x, ‖H x‖ * ‖H (x + z) - H x‖ ≤ Real.sqrt (∫ x, ‖H x‖ ^ 2) * s := by
    intro z hz
    have hG : Continuous fun x => H (x + z) - H x := by fun_prop
    have hGc : HasCompactSupport fun x => H (x + z) - H x :=
      (hHc.comp_homeomorph (Homeomorph.addRight z)).sub hHc
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure E)) (p := 2) (q := 2) (by constructor <;> norm_num)
      (Eventually.of_forall fun x => norm_nonneg (H x)) (Eventually.of_forall fun x => norm_nonneg (H (x + z) - H x))
      (by simpa using (hH.memLp_of_hasCompactSupport hHc (p := 2)).norm) (by simpa using (hG.memLp_of_hasCompactSupport hGc (p := 2)).norm)
    refine h.trans ?_
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact (Real.sqrt_le_sqrt (hsh z hz)).trans (le_of_eq (Real.sqrt_sq hs))
  calc ∫ z in closedBall (0 : E) R, ∫ x, ‖H x‖ * ‖H (x + z) - H x‖ ≤
      ∫ z in closedBall (0 : E) R, Real.sqrt (∫ x, ‖H x‖ ^ 2) * s := by
        refine setIntegral_mono_on hint.integral_prod_right (integrable_const _) isClosed_closedBall.measurableSet fun z hz => ?_
        exact hcs z (by simpa using hz)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

set_option maxHeartbeats 1000000 in
/-- **`eq:pd-AA`** with `g = g' = H`: `|n∑_t|a_t(H)|² - ∫|H|²/ρ| ≤ (ε/c_ρ)‖H‖² + nbC_W|B_{2r}|‖H‖ sup_{|z|≤2r}‖H(·+z)-H‖`. -/
theorem noise_form_56f {N : ℕ} {t : Fin N → E} {u : Fin N → E → ℝ} (hum : ∀ j, Measurable (u j)) {b CW r : ℝ} (hb0 : 0 ≤ b)
    (hub : ∀ j y, |u j y| ≤ b) (hus : ∀ y, ∑ j, |u j y| ≤ CW) (hsu : ∀ j y, r < dist (t j) y → u j y = 0) {ρ : E → ℝ}
    {K₀ : Set E} {cρ ε : ℝ} (hcρ : 0 < cρ) (hρ : ∀ z ∈ K₀, cρ ≤ ρ z) (hε0 : 0 ≤ ε)
    (hε : ∀ z ∈ K₀, |N * ρ z * (∑ j, u j z * ∫ y, u j y) - 1| ≤ ε)
    {H : E → ℂ} (hH : Continuous H) (hHc : HasCompactSupport H) (hHK : ∀ x, x ∉ K₀ → H x = 0)
    (hHρ : Integrable fun x => ‖H x‖ ^ 2 / ρ x) {s : ℝ} (hs : 0 ≤ s)
    (hsh : ∀ z : E, ‖z‖ ≤ 2 * r → ∫ x, ‖H (x + z) - H x‖ ^ 2 ≤ s ^ 2) :
    |N * ∑ j, ‖lprCoef u H j‖ ^ 2 - ∫ x, ‖H x‖ ^ 2 / ρ x| ≤
      ε / cρ * (∫ x, ‖H x‖ ^ 2) +
        N * (b * CW * (volume.real (closedBall (0 : E) (2 * r)) * (Real.sqrt (∫ x, ‖H x‖ ^ 2) * s))) := by
  classical
  have hCW : 0 ≤ CW := (Finset.sum_nonneg fun j _ => abs_nonneg (u j 0)).trans (hus 0)
  obtain ⟨M, hM⟩ := hHc.exists_bound_of_continuous hH
  have hui : ∀ j, Integrable (u j) := by
    intro j
    have h1 : IntegrableOn (fun _ : E => b) (closedBall (t j) r) := integrableOn_const measure_closedBall_lt_top.ne
    have h2 := (integrable_indicator_iff isClosed_closedBall.measurableSet).2 h1
    refine h2.mono' (hum j).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ closedBall (t j) r
    · rw [indicator_of_mem hy]; exact hub j y
    · rw [indicator_of_notMem hy, hsu j y (by rw [dist_comm]; simpa using hy)]; simp
  have huci : ∀ j, Integrable fun y => (u j y : ℂ) := fun j => (hui j).ofReal
  have hHi : Integrable H := hH.integrable_of_hasCompactSupport hHc
  have hH2i : Integrable fun x => ‖H x‖ ^ 2 := by
    have := (hH.memLp_of_hasCompactSupport hHc (p := 2) (μ := volume)).integrable_norm_pow (by norm_num)
    simpa using this
  have huH : ∀ j, Integrable fun y => (u j y : ℂ) * H y := fun j =>
    hHi.bdd_mul (c := b) (Complex.measurable_ofReal.comp (hum j)).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa using hub j y)
  have huH2 : ∀ j, Integrable fun y => u j y * ‖H y‖ ^ 2 := fun j =>
    hH2i.bdd_mul (c := b) (hum j).aestronglyMeasurable (Eventually.of_forall fun y => by simpa using hub j y)
  set w : Fin N → ℝ := fun j => ∫ y, u j y with hw
  have hdiff : ∀ j x, Integrable fun y => |u j y| * ‖H y - H x‖ := fun j x => by
    refine ((hui j).abs.mul_const (2 * M)).mono' (((hum j).abs.mul (hH.measurable.sub_const _).norm).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (H y) (H x), hM y, hM x]) (abs_nonneg _)
  -- `w_jH(x) - a_j`
  have hwa : ∀ j x, ‖(w j : ℂ) * H x - lprCoef u H j‖ ≤ ∫ y, |u j y| * ‖H y - H x‖ := by
    intro j x
    have e : (w j : ℂ) * H x - lprCoef u H j = ∫ y, (u j y : ℂ) * (H x - H y) := by
      simp only [w, lprCoef]
      rw [← integral_complex_ofReal, ← integral_mul_const, ← integral_sub ((huci j).mul_const _) (huH j)]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only [mul_sub])
    rw [e]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun y => ?_)))
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev (H x)]
  set Φ : E → ℝ := fun x => ∫ z in closedBall (0 : E) (2 * r), ‖H (x + z) - H x‖ with hΦ
  obtain ⟨hΦi, hΦle⟩ := shift_double_56f hH hHc hs hsh
  -- the kernel
  have hker : ∀ x, ∑ j, |u j x| * ∫ y, |u j y| * ‖H y - H x‖ ≤ b * CW * Φ x := by
    intro x
    have h1 : ∀ j, |u j x| * ∫ y, |u j y| * ‖H y - H x‖ ≤ |u j x| * (b * Φ x) := by
      intro j
      by_cases hj : u j x = 0
      · simp [hj]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hjx : dist (t j) x ≤ r := by by_contra hc; exact hj (hsu j x (not_le.1 hc))
      have hc : Continuous fun z => ‖H (x + z) - H x‖ := by fun_prop
      have hI : IntegrableOn (fun z => ‖H (x + z) - H x‖) (closedBall (0 : E) (2 * r)) :=
        hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      rw [← integral_add_left_eq_self (fun y => |u j y| * ‖H y - H x‖) x]
      calc ∫ z, |u j (x + z)| * ‖H (x + z) - H x‖ ≤
          ∫ z, (closedBall (0 : E) (2 * r)).indicator (fun z => b * ‖H (x + z) - H x‖) z := by
            refine integral_mono ((hdiff j x).comp_add_left x)
              ((integrable_indicator_iff isClosed_closedBall.measurableSet).2 (hI.const_mul b)) fun z => ?_
            by_cases hz : z ∈ closedBall (0 : E) (2 * r)
            · rw [indicator_of_mem hz]; exact mul_le_mul_of_nonneg_right (hub j _) (norm_nonneg _)
            · rw [indicator_of_notMem hz, hsu j (x + z) ?_]; · simp
              have hz' : 2 * r < ‖z‖ := by simpa using hz
              have : ‖z‖ ≤ dist (x + z) (t j) + dist (t j) x := by
                have := dist_triangle (x + z) (t j) x
                rwa [dist_eq_norm (x + z) x, add_sub_cancel_left] at this
              rw [dist_comm]; linarith
        _ = b * Φ x := by rw [integral_indicator isClosed_closedBall.measurableSet, integral_const_mul]
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [← Finset.sum_mul, mul_comm b CW, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hus x) (mul_nonneg hb0 (integral_nonneg fun _ => norm_nonneg _))
  -- each coefficient
  have hcoef : ∀ j, ‖lprCoef u H j‖ ^ 2 - w j * (∫ x, u j x * ‖H x‖ ^ 2) =
      -(∫ x, ((u j x : ℂ) * conj (H x)) * ((w j : ℂ) * H x - lprCoef u H j)).re := by
    intro j
    set a := lprCoef u H j with ha
    have huHc : Integrable fun x => (u j x : ℂ) * conj (H x) := by
      have := (Complex.conjCLE.toContinuousLinearMap).integrable_comp (huH j)
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp
    have hconja : ∫ x, (u j x : ℂ) * conj (H x) = conj a := by
      rw [ha, lprCoef, ← integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp)
    have h1 : ∀ x, ((u j x : ℂ) * conj (H x)) * ((w j : ℂ) * H x - a) =
        (w j : ℂ) * ((u j x * ‖H x‖ ^ 2 : ℝ) : ℂ) - ((u j x : ℂ) * conj (H x)) * a := by
      intro x
      have : conj (H x) * H x = ((‖H x‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; push_cast; ring
      push_cast at this ⊢
      linear_combination ((u j x : ℂ) * (w j : ℂ)) * this
    have h2 : ∫ x, ((u j x : ℂ) * conj (H x)) * ((w j : ℂ) * H x - a) =
        ((w j * (∫ x, u j x * ‖H x‖ ^ 2) - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [integral_congr_ae (Eventually.of_forall h1)]
      refine (integral_sub ((huH2 j).ofReal.const_mul _) (huHc.mul_const _)).trans ?_
      have h3 : ∫ x, (w j : ℂ) * ((u j x * ‖H x‖ ^ 2 : ℝ) : ℂ) = (w j : ℂ) * ((∫ x, u j x * ‖H x‖ ^ 2 : ℝ) : ℂ) := by
        rw [integral_const_mul, integral_complex_ofReal]
      have h4 : ∫ x, ((u j x : ℂ) * conj (H x)) * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [integral_mul_const, hconja, Complex.conj_mul']; push_cast; ring
      push_cast at h3 h4 ⊢
      exact congrArg₂ (· - ·) h3 h4
    rw [h2, Complex.ofReal_re]; ring
  have hbd : ∀ j x, ‖((u j x : ℂ) * conj (H x)) * ((w j : ℂ) * H x - lprCoef u H j)‖ ≤
      ‖H x‖ * (|u j x| * ∫ y, |u j y| * ‖H y - H x‖) := by
    intro j x
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    have := mul_le_mul_of_nonneg_left (hwa j x) (mul_nonneg (abs_nonneg (u j x)) (norm_nonneg (H x)))
    linarith
  have hcoefI : ∀ j, Integrable fun x => ‖((u j x : ℂ) * conj (H x)) * ((w j : ℂ) * H x - lprCoef u H j)‖ := by
    intro j
    have hm : Integrable fun x => (u j x : ℂ) * (conj (H x) * ((w j : ℂ) * H x - lprCoef u H j)) := by
      refine Integrable.bdd_mul (c := b) ?_ (Complex.measurable_ofReal.comp (hum j)).aestronglyMeasurable
        (Eventually.of_forall fun y => by simpa using hub j y)
      refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
      exact HasCompactSupport.mul_right (hHc.comp_left (map_zero _))
    refine hm.norm.congr (Eventually.of_forall fun x => by simp only [mul_assoc])
  have hsum : |∑ j, (‖lprCoef u H j‖ ^ 2 - w j * (∫ x, u j x * ‖H x‖ ^ 2))| ≤
      b * CW * (volume.real (closedBall (0 : E) (2 * r)) * (Real.sqrt (∫ x, ‖H x‖ ^ 2) * s)) := by
    calc |∑ j, (‖lprCoef u H j‖ ^ 2 - w j * (∫ x, u j x * ‖H x‖ ^ 2))| ≤
        ∑ j, ∫ x, ‖((u j x : ℂ) * conj (H x)) * ((w j : ℂ) * H x - lprCoef u H j)‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [hcoef j, abs_neg]
          exact (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)
      _ = ∫ x, ∑ j, ‖((u j x : ℂ) * conj (H x)) * ((w j : ℂ) * H x - lprCoef u H j)‖ :=
          (integral_finsetSum _ fun j _ => hcoefI j).symm
      _ ≤ ∫ x, b * CW * (‖H x‖ * Φ x) := by
          refine integral_mono (integrable_finsetSum _ fun j _ => hcoefI j) (hΦi.const_mul _) fun x => ?_
          refine (Finset.sum_le_sum fun j _ => hbd j x).trans ?_
          rw [← Finset.mul_sum]
          have := mul_le_mul_of_nonneg_left (hker x) (norm_nonneg (H x))
          linarith
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hΦle (mul_nonneg hb0 hCW)
  have hmain : |N * ∑ j, w j * (∫ x, u j x * ‖H x‖ ^ 2) - ∫ x, ‖H x‖ ^ 2 / ρ x| ≤ ε / cρ * ∫ x, ‖H x‖ ^ 2 := by
    have e : N * ∑ j, w j * (∫ x, u j x * ‖H x‖ ^ 2) = ∫ x, N * ∑ j, w j * (u j x * ‖H x‖ ^ 2) := by
      rw [integral_const_mul, integral_finsetSum _ fun j _ => (huH2 j).const_mul _]
      simp_rw [integral_const_mul]
    have hi : Integrable fun x => N * ∑ j, w j * (u j x * ‖H x‖ ^ 2) :=
      (integrable_finsetSum _ fun j _ => (huH2 j).const_mul _).const_mul _
    rw [e, ← integral_sub hi hHρ, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hi.sub hHρ).abs (hH2i.const_mul _) fun x => ?_)
    by_cases hx : x ∈ K₀
    · have h1 := hε x hx
      have hρx := lt_of_lt_of_le hcρ (hρ x hx)
      have e2 : N * ∑ j, w j * (u j x * ‖H x‖ ^ 2) - ‖H x‖ ^ 2 / ρ x =
          ‖H x‖ ^ 2 / ρ x * (N * ρ x * (∑ j, u j x * ∫ y, u j y) - 1) := by
        have : ∑ j, w j * (u j x * ‖H x‖ ^ 2) = ‖H x‖ ^ 2 * ∑ j, u j x * ∫ y, u j y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [w]; ring
        rw [this]; field_simp
      show |N * ∑ j, w j * (u j x * ‖H x‖ ^ 2) - ‖H x‖ ^ 2 / ρ x| ≤ _
      rw [e2, abs_mul, abs_of_nonneg (by positivity)]
      calc ‖H x‖ ^ 2 / ρ x * |N * ρ x * (∑ j, u j x * ∫ y, u j y) - 1| ≤ ‖H x‖ ^ 2 / cρ * ε := by
            refine mul_le_mul ?_ h1 (abs_nonneg _) (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) hcρ (hρ x hx)
        _ = _ := by ring
    · simp [hHK x hx]
  have e3 : N * ∑ j, ‖lprCoef u H j‖ ^ 2 - ∫ x, ‖H x‖ ^ 2 / ρ x =
      N * ∑ j, (‖lprCoef u H j‖ ^ 2 - w j * (∫ x, u j x * ‖H x‖ ^ 2)) +
        (N * ∑ j, w j * (∫ x, u j x * ‖H x‖ ^ 2) - ∫ x, ‖H x‖ ^ 2 / ρ x) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N), add_comm]
  exact add_le_add hmain (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

lemma norm_tvComb_sq_56f (χ : E → ℝ) (L : ℝ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (x : E) :
    ‖tvComb χ L S c x‖ ^ 2 = χ x ^ 2 * ‖∑ n ∈ S, c n * emi (lat L n) x‖ ^ 2 := by
  rw [tvComb, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma continuous_emi_56f (m : E) : Continuous (emi m) := by unfold emi; fun_prop

lemma continuous_tvComb_56f {χ : E → ℝ} (hχ : Continuous χ) (L : ℝ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    Continuous (tvComb χ L S c) :=
  (Complex.continuous_ofReal.comp hχ).mul (continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_emi_56f _))

lemma tvComb_L2_56f (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {χ : E → ℝ} (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (hsupp : Function.support χ ⊆ cube a0 L) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ∫ x, ‖tvComb χ L S c x‖ ^ 2 ≤ B ^ 2 * (L ^ d * ∑ n ∈ S, ‖c n‖ ^ 2) := by
  simp_rw [norm_tvComb_sq_56f]; exact (taper_laurent a0 hL hc hB hsupp S c).2.2

lemma tvComb_cs_56f {χ : E → ℝ} (hχ : HasCompactSupport χ) (L : ℝ) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    HasCompactSupport (tvComb χ L S c) :=
  HasCompactSupport.mul_right (hχ.comp_left Complex.ofReal_zero)

lemma integrable_norm_sq_56f {H : E → ℂ} (hH : Continuous H) (hHc : HasCompactSupport H) : Integrable fun x => ‖H x‖ ^ 2 := by
  have := (hH.memLp_of_hasCompactSupport hHc (p := 2) (μ := volume)).integrable_norm_pow (by norm_num)
  simpa using this

/-- **The shift of a tapered trigonometric polynomial.** -/
theorem shift_taper_56f {χ : E → ℝ} (hχ : IsTaper χ) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : tsupport χ ⊆ interior (cube a0 L))
    {B : ℝ} (hB : ∀ x, |χ x| ≤ B) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (S : Finset (Fin d → ℤ)) (K : ℝ), 1 ≤ K → (∀ n ∈ S, ‖lat L n‖ ≤ K) → ∀ (c : (Fin d → ℤ) → ℂ) (z : E),
      ‖z‖ ≤ δ → ∫ x, ‖tvComb χ L S c (x + z) - tvComb χ L S c x‖ ^ 2 ≤ C * (K * ‖z‖) ^ 2 * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  classical
  obtain ⟨Λ, hΛ⟩ := (hχ.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ _)).lipschitzWith_of_hasCompactSupport hχ.compact (by simp)
  obtain ⟨δ, hδ, hδs⟩ := hχ.compact.isCompact.exists_cthickening_subset_open isOpen_interior hsupp
  refine ⟨2 * (L ^ d * (Λ ^ 2 + B ^ 2)), δ, by positivity, hδ, fun S K hK hS c z hz => ?_⟩
  have hc := hχ.smooth.continuous
  have hsupp0 : Function.support χ ⊆ cube a0 L := (subset_tsupport χ).trans (hsupp.trans interior_subset)
  set ψ : E → ℝ := fun y => χ y - χ (y - z) with hψ
  have hψc : Continuous ψ := by simp only [ψ]; fun_prop
  have hψB : ∀ y, |ψ y| ≤ Λ * ‖z‖ := fun y => by
    have := hΛ.dist_le_mul y (y - z)
    rwa [Real.dist_eq, dist_eq_norm, sub_sub_cancel] at this
  have hψs : Function.support ψ ⊆ cube a0 L := by
    intro y hy
    by_cases h1 : χ y = 0
    · have h2 : χ (y - z) ≠ 0 := by intro h2; exact hy (by simp [ψ, h1, h2])
      refine interior_subset (hδs ?_)
      refine mem_cthickening_of_dist_le y (y - z) δ _ (subset_tsupport χ h2) ?_
      rwa [dist_eq_norm, sub_sub_cancel]
    · exact hsupp0 h1
  set c' : (Fin d → ℤ) → ℂ := fun n => c n * (emi (lat L n) z - 1) with hc'
  have hadd : ∀ (m x : E), emi m (x + z) = emi m x * emi m z := fun m x => by
    unfold emi; rw [← Complex.exp_add, inner_add_left]; push_cast; ring_nf
  have e : ∀ x, tvComb χ L S c (x + z) - tvComb χ L S c x = tvComb ψ L S c (x + z) + tvComb χ L S c' x := by
    intro x
    simp only [tvComb, ψ, c', add_sub_cancel_right]
    have h1 : ∑ n ∈ S, c n * (emi (lat L n) z - 1) * emi (lat L n) x =
        (∑ n ∈ S, c n * emi (lat L n) (x + z)) - ∑ n ∈ S, c n * emi (lat L n) x := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ => by rw [hadd]; ring
    rw [h1]; push_cast; ring
  have hc'n : ∑ n ∈ S, ‖c' n‖ ^ 2 ≤ (K * ‖z‖) ^ 2 * ∑ n ∈ S, ‖c n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have h1 : ‖emi (lat L n) z - 1‖ ≤ K * ‖z‖ := by
      have h2 : emi (lat L n) z = Complex.exp (Complex.I * ((-(inner ℝ z (lat L n)) : ℝ) : ℂ)) := by
        unfold emi; congr 1; push_cast; ring
      rw [h2]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_neg]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hS n hn) (norm_nonneg _)
    simp only [c']
    rw [norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by positivity)
  have hψcs : HasCompactSupport ψ := hasCompactSupport_of_support_cube a0 L hψs
  have hi1 := integrable_norm_sq_56f (continuous_tvComb_56f hψc L S c) (tvComb_cs_56f hψcs L S c)
  have hi2 := integrable_norm_sq_56f (continuous_tvComb_56f hc L S c') (tvComb_cs_56f hχ.compact L S c')
  have hA := tvComb_L2_56f a0 hL hψc hψB hψs S c
  have hB' := tvComb_L2_56f a0 hL hc hB hsupp0 S c'
  have hi1' := hi1.comp_add_right z
  calc ∫ x, ‖tvComb χ L S c (x + z) - tvComb χ L S c x‖ ^ 2 ≤
      ∫ x, (2 * ‖tvComb ψ L S c (x + z)‖ ^ 2 + 2 * ‖tvComb χ L S c' x‖ ^ 2) := by
        refine integral_mono ?_ ((hi1'.const_mul 2).add (hi2.const_mul 2)) fun x => ?_
        · exact integrable_norm_sq_56f (by have := continuous_tvComb_56f hc L S c; fun_prop)
            (((tvComb_cs_56f hχ.compact L S c).comp_homeomorph (Homeomorph.addRight z)).sub (tvComb_cs_56f hχ.compact L S c))
        · show ‖_‖ ^ 2 ≤ _
          rw [e]
          have := norm_add_le (tvComb ψ L S c (x + z)) (tvComb χ L S c' x)
          nlinarith [norm_nonneg (tvComb ψ L S c (x + z) + tvComb χ L S c' x), sq_nonneg (‖tvComb ψ L S c (x + z)‖ - ‖tvComb χ L S c' x‖),
            norm_nonneg (tvComb ψ L S c (x + z)), norm_nonneg (tvComb χ L S c' x)]
    _ = 2 * (∫ x, ‖tvComb ψ L S c x‖ ^ 2) + 2 * ∫ x, ‖tvComb χ L S c' x‖ ^ 2 := by
        rw [integral_add (hi1'.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul,
          integral_add_right_eq_self (fun x => ‖tvComb ψ L S c x‖ ^ 2) z]
    _ ≤ 2 * ((Λ * ‖z‖) ^ 2 * (L ^ d * ∑ n ∈ S, ‖c n‖ ^ 2)) + 2 * (B ^ 2 * (L ^ d * ((K * ‖z‖) ^ 2 * ∑ n ∈ S, ‖c n‖ ^ 2))) := by
        have : B ^ 2 * (L ^ d * ∑ n ∈ S, ‖c' n‖ ^ 2) ≤ B ^ 2 * (L ^ d * ((K * ‖z‖) ^ 2 * ∑ n ∈ S, ‖c n‖ ^ 2)) := by gcongr
        linarith
    _ ≤ 2 * ((Λ * (K * ‖z‖)) ^ 2 * (L ^ d * ∑ n ∈ S, ‖c n‖ ^ 2)) + 2 * (B ^ 2 * (L ^ d * ((K * ‖z‖) ^ 2 * ∑ n ∈ S, ‖c n‖ ^ 2))) := by
        have : ‖z‖ ≤ K * ‖z‖ := le_mul_of_one_le_left (norm_nonneg _) hK
        gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **`eq:pd-AA` for the test functions**: `|n∑_t|a_t(H)|² - ∫|H|²/ρ| ≤ ζ∑|c_k|²` for `H = χ∑_kc_ke^{-i⟨k,·⟩}`, `|k| ≤ K_n`, `r_nK_n → 0`. -/
theorem noise_taper_56f {s : ℝ} {D : Set E} (hDb : Bornology.IsBounded D) {ρ : E → ℝ} {m : ℕ} {rr : ℕ → ℝ} {Kn : ℕ → ℕ}
    {x : ∀ n : ℕ, Fin (Kn n) → E} (h : AssNlequi_56f s D ρ m rr x) (hKn : Tendsto Kn atTop atTop) {K₀ K₁ : Set E}
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁) (hK01 : K₀ ⊆ interior K₁) (hKD : K₁ ⊆ interior D)
    {χ : E → ℝ} (hχ : IsTaper χ) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : tsupport χ ⊆ interior (cube a0 L))
    (hχK : tsupport χ ⊆ K₀) {Kk : ℕ → ℝ} (hKk : ∀ᶠ n in atTop, 1 ≤ Kk n) (hKr : Tendsto (fun n => Kk n * rr n) atTop (𝓝 0)) :
    ∀ ζ > 0, ∀ᶠ n in atTop, ∀ S : Finset (Fin d → ℤ), (∀ k ∈ S, ‖lat L k‖ ≤ Kk n) → ∀ c : (Fin d → ℤ) → ℂ,
      |Kn n * ∑ j, ‖lprCoef (uw_56f m K₁ (x n) (rr n)) (tvComb χ L S c) j‖ ^ 2 - ∫ y, ‖tvComb χ L S c y‖ ^ 2 / ρ y| ≤
        ζ * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  classical
  intro ζ hζ
  obtain ⟨cρ, hcρ, hρ⟩ := h.rho_pos
  obtain ⟨CW, κ', Cu, hκ', hCu, hCW, hwt⟩ := weights_lpr_56f h hKn hK₁ hKD
  have hc := hχ.smooth.continuous
  obtain ⟨B, hB⟩ := hχ.compact.exists_bound_of_continuous hc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hB' : ∀ x, |χ x| ≤ B := fun x => by simpa using hB x
  obtain ⟨C, δ, hC, hδ, hsh⟩ := shift_taper_56f hχ a0 hL hsupp hB'
  have hsupp0 : Function.support χ ⊆ cube a0 L := (subset_tsupport χ).trans (hsupp.trans interior_subset)
  have hV := V1_pos_56f d
  set V := volume.real (closedBall (0 : E) 1) with hVd
  set A := Real.sqrt (B ^ 2 * L ^ d) with hA
  set C2 := Cu * CW * (2 ^ d * V) * (A * (Real.sqrt C * 2)) with hC2
  have hC20 : 0 ≤ C2 := by positivity
  set ε := ζ * cρ / (2 * (B ^ 2 * L ^ d + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hr2 : Tendsto (fun n => 2 * rr n) atTop (𝓝 0) := by simpa using h.r_lim.const_mul 2
  have hsm : ∀ᶠ n in atTop, C2 * (Kk n * rr n) ≤ ζ / 2 := by
    have := hKr.const_mul C2
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  have hK01' : K₀ ⊆ closure D := fun y hy => subset_closure (interior_subset (hKD (interior_subset (hK01 hy))))
  filter_upwards [hwt, pd_weights_eps_56f hDb h hKn hK₀ hK₁ hK01 hKD hε0, h.r_pos, hr2.eventually (ge_mem_nhds hδ), hsm, hKk,
    hKn.eventually_ge_atTop 1] with n hw hwe hr hrδ hsmn hK1 hn1 S hS c
  obtain ⟨-, hub, hus, hsu, -, hum⟩ := hw
  have hn0 : (0 : ℝ) < Kn n := by exact_mod_cast hn1
  set H := tvComb χ L S c with hH
  set Sc := ∑ k ∈ S, ‖c k‖ ^ 2 with hSd
  have hS0 : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => by positivity
  have hHc : Continuous H := continuous_tvComb_56f hc L S c
  have hHcs : HasCompactSupport H := tvComb_cs_56f hχ.compact L S c
  have hHK : ∀ y, y ∉ K₀ → H y = 0 := fun y hy => by
    have : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hχK h)
    simp [H, tvComb, this]
  have hHρ : Integrable fun y => ‖H y‖ ^ 2 / ρ y := by
    have h1 : IntegrableOn (fun y => ‖H y‖ ^ 2 / ρ y) K₀ :=
      (((hHc.norm.pow 2).continuousOn).div (h.rho_cont.mono hK01') fun y hy =>
        (lt_of_lt_of_le hcρ (hρ y (hK01' hy))).ne').integrableOn_compact hK₀
    refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).1 h1
    by_contra hc'
    exact hy (by simp [hHK y hc'])
  have hL2 := tvComb_L2_56f a0 hL hc hB' hsupp0 S c
  have hsq : Real.sqrt (∫ y, ‖H y‖ ^ 2) ≤ A * Real.sqrt Sc := by
    rw [hA, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (hL2.trans (le_of_eq (by ring)))
  set sh := Real.sqrt C * (Kk n * (2 * rr n)) * Real.sqrt Sc with hshd
  have hsh0 : 0 ≤ sh := by positivity
  have hmain := noise_form_56f (t := x n) hum (by positivity : 0 ≤ Cu / (Kn n * rr n ^ d)) hub hus hsu hcρ (fun z hz => hρ z (hK01' hz)) hε0.le hwe
    hHc hHcs hHK hHρ hsh0 (fun z hz => by
      refine (hsh S (Kk n) hK1 hS c z (hz.trans hrδ)).trans ?_
      simp only [sh]
      rw [mul_pow (Real.sqrt C * _), Real.sq_sqrt hS0, mul_pow (Real.sqrt C), Real.sq_sqrt hC]
      gcongr)
  refine hmain.trans ?_
  have hvol : volume.real (closedBall (0 : E) (2 * rr n)) = 2 ^ d * rr n ^ d * V := by
    rw [ballVol_56f (by positivity)]; ring
  have h1 : ε / cρ * (∫ y, ‖H y‖ ^ 2) ≤ ζ / 2 * Sc := by
    calc ε / cρ * (∫ y, ‖H y‖ ^ 2) ≤ ε / cρ * ((B ^ 2 * L ^ d + 1) * Sc) := by
          refine mul_le_mul_of_nonneg_left (hL2.trans ?_) (by positivity)
          nlinarith
      _ = _ := by simp only [ε]; field_simp
  have h2 : Kn n * (Cu / (Kn n * rr n ^ d) * CW * (volume.real (closedBall (0 : E) (2 * rr n)) *
      (Real.sqrt (∫ y, ‖H y‖ ^ 2) * sh))) ≤ ζ / 2 * Sc := by
    calc _ ≤ Kn n * (Cu / (Kn n * rr n ^ d) * CW * (volume.real (closedBall (0 : E) (2 * rr n)) * (A * Real.sqrt Sc * sh))) := by gcongr
      _ = C2 * (Kk n * rr n) * (Real.sqrt Sc * Real.sqrt Sc) := by
          rw [hvol]; simp only [C2, sh]; field_simp
      _ = C2 * (Kk n * rr n) * Sc := by rw [Real.mul_self_sqrt hS0]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmn hS0
  linarith

end MLEJets.DensityR56f
