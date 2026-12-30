import GaussianLean.Lattice.Folding
import GaussianLean.Elementary.MaternKernel

/-!
# Upper bounds for `∫ (1+‖ω‖_∞)^{-γ}` over a cube

* `one_add_norm_rpow_neg_le_prod`: `(1+‖x‖_∞)^{-γ} ≤ ∏ᵢ (1+|xᵢ|)^{-γ/d}`.
* `integral_Icc_one_add_abs_rpow_neg`: `∫_{-R}^{R} (1+|x|)^{-a} = 2((1+R)^{1-a}-1)/(1-a)` for `0 ≤ a < 1`.
* `integral_cube_one_add_norm_rpow_neg_le`: `∫_{[-R,R]^d} (1+‖x‖_∞)^{-γ} ≤ (2(1+R)^{1-γ/d}/(1-γ/d))^d` for
  `0 ≤ γ < d`.
* `abs_le_abs_add_alias`, `sq_le_sq_alias`: on the cell `|ω|_∞ ≤ π/h`, no alias is shorter in the Euclidean norm.
-/

open Real Set MeasureTheory

namespace GaussianLean.CubeEnv

/-- `(1+‖x‖_∞)^{-γ} ≤ ∏ᵢ (1+|xᵢ|)^{-γ/d}` (`d ≥ 1`, `γ ≥ 0`). -/
lemma one_add_norm_rpow_neg_le_prod {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (x : Fin d → ℝ) :
    (1 + ‖x‖) ^ (-γ) ≤ ∏ i, (1 + |x i|) ^ (-γ / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx : 0 < 1 + ‖x‖ := by positivity
  calc (1 + ‖x‖) ^ (-γ) = ∏ _i : Fin d, (1 + ‖x‖) ^ (-γ / d) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← rpow_natCast, ← rpow_mul hx.le]
        congr 1; field_simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => (rpow_pos_of_pos hx _).le) fun i _ =>
        rpow_le_rpow_of_nonpos (by positivity)
          (by have := norm_le_pi_norm x i; rw [Real.norm_eq_abs] at this; linarith)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hd'.le)

lemma continuous_one_add_abs_rpow (a : ℝ) : Continuous fun x : ℝ => (1 + |x|) ^ (-a) :=
  (continuous_const.add continuous_abs).rpow_const fun x => Or.inl (by positivity : (0:ℝ) < 1 + |x|).ne'

/-- `∫_0^R (1+x)^{-a} = ((1+R)^{1-a}-1)/(1-a)` for `a < 1`, `R ≥ 0`. -/
lemma intervalIntegral_one_add_rpow_neg {a R : ℝ} (ha : a < 1) (hR : 0 ≤ R) :
    ∫ x in (0 : ℝ)..R, (1 + |x|) ^ (-a) = ((1 + R) ^ (1 - a) - 1) / (1 - a) := by
  have e : ∫ x in (0 : ℝ)..R, (1 + |x|) ^ (-a) = ∫ x in (0 : ℝ)..R, (1 + x) ^ (-a) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hR] at hx
    simp only [abs_of_nonneg hx.1]
  rw [e, intervalIntegral.integral_comp_add_left (fun x => x ^ (-a)) 1,
    integral_rpow (Or.inl (by linarith))]
  simp only [add_zero, one_rpow]
  rw [show -a + 1 = 1 - a by ring]

/-- `∫_{[-R,R]} (1+|x|)^{-a} = 2((1+R)^{1-a}-1)/(1-a)` for `a < 1`, `R ≥ 0`. -/
lemma integral_Icc_one_add_abs_rpow_neg {a R : ℝ} (ha : a < 1) (hR : 0 ≤ R) :
    ∫ x in Icc (-R) R, (1 + |x|) ^ (-a) = 2 * (((1 + R) ^ (1 - a) - 1) / (1 - a)) := by
  have hc := continuous_one_add_abs_rpow a
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hneg : ∫ x in (-R)..0, (1 + |x|) ^ (-a) = ∫ x in (0 : ℝ)..R, (1 + |x|) ^ (-a) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := R) (fun x : ℝ => (1 + |x|) ^ (-a))
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  rw [hneg, intervalIntegral_one_add_rpow_neg ha hR]; ring

/-- **`∫_{[-R,R]^d} (1+‖x‖_∞)^{-γ} ≤ (2(1+R)^{1-γ/d}/(1-γ/d))^d`** for `0 ≤ γ < d`, `R ≥ 0`. -/
theorem integral_cube_one_add_norm_rpow_neg_le {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : γ < d)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Icc (fun _ : Fin d => -R) (fun _ => R), (1 + ‖x‖) ^ (-γ) ≤
      (2 * (1 + R) ^ (1 - γ / d) / (1 - γ / d)) ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : γ / d < 1 := (div_lt_one hd').2 hγd
  have hga : 0 ≤ γ / d := div_nonneg hγ hd'.le
  have hK : IsCompact (Icc (fun _ : Fin d => -R) (fun _ => R)) := isCompact_Icc
  have hcont1 : Continuous fun x : Fin d → ℝ => (1 + ‖x‖) ^ (-γ) :=
    (continuous_const.add continuous_norm).rpow_const fun x => Or.inl (by positivity : (0:ℝ) < 1 + ‖x‖).ne'
  have hcont2 : Continuous fun x : Fin d → ℝ => ∏ i, (1 + |x i|) ^ (-γ / d) :=
    continuous_finsetProd _ fun i _ =>
      (continuous_one_add_abs_rpow (γ / d)).comp (continuous_apply i) |>.congr fun x => by
        simp [neg_div]
  have h1 := setIntegral_mono_on (hcont1.continuousOn.integrableOn_compact (μ := volume) hK) (hcont2.continuousOn.integrableOn_compact (μ := volume) hK)
    measurableSet_Icc fun x _ => one_add_norm_rpow_neg_le_prod hd hγ x
  have e : ∫ x in Icc (fun _ : Fin d => -R) (fun _ => R), ∏ i, (1 + |x i|) ^ (-γ / d) =
      (∫ x in Icc (-R) R, (1 + |x|) ^ (-(γ / d))) ^ d := by
    rw [← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
    have := integral_fintype_prod_eq_pow (ι := Fin d)
      (μ := (volume : Measure ℝ).restrict (Icc (-R) R)) (fun x : ℝ => (1 + |x|) ^ (-(γ / d)))
    rw [Fintype.card_fin] at this
    simp only [neg_div] at this ⊢; exact this
  rw [e] at h1
  refine h1.trans ?_
  · rw [integral_Icc_one_add_abs_rpow_neg ha hR]
    have h0 : 0 ≤ 2 * (((1 + R) ^ (1 - γ / d) - 1) / (1 - γ / d)) := by
      have : 1 ≤ (1 + R) ^ (1 - γ / d) := one_le_rpow (by linarith) (by linarith)
      have : 0 < 1 - γ / d := by linarith
      positivity
    refine pow_le_pow_left₀ h0 ?_ d
    rw [mul_div_assoc]
    gcongr
    · linarith

/-- `|a| ≤ |a + (2π/h)k|` for `|a| ≤ π/h`, `k ∈ ℤ`. -/
lemma abs_le_abs_add_alias {h : ℝ} (hh : 0 < h) {a : ℝ} (ha : |a| ≤ π / h) (k : ℤ) :
    |a| ≤ |a + 2 * π / h * k| := by
  rcases eq_or_ne k 0 with h0 | h0
  · simp [h0]
  · have hp : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    have h2 : 2 * π / h ≤ |2 * π / h * (k : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / h)]
      nlinarith [show (0 : ℝ) < 2 * π / h by positivity]
    have := abs_sub_abs_le_abs_sub (2 * π / h * (k : ℝ)) (-a)
    rw [abs_neg, sub_neg_eq_add, add_comm] at this
    have e : 2 * π / h = 2 * (π / h) := by ring
    linarith

/-- On the cell, `|ω|₂² ≤ |ω + 2πq/h|₂²` (the Euclidean Voronoi cell of `(2π/h)ℤ^d` is the cube). -/
lemma sq_le_sq_alias {d : ℕ} {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h) (q : Fin d → ℤ) :
    MaternKernel.sq ω ≤ MaternKernel.sq (ω + (2 * π / h) • intVec q) := by
  unfold MaternKernel.sq
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : |ω i| ≤ π / h := by have := norm_le_pi_norm ω i; rw [Real.norm_eq_abs] at this; linarith
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intVec]
  rw [← sq_abs, ← sq_abs (ω i + _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_abs_add_alias hh hi (q i)) 2

end GaussianLean.CubeEnv
