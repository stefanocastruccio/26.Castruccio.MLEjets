import Mathlib

/-!
# Power integrals over annuli and the rates of `gd-cor:rates`

For an additive Haar measure `μ` on a finite-dimensional space `E` of dimension `d` (Lebesgue measure on `ℝ^d`), with
`|S^{d-1}| = d |B₁|`:
* `integral_annulus_rpow`: `∫_{ρ ≤ |ω| < R} |ω|^{-2γ} dω = d|B₁| (R^{d-2γ} - ρ^{d-2γ})/(d - 2γ)` for `2γ ≠ d`;
* `integral_annulus_inv_dim`: `∫_{ρ ≤ |ω| < R} |ω|^{-d} dω = d|B₁| log(R/ρ)`;
* `setLIntegral_le_of_threshold` and `setLIntegral_radial_le_annulus`: the annulus rearrangement of the proof;
* the limits that give the constants of (b) and (c).
-/

set_option linter.unusedSectionVars false

namespace GaussianLean

open MeasureTheory Metric Set Real Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The annulus `{ρ ≤ |ω| < R}`. -/
def annulus (ρ R : ℝ) : Set E := (fun x : E => ‖x‖) ⁻¹' Ico ρ R

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
lemma measurableSet_annulus (ρ R : ℝ) : MeasurableSet (annulus ρ R : Set E) :=
  measurable_norm measurableSet_Ico

/-- Integral of a radial function over an annulus, in polar coordinates. -/
theorem integral_annulus_radial (g : ℝ → ℝ) {ρ R : ℝ} (hρ : 0 < ρ) :
    ∫ x in annulus ρ R, g ‖x‖ ∂μ =
      Module.finrank ℝ E * μ.real (ball (0 : E) 1) * ∫ y in Ico ρ R, y ^ (Module.finrank ℝ E - 1) * g y := by
  rw [← integral_indicator (measurableSet_annulus ρ R)]
  have h1 : (annulus ρ R : Set E).indicator (fun x => g ‖x‖) = fun x => (Ico ρ R).indicator g ‖x‖ := by
    funext x; exact (indicator_comp_right (fun x : E => ‖x‖) (g := g) (s := Ico ρ R)).symm ▸ rfl
  rw [h1, integral_fun_norm_addHaar μ]
  have h2 : (fun y : ℝ => y ^ (Module.finrank ℝ E - 1) • (Ico ρ R).indicator g y) =
      (Ico ρ R).indicator fun y => y ^ (Module.finrank ℝ E - 1) * g y := by
    funext y; by_cases hy : y ∈ Ico ρ R <;> simp [hy]
  have h3 : Ioi (0 : ℝ) ∩ Ico ρ R = Ico ρ R := inter_eq_right.2 fun y hy => lt_of_lt_of_le hρ hy.1
  rw [h2, setIntegral_indicator measurableSet_Ico, h3, nsmul_eq_mul, smul_eq_mul, mul_assoc]

/-- **Power integral over an annulus** (`gd-cor:rates`(b)):
`∫_{ρ ≤ |ω| < R} |ω|^{-2γ} = d|B₁|(R^{d-2γ} - ρ^{d-2γ})/(d-2γ)` for `0 < ρ ≤ R`, `2γ ≠ d`. -/
theorem integral_annulus_rpow {γ ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hγ : 2 * γ ≠ Module.finrank ℝ E) :
    ∫ x in annulus ρ R, ‖x‖ ^ (-2 * γ) ∂μ =
      Module.finrank ℝ E * μ.real (ball (0 : E) 1) *
        ((R ^ ((Module.finrank ℝ E : ℝ) - 2 * γ) - ρ ^ ((Module.finrank ℝ E : ℝ) - 2 * γ)) /
          ((Module.finrank ℝ E : ℝ) - 2 * γ)) := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  rw [integral_annulus_radial μ (fun r => r ^ (-2 * γ)) hρ]
  congr 1
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρR]
  have hcongr : ∫ y in ρ..R, y ^ (d - 1) * y ^ (-2 * γ) = ∫ y in ρ..R, y ^ ((d : ℝ) - 1 - 2 * γ) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 : 0 < y := by
      rw [uIcc_of_le hρR] at hy; exact lt_of_lt_of_le hρ hy.1
    rw [← rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← rpow_add hy0]; ring_nf
  rw [hcongr, integral_rpow, show (d : ℝ) - 1 - 2 * γ + 1 = d - 2 * γ by ring]
  · right
    refine ⟨fun h => hγ (by linarith), fun h => ?_⟩
    rw [uIcc_of_le hρR] at h; linarith [h.1]

/-- **Critical case** (`gd-cor:rates`(c)): `∫_{ρ ≤ |ω| < R} |ω|^{-d} = d|B₁| log(R/ρ)`. -/
theorem integral_annulus_inv_dim {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) :
    ∫ x in annulus ρ R, ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) ∂μ =
      Module.finrank ℝ E * μ.real (ball (0 : E) 1) * log (R / ρ) := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  rw [integral_annulus_radial μ (fun r => r ^ (-(d : ℝ))) hρ]
  congr 1
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρR]
  have hcongr : ∫ y in ρ..R, y ^ (d - 1) * y ^ (-(d : ℝ)) = ∫ y in ρ..R, y⁻¹ := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 : 0 < y := by
      rw [uIcc_of_le hρR] at hy; exact lt_of_lt_of_le hρ hy.1
    rw [← rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← rpow_add hy0, ← rpow_neg_one]; ring_nf
  rw [hcongr, integral_inv_of_pos hρ (lt_of_lt_of_le hρ hρR)]

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
/-- **Threshold rearrangement**: if `μ E' ≤ μ A < ∞`, `a ≤ c` on `E' \ A` and `a ≥ c` on `A \ E'`, then
`∫_{E'} a ≤ ∫_A a`. -/
theorem setLIntegral_le_of_threshold {A E' : Set E} (hA : MeasurableSet A) (hE' : MeasurableSet E')
    (hAfin : μ A ≠ ∞) (h : μ E' ≤ μ A) {a : E → ℝ≥0∞} (ha : Measurable a) (c : ℝ≥0∞)
    (h1 : ∀ x ∈ E' \ A, a x ≤ c) (h2 : ∀ x ∈ A \ E', c ≤ a x) :
    ∫⁻ x in E', a x ∂μ ≤ ∫⁻ x in A, a x ∂μ := by
  have hmeas : μ (E' \ A) ≤ μ (A \ E') := by
    have e1 := measure_inter_add_sdiff (μ := μ) E' hA
    have e2 := measure_inter_add_sdiff (μ := μ) A hE'
    have hfin : μ (E' ∩ A) ≠ ∞ := ne_top_of_le_ne_top hAfin (measure_mono inter_subset_right)
    refine (ENNReal.add_le_add_iff_left hfin).1 ?_
    rw [e1, inter_comm, e2]; exact h
  calc ∫⁻ x in E', a x ∂μ = ∫⁻ x in E' ∩ A, a x ∂μ + ∫⁻ x in E' \ A, a x ∂μ :=
        (lintegral_inter_add_sdiff _ E' hA).symm
    _ ≤ ∫⁻ x in E' ∩ A, a x ∂μ + ∫⁻ _ in E' \ A, c ∂μ :=
        add_le_add le_rfl (setLIntegral_mono measurable_const h1)
    _ = ∫⁻ x in E' ∩ A, a x ∂μ + c * μ (E' \ A) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in E' ∩ A, a x ∂μ + c * μ (A \ E') := by gcongr
    _ = ∫⁻ x in E' ∩ A, a x ∂μ + ∫⁻ _ in A \ E', c ∂μ := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in A ∩ E', a x ∂μ + ∫⁻ x in A \ E', a x ∂μ := by
        rw [inter_comm]; exact add_le_add le_rfl (setLIntegral_mono ha h2)
    _ = ∫⁻ x in A, a x ∂μ := lintegral_inter_add_sdiff _ A hE'

/-- **Annulus rearrangement** (proof of `gd-cor:rates`): for `a = φ(|·|)`, `φ` nonincreasing, and `E' ⊆ {|ω| ≥ ρ}` with
`|E'| ≤ |{ρ ≤ |ω| < R'}|`, `∫_{E'} a ≤ ∫_{ρ ≤ |ω| < R'} a`. -/
theorem setLIntegral_radial_le_annulus {φ : ℝ → ℝ≥0∞} (hφ : Antitone φ) {E' : Set E} (hE' : MeasurableSet E')
    {ρ R : ℝ} (hEρ : E' ⊆ {x | ρ ≤ ‖x‖}) (h : μ E' ≤ μ (annulus ρ R)) :
    ∫⁻ x in E', φ ‖x‖ ∂μ ≤ ∫⁻ x in annulus ρ R, φ ‖x‖ ∂μ := by
  have hfin : μ (annulus ρ R : Set E) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (show (annulus ρ R : Set E) ⊆ ball 0 R from
      fun x hx => by simpa [annulus, mem_ball, dist_zero_right] using hx.2))
  refine setLIntegral_le_of_threshold μ (measurableSet_annulus ρ R) hE' hfin h
    (hφ.measurable.comp measurable_norm) (φ R) (fun x hx => hφ ?_) (fun x hx => hφ ?_)
  · have h1 : ρ ≤ ‖x‖ := hEρ hx.1
    have h2 : ¬ (ρ ≤ ‖x‖ ∧ ‖x‖ < R) := hx.2
    push Not at h2; exact h2 h1
  · exact hx.1.2.le

/-- **Constant of `gd-cor:rates`(b)**: `(c n + b)^p / n^p → c^p` (`R'^{d-2γ} = (V_n/|B₁| + ρ^d)^{1-2γ/d}`,
`V_n = (2π)^d n/|D|`, so `c = (2π)^d/(|D||B₁|)`, `b = ρ^d`, `p = 1 - 2γ/d`). -/
theorem tendsto_rpow_affine_div {c b p : ℝ} (hc : 0 < c) (hb : 0 ≤ b) :
    Tendsto (fun n : ℝ => (c * n + b) ^ p / n ^ p) atTop (nhds (c ^ p)) := by
  have h1 : Tendsto (fun n : ℝ => c + b * n⁻¹) atTop (nhds (c + b * 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul b)
  rw [mul_zero, add_zero] at h1
  have h2 := h1.rpow_const (p := p) (Or.inl hc.ne')
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← div_rpow (by positivity) hn.le]
  congr 1; field_simp

/-- **Constant of `gd-cor:rates`(c)**: `log((c n + b)^{1/d}) / log n → 1/d`. -/
theorem tendsto_log_root_div_log {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℝ => log ((c * n + b) ^ (1 / d)) / log n) atTop (nhds (1 / d)) := by
  have hlog : Tendsto (fun n : ℝ => log (c + b * n⁻¹)) atTop (nhds (log c)) := by
    have h1 : Tendsto (fun n : ℝ => c + b * n⁻¹) atTop (nhds (c + b * 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul b)
    rw [mul_zero, add_zero] at h1
    exact h1.log hc.ne'
  have hinv : Tendsto (fun n : ℝ => (log n)⁻¹) atTop (nhds 0) := tendsto_log_atTop.inv_tendsto_atTop
  have h3 : Tendsto (fun n : ℝ => 1 / d * (1 + log (c + b * n⁻¹) * (log n)⁻¹)) atTop
      (nhds (1 / d * (1 + log c * 0))) :=
    (tendsto_const_nhds.add (hlog.mul hinv)).const_mul _
  rw [mul_zero, add_zero, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn0 : 0 < n := by linarith
  have hlogn : 0 < log n := log_pos hn
  have hcb : 0 < c + b * n⁻¹ := by positivity
  rw [log_rpow (by positivity), show c * n + b = (c + b * n⁻¹) * n by field_simp, log_mul hcb.ne' hn0.ne']
  field_simp
  ring

/-- **The constants of `gd-cor:rates`** with `|S^{d-1}| = d|B₁|`: (b)
`½ (|D|/(2π)^d) A (d|B₁|)/(d-2γ) c^{1-2γ/d}` is the paper's `|D| A |S^{d-1}|/{2(2π)^d(d-2γ)} c^{1-2γ/d}`, and (c)
`½ (|D|/(2π)^d) A (d|B₁|) (1/d)` is `|D| A |S^{d-1}|/{2d(2π)^d}`. -/
theorem rates_constants (D A B₁ d γ c P : ℝ) (hd : d ≠ 0) (hP : P ≠ 0) :
    1 / 2 * (D / P) * A * (d * B₁) / (d - 2 * γ) * c = D * A * (d * B₁) / (2 * P * (d - 2 * γ)) * c ∧
    1 / 2 * (D / P) * A * (d * B₁) * (1 / d) = D * A * (d * B₁) / (2 * d * P) := by
  constructor
  · rcases eq_or_ne (d - 2 * γ) 0 with h | h
    · simp [h]
    · field_simp
  · field_simp

end GaussianLean
