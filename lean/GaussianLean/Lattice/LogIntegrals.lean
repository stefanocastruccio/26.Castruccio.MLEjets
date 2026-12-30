import Mathlib

/-!
# Logarithmic power integrals on `[0,1]`

For every exponent `a > 0`, as interval integrals of the actual functions (Mathlib's `Real.log` and `rpow`):

* `integral_rpow_mul_log`: `∫₀¹ ρ^(a-1) log ρ dρ = -1/a²`;
* `integral_rpow_mul_log_sq`: `∫₀¹ ρ^(a-1) log² ρ dρ = 2/a³`;
* helpers: `tendsto_rpow_mul_log`, `tendsto_rpow_mul_log_sq` (`ρ^a log^k ρ → 0` as `ρ → 0⁺`), `continuousOn_Icc01_of`.

(Promoted from the microergodic paper, `Microergodic.RatesLogIntegrals`, where they give the entries of the matrix `G_e`.)
-/

open Real Filter Topology Set intervalIntegral MeasureTheory

namespace GaussianLean

/-- Continuity on `[0,1]` from continuity on `(0,1]` and right-continuity at `0`. -/
theorem continuousOn_Icc01_of {f : ℝ → ℝ} (hc : ∀ x ∈ Ioc (0:ℝ) 1, ContinuousAt f x)
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) : ContinuousOn f (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · subst h
    exact (continuousWithinAt_Ioi_iff_Ici.1 h0).mono Icc_subset_Ici_self
  · exact (hc x ⟨h, hx.2⟩).continuousWithinAt

/-- `ρ^a log ρ → 0` as `ρ → 0⁺`, `a > 0`. -/
theorem tendsto_rpow_mul_log {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x ^ a * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have := tendsto_log_mul_rpow_nhdsGT_zero ha
  simpa [mul_comm] using this

/-- `ρ^a log² ρ → 0` as `ρ → 0⁺`, `a > 0`. -/
theorem tendsto_rpow_mul_log_sq {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x ^ a * Real.log x ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_log (half_pos ha)).pow 2
  rw [zero_pow two_ne_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [mul_pow, ← rpow_natCast (x ^ (a / 2)), ← rpow_mul hx'.le]; norm_num

theorem rpow_zero_of_pos {a : ℝ} (ha : 0 < a) : (0:ℝ) ^ a = 0 := zero_rpow ha.ne'

/-- `∫₀¹ ρ^(a-1) log ρ dρ = -1/a²` for `a > 0`. -/
theorem integral_rpow_mul_log {a : ℝ} (ha : 0 < a) :
    ∫ x in (0:ℝ)..1, x ^ (a - 1) * Real.log x = -1 / a ^ 2 := by
  set F : ℝ → ℝ := fun x => x ^ a * Real.log x / a - x ^ a / a ^ 2 with hF
  have hderiv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (x ^ (a - 1) * Real.log x) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1 : HasDerivAt (fun x : ℝ => x ^ a) (a * x ^ (a - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have h2 := Real.hasDerivAt_log hx0.ne'
    have h := ((h1.mul h2).div_const a).sub (h1.div_const (a ^ 2))
    convert h using 1
    rw [rpow_sub_one hx0.ne']
    field_simp; ring
  have hcont : ContinuousOn F (Icc 0 1) := by
    apply continuousOn_Icc01_of
    · intro x hx
      have hx0 : 0 < x := hx.1
      have h1 : ContinuousAt (fun x : ℝ => x ^ a) x := Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')
      exact ((h1.mul (Real.continuousAt_log hx0.ne')).div_const a).sub (h1.div_const _)
    · have h1 : Tendsto (fun x : ℝ => x ^ a) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [rpow_zero_of_pos ha] using this
      have := ((tendsto_rpow_mul_log ha).div_const a).sub (h1.div_const (a ^ 2))
      simpa [hF, rpow_zero_of_pos ha] using this
  have hint : IntervalIntegrable (fun x => x ^ (a - 1) * Real.log x) volume 0 1 := by
    have hneg : IntegrableOn (fun x => -(x ^ (a - 1) * Real.log x)) (Ioc 0 1) := by
      apply integrableOn_deriv_of_nonneg hcont.neg
      · intro x hx; exact (hderiv x hx).neg
      · intro x hx
        have : Real.log x < 0 := Real.log_neg hx.1 hx.2
        have : 0 < x ^ (a - 1) := rpow_pos_of_pos hx.1 _
        nlinarith
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simpa using hneg.neg
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp [hF, rpow_zero_of_pos ha]
  ring

/-- `∫₀¹ ρ^(a-1) log² ρ dρ = 2/a³` for `a > 0`. -/
theorem integral_rpow_mul_log_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in (0:ℝ)..1, x ^ (a - 1) * Real.log x ^ 2 = 2 / a ^ 3 := by
  set F : ℝ → ℝ := fun x => x ^ a * Real.log x ^ 2 / a - 2 * (x ^ a * Real.log x) / a ^ 2
    + 2 * x ^ a / a ^ 3 with hF
  have hderiv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (x ^ (a - 1) * Real.log x ^ 2) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1 : HasDerivAt (fun x : ℝ => x ^ a) (a * x ^ (a - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have h2 := Real.hasDerivAt_log hx0.ne'
    have h := (((h1.mul (h2.pow 2)).div_const a).sub (((h1.mul h2).const_mul 2).div_const (a ^ 2))).add
      ((h1.const_mul 2).div_const (a ^ 3))
    convert h using 1
    simp only [Pi.pow_apply]
    rw [rpow_sub_one hx0.ne']
    field_simp; ring
  have hcont : ContinuousOn F (Icc 0 1) := by
    apply continuousOn_Icc01_of
    · intro x hx
      have hx0 : 0 < x := hx.1
      have h1 : ContinuousAt (fun x : ℝ => x ^ a) x := Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')
      have hl := Real.continuousAt_log hx0.ne'
      exact (((h1.mul (hl.pow 2)).div_const a).sub (((h1.mul hl).const_mul 2).div_const _)).add
        ((h1.const_mul 2).div_const _)
    · have h1 : Tendsto (fun x : ℝ => x ^ a) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [rpow_zero_of_pos ha] using this
      have := (((tendsto_rpow_mul_log_sq ha).div_const a).sub
        (((tendsto_rpow_mul_log ha).const_mul 2).div_const (a ^ 2))).add ((h1.const_mul 2).div_const (a ^ 3))
      simpa [hF, rpow_zero_of_pos ha] using this
  have hint : IntervalIntegrable (fun x => x ^ (a - 1) * Real.log x ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    apply integrableOn_deriv_of_nonneg hcont hderiv
    intro x hx
    exact mul_nonneg (rpow_nonneg hx.1.le _) (sq_nonneg _)
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp [hF, rpow_zero_of_pos ha]

end GaussianLean
