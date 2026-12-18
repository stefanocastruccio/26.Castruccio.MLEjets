import Mathlib

/-!
# `κ_χ = ∑_{m ∈ Λ} |ρ_χ(m)|²` in dimension one (paper: definition of `κ_χ` before Theorem `thm:clt`)

The paper defines `ρ_χ(m) = ∫χ²(t) e^{-imt} dt / ∫χ²` for `m ∈ Λ = (2π/L)ℤᵈ` and states
`κ_χ = ∑_{m∈Λ} |ρ_χ(m)|² = L^d ∫χ⁴ / (∫χ²)²`. We check the identity for `d = 1` by Parseval's identity on
`[a, a+L]` (Mathlib's `hasSum_sq_fourierCoeffOn`), for a continuous real taper vanishing outside `[a, a+L]`.
-/

open MeasureTheory Real Complex
open scoped FourierTransform

namespace GaussianLean

/-- `ρ_χ(2πn/L) = ∫ χ²(t) e^{-i (2πn/L) t} dt / ∫ χ²`. -/
noncomputable def rhoChi (L : ℝ) (χ : ℝ → ℝ) (n : ℤ) : ℂ :=
  (∫ t, ((χ t ^ 2 : ℝ) : ℂ) * Complex.exp (-(2 * π * n / L * t) * Complex.I)) / ((∫ t, χ t ^ 2 : ℝ) : ℂ)

/-- **`∑_{m∈Λ} |ρ_χ(m)|² = L ∫χ⁴ / (∫χ²)²`** for `d = 1`. -/
theorem hasSum_rhoChi_sq (a L : ℝ) (hL : 0 < L) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hsupp : ∀ t, t ∉ Set.Icc a (a + L) → χ t = 0) :
    HasSum (fun n : ℤ => ‖rhoChi L χ n‖ ^ 2) (L * (∫ t, χ t ^ 4) / (∫ t, χ t ^ 2) ^ 2) := by
  have hab : a < a + L := by linarith
  set f : ℝ → ℂ := fun t => ((χ t ^ 2 : ℝ) : ℂ) with hf
  have hfc : Continuous f := by fun_prop
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := a + L)) fun t ht => ?_
    simp [f, hsupp t ht]
  have hL2 : MemLp f 2 (volume.restrict (Set.Ioc a (a + L))) :=
    (hfc.memLp_of_hasCompactSupport hcs).restrict _
  have hP := AddCircle.hasSum_sq_fourierCoeffOn hab hL2
  -- integrals over `ℝ` equal integrals over `[a, a+L]`
  have hint : ∀ g : ℝ → ℂ, (∀ t, χ t = 0 → g t = 0) → ∫ t, g t = ∫ t in a..(a + L), g t := by
    intro g hg
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht; exact hg t (hsupp t ht)
  have hintR : ∀ g : ℝ → ℝ, (∀ t, χ t = 0 → g t = 0) → ∫ t, g t = ∫ t in a..(a + L), g t := by
    intro g hg
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht; exact hg t (hsupp t ht)
  set I2 := ∫ t, χ t ^ 2
  -- `ρ(n) = (L / I2) • c_n`
  have hrho : ∀ n : ℤ, rhoChi L χ n = ((L / I2 : ℝ) : ℂ) * AddCircle.fourierCoeffOn hab f n := by
    intro n
    rw [AddCircle.fourierCoeffOn_eq_integral, rhoChi, hint _ (fun t ht => by simp [ht])]
    have hcongr : ∫ x in a..(a + L), AddCircle.fourier (-n) (x : AddCircle (a + L - a)) • f x =
        ∫ x in a..(a + L), ((χ x ^ 2 : ℝ) : ℂ) * Complex.exp (-(2 * π * n / L * x) * Complex.I) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [smul_eq_mul, AddCircle.fourier_coe_apply, f, add_sub_cancel_left]
      rw [mul_comm]; congr 2; push_cast; ring
    rw [hcongr, add_sub_cancel_left, Complex.real_smul]
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
    set J := ∫ x in a..(a + L), ((χ x ^ 2 : ℝ) : ℂ) * Complex.exp (-(2 * π * n / L * x) * Complex.I)
    field_simp
    rfl
  have hnorm : ∀ n : ℤ, ‖rhoChi L χ n‖ ^ 2 = (L / I2) ^ 2 * ‖AddCircle.fourierCoeffOn hab f n‖ ^ 2 := by
    intro n; rw [hrho, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  convert hP.mul_left ((L / I2) ^ 2) using 1
  -- the value
  have h4 : ∫ t in a..(a + L), ‖f t‖ ^ 2 = ∫ t, χ t ^ 4 := by
    rw [hintR (fun t => χ t ^ 4) (fun t ht => by simp [ht])]
    congr 1; funext t
    simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  rw [h4, add_sub_cancel_left, smul_eq_mul]
  by_cases hI : I2 = 0
  · simp [hI]
  · field_simp

end GaussianLean
