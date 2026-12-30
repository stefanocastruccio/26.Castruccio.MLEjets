import Mathlib
import MLEJets.Bridge.StratSpace_53i
import GaussianLean.Quadrature.QuadratureError

/-!
# `lem:quadleak` (II), lower bound: the averages over one cube

* `norm_integral_ew_cube_le_57d`: for `T` uniform in `Q_j`, `|E e^{-iξ·T}|² ≤ 1 - c_d min(1, h²|ξ|²)` (the sinc
  inequality, `|E e^{-iξ·T}|² = ∏ sinc²(hξ_i/2)`);
* `var_taper_lower_57d`: if `χ` has one sign and `|χ| ≥ s` on the support of the law `U`, then
  `E|χ(T)e_ξ(T)|² - |E χ(T)e_ξ(T)|² ≥ s²(1 - |E e_ξ(T)|²)` (`½E|g(T) - g(T')|²`, `χ(x)χ(y) ≥ s²`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Set
open scoped Topology ComplexConjugate InnerProductSpace ENNReal

namespace MLEJets.QuadleakR57d

open GaussianLean MLEJets.StratInfoR53i AsymptoticStats.RandomDesign

variable {d : ℕ}

/-- One-dimensional factor: `|∫_{[a, a+h)} e^{-iξy}dy| ≤ h`. -/
lemma norm_factor_le_57d {h : ℝ} (hh : 0 < h) (a ξ : ℝ) :
    ‖∫ y in Ico a (a + h), Complex.exp (-((ξ * y : ℝ) : ℂ) * Complex.I)‖ ≤ h := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ico a (a + h)) (C := 1)
    (f := fun y : ℝ => Complex.exp (-((ξ * y : ℝ) : ℂ) * Complex.I)) (by simp)
    (fun y _ => by
      rw [show (-((ξ * y : ℝ) : ℂ) * Complex.I) = ((-(ξ * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  simpa [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal hh.le] using this

/-- One-dimensional factor: `|∫_{[a, a+h)} e^{-iξy}dy|² ≤ h²(1 - c₁ min(1, (hξ/2)²))`. -/
lemma norm_factor_sq_le_57d {h : ℝ} (hh : 0 < h) (a ξ : ℝ) :
    ‖∫ y in Ico a (a + h), Complex.exp (-((ξ * y : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      h ^ 2 * (1 - 47 / 1200 * min 1 ((h * ξ / 2) ^ 2)) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have := norm_factor_le_57d hh a 0
    simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_le_one, inf_of_le_right, sub_zero, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hc : (-(ξ : ℂ) * Complex.I) ≠ 0 := by simp [hξ]
  have e1 : ∫ y in Ico a (a + h), Complex.exp (-((ξ * y : ℝ) : ℂ) * Complex.I) =
      (Complex.exp (-(ξ : ℂ) * Complex.I * ((a + h : ℝ) : ℂ)) - Complex.exp (-(ξ : ℂ) * Complex.I * (a : ℂ))) /
        (-(ξ : ℂ) * Complex.I) := by
    rw [← integral_exp_mul_complex hc, intervalIntegral.integral_of_le (by linarith), integral_Ico_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only; congr 1; push_cast; ring
  have e2 : Complex.exp (-(ξ : ℂ) * Complex.I * ((a + h : ℝ) : ℂ)) - Complex.exp (-(ξ : ℂ) * Complex.I * (a : ℂ)) =
      Complex.exp (((-(ξ * a) : ℝ) : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((-(h * ξ) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2 <;> push_cast <;> ring
  have e3 : ‖∫ y in Ico a (a + h), Complex.exp (-((ξ * y : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      h ^ 2 * (Real.sin (h * ξ / 2) / (h * ξ / 2)) ^ 2 := by
    rw [e1, e2, norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
      norm_mul, norm_mul (-(ξ : ℂ)), norm_neg, Complex.norm_real, Complex.norm_I, mul_one, div_pow, mul_pow]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [show -(h * ξ) / 2 = -(h * ξ / 2) by ring, Real.sin_neg]
    field_simp
  rw [e3]
  exact mul_le_mul_of_nonneg_left (sinc_sq_le _) (sq_nonneg _)

/-- `∫_{Q_j} e^{-iξ·x}dx` is a product of one-dimensional integrals. -/
lemma integral_ew_cube_57d (h : ℝ) (j : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∫ x in cube h j, ew ξ x = ∏ i, ∫ y in Ico (h * j i) (h * j i + h), Complex.exp (-((ξ i * y : ℝ) : ℂ) * Complex.I) := by
  have hvp := PiLp.volume_preserving_ofLp (Fin d)
  have e0 : ∀ x : EuclideanSpace ℝ (Fin d), ew ξ x = (fun y : Fin d → ℝ =>
      ∏ i, Complex.exp (-((ξ i * y i : ℝ) : ℂ) * Complex.I)) (WithLp.ofLp x) := fun x => by
    simp only [ew, ← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_mul, PiLp.inner_apply]
    congr 1
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  simp_rw [e0]
  have e1 := hvp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun y : Fin d → ℝ => ∏ i, Complex.exp (-((ξ i * y i : ℝ) : ℂ) * Complex.I))
    (Set.pi univ fun i => Ico (h * (j i : ℝ)) (h * ((j i : ℝ) + 1)))
  rw [cube_eq_preimage_53i]
  refine e1.trans ?_
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun i (y : ℝ) => Complex.exp (-((ξ i * y : ℝ) : ℂ) * Complex.I))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show h * ((j i : ℝ) + 1) = h * j i + h by ring]

/-- **`|E e^{-iξ·T}|² ≤ 1 - c_d min(1, h²|ξ|²)`** for `T` uniform in the cube `Q_j`, `c_d = 47/(4800 d)`. -/
theorem norm_integral_ew_cube_le_57d (hd : 0 < d) {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖∫ x, ew ξ x ∂(cubeU_53i h j)‖ ^ 2 ≤ 1 - 47 / 1200 / d / 4 * min 1 (h ^ 2 * ‖ξ‖ ^ 2) := by
  have hhd : 0 < h ^ d := pow_pos hh d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => ξ i ^ 2) Finset.univ_nonempty
  have hsum : ‖ξ‖ ^ 2 ≤ d * ξ m ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖ξ i‖ ^ 2 ≤ ∑ _i : Fin d, ξ m ^ 2 :=
          Finset.sum_le_sum fun i _ => by rw [Real.norm_eq_abs, sq_abs]; exact hm i (Finset.mem_univ i)
      _ = d * ξ m ^ 2 := by simp
  set I : Fin d → ℂ := fun i => ∫ y in Ico (h * j i) (h * j i + h), Complex.exp (-((ξ i * y : ℝ) : ℂ) * Complex.I) with hI
  have e1 : ‖∫ x, ew ξ x ∂(cubeU_53i h j)‖ ^ 2 = ((h ^ d)⁻¹) ^ 2 * ∏ i, ‖I i‖ ^ 2 := by
    rw [cubeU_eq_53i hh, cubeUnif_53i, integral_smul_measure, integral_ew_cube_57d, norm_smul, mul_pow, norm_prod,
      ← Finset.prod_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal hhd.le, Real.norm_of_nonneg (by positivity)]
  have hI1 : ∀ i, ‖I i‖ ^ 2 ≤ h ^ 2 := fun i => pow_le_pow_left₀ (norm_nonneg _) (norm_factor_le_57d hh _ _) 2
  have hprod : ∏ i, ‖I i‖ ^ 2 ≤ (h ^ d) ^ 2 * (1 - 47 / 1200 * min 1 ((h * ξ m / 2) ^ 2)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
    calc ‖I m‖ ^ 2 * ∏ i ∈ Finset.univ.erase m, ‖I i‖ ^ 2
        ≤ (h ^ 2 * (1 - 47 / 1200 * min 1 ((h * ξ m / 2) ^ 2))) * ∏ _i ∈ Finset.univ.erase m, h ^ 2 := by
          refine mul_le_mul (norm_factor_sq_le_57d hh _ _) (Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ => hI1 i)
            (Finset.prod_nonneg fun i _ => sq_nonneg _) ((sq_nonneg _).trans (norm_factor_sq_le_57d hh (h * j m) (ξ m)))
      _ = _ := by
          have : (h ^ d) ^ 2 = h ^ 2 * ∏ _i ∈ Finset.univ.erase m, h ^ 2 := by
            rw [Finset.mul_prod_erase Finset.univ (fun _ => h ^ 2) (Finset.mem_univ m)]
            simp [← pow_mul, mul_comm]
          rw [this]; ring
  have hmin : min 1 (h ^ 2 * ‖ξ‖ ^ 2) / d / 4 ≤ min 1 ((h * ξ m / 2) ^ 2) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_div, div_le_iff₀ (by positivity)]
    rcases le_total 1 ((h * ξ m / 2) ^ 2) with h1 | h1
    · rw [min_eq_left h1]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h1]
      refine (min_le_right _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg h)]
  rw [e1]
  calc ((h ^ d)⁻¹) ^ 2 * ∏ i, ‖I i‖ ^ 2
      ≤ ((h ^ d)⁻¹) ^ 2 * ((h ^ d) ^ 2 * (1 - 47 / 1200 * min 1 ((h * ξ m / 2) ^ 2))) :=
        mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
    _ = 1 - 47 / 1200 * min 1 ((h * ξ m / 2) ^ 2) := by field_simp
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hmin (show (0 : ℝ) ≤ 47 / 1200 by norm_num)
        have e : 47 / 1200 / (d : ℝ) / 4 * min 1 (h ^ 2 * ‖ξ‖ ^ 2) = 47 / 1200 * (min 1 (h ^ 2 * ‖ξ‖ ^ 2) / d / 4) := by ring
        rw [e]; linarith

section Var

variable {X : Type*} [MeasurableSpace X]

/-- `∫∫|G(x) - G(y)|² = 2(∫|G|² - |∫G|²)`. -/
lemma integral_integral_normSq_sub_57d (U : Measure X) [IsProbabilityMeasure U] {G : X → ℂ} (hG : MemLp G 2 U) :
    ∫ y, ∫ x, ‖G x - G y‖ ^ 2 ∂U ∂U = 2 * (∫ x, ‖G x‖ ^ 2 ∂U - ‖∫ x, G x ∂U‖ ^ 2) := by
  have hGi : Integrable G U := hG.integrable one_le_two
  have hG2 : Integrable (fun x => ‖G x‖ ^ 2) U := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  simp_rw [integral_normSq_sub_const U hG]
  set m := ∫ x, G x ∂U
  have hconj : Integrable (fun y => conj (G y)) U := (Complex.conjCLE.toContinuousLinearMap.integrable_comp hGi)
  have hre : Integrable (fun y => 2 * (m * conj (G y)).re) U := ((hconj.const_mul m).re).const_mul 2
  have hs1 : Integrable (fun y => (∫ x, ‖G x‖ ^ 2 ∂U) - 2 * (m * conj (G y)).re) U := (integrable_const _).sub hre
  rw [integral_add hs1 hG2, integral_sub (integrable_const _) hre, integral_const_mul]
  have e : ∫ y, (m * conj (G y)).re ∂U = ‖m‖ ^ 2 := by
    have h1 : ∫ y, (m * conj (G y)).re ∂U = (∫ y, m * conj (G y) ∂U).re := integral_re (hconj.const_mul m)
    rw [h1, integral_const_mul, integral_conj, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [e]; simp; ring

/-- **Variance of `χ·e` where `χ` has one sign and `|χ| ≥ s`**: `E|χe|² - |E χe|² ≥ s²(1 - |E e|²)`, `|e| = 1`. -/
theorem var_taper_lower_57d (U : Measure X) [IsProbabilityMeasure U] {χ : X → ℝ} {e : X → ℂ} (hχ : Measurable χ)
    (he : Measurable e) (he1 : ∀ x, ‖e x‖ = 1) {M s : ℝ} (hM : ∀ x, |χ x| ≤ M)
    (hs : ∀ᵐ y ∂U, ∀ᵐ x ∂U, s ^ 2 ≤ χ x * χ y) :
    s ^ 2 * (1 - ‖∫ x, e x ∂U‖ ^ 2) ≤ ∫ x, ‖(χ x : ℂ) * e x‖ ^ 2 ∂U - ‖∫ x, (χ x : ℂ) * e x ∂U‖ ^ 2 := by
  have hG : MemLp (fun x => (χ x : ℂ) * e x) 2 U := MemLp.of_bound
    ((Complex.measurable_ofReal.comp hχ).mul he).aestronglyMeasurable M (Eventually.of_forall fun x => by
      rw [norm_mul, he1, mul_one, Complex.norm_real]; exact hM x)
  have hE : MemLp e 2 U := MemLp.of_bound he.aestronglyMeasurable 1 (Eventually.of_forall fun x => (he1 x).le)
  have h1 := integral_integral_normSq_sub_57d U hG
  have h2 := integral_integral_normSq_sub_57d U hE
  have hE1 : ∫ x, ‖e x‖ ^ 2 ∂U = 1 := by simp [he1]
  rw [hE1] at h2
  have hin : ∀ {G : X → ℂ} (_ : MemLp G 2 U) (y : X), Integrable (fun x => ‖G x - G y‖ ^ 2) U := fun {G} hG y =>
    (memLp_two_iff_integrable_sq_norm (hG.sub (memLp_const (G y))).aestronglyMeasurable).1 (hG.sub (memLp_const _))
  have hout : ∀ {G : X → ℂ} (_ : MemLp G 2 U), Integrable (fun y => ∫ x, ‖G x - G y‖ ^ 2 ∂U) U := fun {G} hG => by
    simp_rw [integral_normSq_sub_const U hG]
    have hGi : Integrable G U := hG.integrable one_le_two
    have hconj : Integrable (fun y => conj (G y)) U := (Complex.conjCLE.toContinuousLinearMap.integrable_comp hGi)
    exact ((integrable_const _).sub (((hconj.const_mul _).re).const_mul 2)).add
      ((memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG)
  have h3 : ∫ y, s ^ 2 * ∫ x, ‖e x - e y‖ ^ 2 ∂U ∂U ≤ ∫ y, ∫ x, ‖(χ x : ℂ) * e x - (χ y : ℂ) * e y‖ ^ 2 ∂U ∂U := by
    refine integral_mono_ae ((hout hE).const_mul _) (hout hG) ?_
    filter_upwards [hs] with y hy
    rw [← integral_const_mul]
    refine integral_mono_ae ((hin hE y).const_mul _) (hin hG y) ?_
    filter_upwards [hy] with x hx
    have ex : ‖e x‖ ^ 2 = 1 := by rw [he1]; norm_num
    have ey : ‖e y‖ ^ 2 = 1 := by rw [he1]; norm_num
    have k1 : ‖e x - e y‖ ^ 2 = 2 - 2 * (e x * conj (e y)).re := by
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ex, ey]; ring
    have k2 : ‖(χ x : ℂ) * e x - (χ y : ℂ) * e y‖ ^ 2 =
        χ x ^ 2 + χ y ^ 2 - 2 * (χ x * χ y) * (e x * conj (e y)).re := by
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul,
        norm_mul, mul_pow, mul_pow, ex, ey, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      have : (χ x : ℂ) * e x * conj ((χ y : ℂ) * e y) = ((χ x * χ y : ℝ) : ℂ) * (e x * conj (e y)) := by
        rw [map_mul, Complex.conj_ofReal]; push_cast; ring
      rw [this, Complex.re_ofReal_mul]; ring
    rw [k2]
    have k3 : 0 ≤ ‖e x - e y‖ ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (χ x - χ y), mul_le_mul_of_nonneg_right hx k3]
  rw [integral_const_mul, h2, h1] at h3
  linarith

end Var

end MLEJets.QuadleakR57d
