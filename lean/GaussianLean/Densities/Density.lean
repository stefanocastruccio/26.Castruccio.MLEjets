import Mathlib

/-!
# The Lebesgue density of a multivariate Gaussian law

Mathlib defines `multivariateGaussian μ S` on `EuclideanSpace ℝ ι` as the image of the standard Gaussian law under
`x ↦ μ + S^{1/2} x`, but does not identify its density. This file proves, for a positive definite `S`,

  `multivariateGaussian 0 S = volume.withDensity (mvGaussianPDF S)`,
  `mvGaussianPDF S x = (2π)^{-n/2} (det S)^{-1/2} exp(-½ xᵀ S⁻¹ x)`.

Steps:
* `map_withDensity_linearEquiv`: the image of `μ.withDensity f` (`μ` an additive Haar measure) under a continuous linear
  equivalence `L` is `μ.withDensity (|det L|⁻¹ f ∘ L⁻¹)` (linear change of variables);
* `stdGaussian_eq_withDensity`: the standard Gaussian law has density `(2π)^{-n/2} exp(-‖x‖²/2)` (by characteristic
  functions and Mathlib's Gaussian Fourier integral);
* `multivariateGaussian_eq_withDensity`: the general case, with `L = S^{1/2}`.

Everything is in the namespace `GaussianLean.Density`; nothing is specific to the paper.
-/

namespace GaussianLean.Density

open MeasureTheory ProbabilityTheory Matrix Real WithLp
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Linear change of variables for densities.** If `L` is a continuous linear equivalence and `μ` an additive Haar
measure, `(μ.withDensity f).map L = μ.withDensity (fun y ↦ |det L|⁻¹ f (L⁻¹ y))`. -/
theorem map_withDensity_linearEquiv (L : E ≃L[ℝ] E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map L =
      μ.withDensity (fun y => ENNReal.ofReal |(LinearMap.det (L : E →ₗ[ℝ] E))⁻¹| * f (L.symm y)) := by
  have hdet : LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0 := by
    have := LinearEquiv.isUnit_det' L.toLinearEquiv
    exact this.ne_zero
  have hmap : μ.map (L : E →ₗ[ℝ] E) = ENNReal.ofReal |(LinearMap.det (L : E →ₗ[ℝ] E))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have hmap' : μ.map L = ENNReal.ofReal |(LinearMap.det (L : E →ₗ[ℝ] E))⁻¹| • μ := by
    rw [← hmap]; rfl
  have hfL : Measurable fun y => f (L.symm y) := hf.comp L.symm.continuous.measurable
  ext s hs
  rw [Measure.map_apply L.continuous.measurable hs, withDensity_apply _ (hs.preimage L.continuous.measurable),
    withDensity_apply _ hs, lintegral_const_mul _ hfL]
  have h1 : ∫⁻ y in s, f (L.symm y) ∂(μ.map L) = ∫⁻ x in L ⁻¹' s, f x ∂μ := by
    rw [setLIntegral_map hs hfL L.continuous.measurable]
    simp
  rw [← h1, hmap', Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

end ChangeOfVariables


section Standard

variable {ι : Type*} [Fintype ι]

/-- The standard Gaussian density on `EuclideanSpace ℝ ι`: `(2π)^{-n/2} exp(-‖x‖²/2)`. -/
noncomputable def stdGaussianPDFReal (x : EuclideanSpace ℝ ι) : ℝ :=
  (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖x‖ ^ 2 / 2)

lemma stdGaussianPDFReal_pos (x : EuclideanSpace ℝ ι) : 0 < stdGaussianPDFReal x := by
  unfold stdGaussianPDFReal; have := Real.pi_pos; positivity

lemma measurable_stdGaussianPDFReal : Measurable (stdGaussianPDFReal (ι := ι)) := by
  unfold stdGaussianPDFReal; fun_prop

lemma integrable_stdGaussianPDFReal : Integrable (stdGaussianPDFReal (ι := ι)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ ι) (b := (1 / 2 : ℂ))
    (by norm_num) 0 0).norm
  refine (h.const_mul ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2))).congr (ae_of_all _ fun x => ?_)
  simp only [stdGaussianPDFReal, Complex.norm_exp]
  congr 2
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, neg_mul]
  rw [Complex.neg_re, show ((1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2) = (((1 / 2) * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]
  ring

/-- **The standard Gaussian law has density `(2π)^{-n/2} exp(-‖x‖²/2)`.** -/
theorem stdGaussian_eq_withDensity :
    stdGaussian (EuclideanSpace ℝ ι) = volume.withDensity (fun x => ENNReal.ofReal (stdGaussianPDFReal x)) := by
  have : IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (stdGaussianPDFReal (ι := ι) x))) :=
    isFiniteMeasure_withDensity_ofReal integrable_stdGaussianPDFReal.2
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (measurable_stdGaussianPDFReal.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hfun : ∀ x : EuclideanSpace ℝ ι, (ENNReal.ofReal (stdGaussianPDFReal x)).toReal • Complex.exp (⟪x, t⟫ * Complex.I)
      = ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) : ℝ) *
        Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + Complex.I * ⟪t, x⟫) := by
    intro x
    rw [ENNReal.toReal_ofReal (stdGaussianPDFReal_pos x).le, Complex.real_smul, stdGaussianPDFReal,
      Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    rw [real_inner_comm]
    ring
  simp_rw [hfun]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num)]
  have h1 : ((π : ℂ) / (1 / 2)) ^ ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℂ) / 2) =
      (((2 * π) ^ ((Fintype.card ι : ℝ) / 2) : ℝ) : ℂ) := by
    rw [finrank_euclideanSpace, Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  have h2 : (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (2 * π) ^ ((Fintype.card ι : ℝ) / 2) = 1 := by
    rw [← rpow_add (by positivity), show -(Fintype.card ι : ℝ) / 2 + (Fintype.card ι : ℝ) / 2 = 0 by ring, rpow_zero]
  rw [h1, ← mul_assoc, ← Complex.ofReal_mul, h2, Complex.ofReal_one, one_mul, Complex.I_sq]
  congr 1
  ring

end Standard

section Multivariate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centred Gaussian density with covariance `S` on `EuclideanSpace ℝ ι`:
`(2π)^{-n/2} (det S)^{-1/2} exp(-½ xᵀ S⁻¹ x)`, `n = #ι`. -/
noncomputable def mvGaussianPDFReal (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) * exp (-(x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp) / 2)

/-- The centred Gaussian density as an `ℝ≥0∞`-valued function. -/
noncomputable def mvGaussianPDF (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (mvGaussianPDFReal S x)

lemma mvGaussianPDFReal_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    0 < mvGaussianPDFReal S x := by
  unfold mvGaussianPDFReal
  have := Real.pi_pos
  have := rpow_pos_of_pos hS.det_pos (-(1 : ℝ) / 2)
  positivity

lemma mvGaussianPDF_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) : 0 < mvGaussianPDF S x :=
  ENNReal.ofReal_pos.2 (mvGaussianPDFReal_pos hS x)

lemma mvGaussianPDF_ne_top (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : mvGaussianPDF S x ≠ ∞ :=
  ENNReal.ofReal_ne_top

@[fun_prop]
lemma measurable_mvGaussianPDFReal (S : Matrix ι ι ℝ) : Measurable (mvGaussianPDFReal S) := by
  unfold mvGaussianPDFReal; fun_prop

@[fun_prop]
lemma measurable_mvGaussianPDF (S : Matrix ι ι ℝ) : Measurable (mvGaussianPDF S) := by
  unfold mvGaussianPDF; fun_prop

/-- The continuous linear automorphism of `EuclideanSpace ℝ ι` given by an invertible matrix. -/
noncomputable def matrixCLE (B : Matrix ι ι ℝ) (hB : IsUnit B) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  ContinuousLinearEquiv.ofContinuousLinearMap (toEuclideanCLM (𝕜 := ℝ) B) (toEuclideanCLM (𝕜 := ℝ) B⁻¹)
    (by
      rw [← ContinuousLinearMap.mul_def, ← map_mul,
        Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB), map_one]
      rfl)
    (by
      rw [← ContinuousLinearMap.mul_def, ← map_mul,
        Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB), map_one]
      rfl)

@[simp] lemma matrixCLE_apply (B : Matrix ι ι ℝ) (hB : IsUnit B) (x : EuclideanSpace ℝ ι) :
    matrixCLE B hB x = toEuclideanCLM (𝕜 := ℝ) B x := rfl

@[simp] lemma matrixCLE_symm_apply (B : Matrix ι ι ℝ) (hB : IsUnit B) (x : EuclideanSpace ℝ ι) :
    (matrixCLE B hB).symm x = toEuclideanCLM (𝕜 := ℝ) B⁻¹ x := rfl

lemma det_matrixCLE (B : Matrix ι ι ℝ) (hB : IsUnit B) :
    LinearMap.det ((matrixCLE B hB : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = B.det := by
  change LinearMap.det (toEuclideanLin B) = B.det
  rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

/-- Image of a Gaussian density under an invertible matrix `B` with `B Bᵀ = S`. -/
lemma map_withDensity_std_eq (S B : Matrix ι ι ℝ) (hB : IsUnit B) (hBS : B * Bᵀ = S)
    (hBdet : 0 < B.det) :
    (volume.withDensity (fun x => ENNReal.ofReal (stdGaussianPDFReal (ι := ι) x))).map (matrixCLE B hB) =
      volume.withDensity (mvGaussianPDF S) := by
  rw [map_withDensity_linearEquiv _ _ measurable_stdGaussianPDFReal.ennreal_ofReal, det_matrixCLE]
  congr 1
  funext y
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mvGaussianPDF]
  congr 1
  have hdet : S.det = B.det ^ 2 := by rw [← hBS, det_mul, det_transpose]; ring
  have hSinv : S⁻¹ = (B⁻¹)ᵀ * B⁻¹ := by
    rw [← hBS, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hq : ‖(matrixCLE B hB).symm y‖ ^ 2 = y.ofLp ⬝ᵥ S⁻¹ *ᵥ y.ofLp := by
    rw [matrixCLE_symm_apply, EuclideanSpace.real_norm_sq_eq, hSinv, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp [dotProduct, sq]
  rw [stdGaussianPDFReal, hq, abs_of_pos (inv_pos.2 hBdet), mvGaussianPDFReal, hdet]
  have : (B.det ^ 2) ^ (-(1 : ℝ) / 2) = (B.det)⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hBdet.le]; norm_num; rw [rpow_neg_one]
  rw [this]; ring

/-- **Density of a centred multivariate Gaussian law.** For a positive definite `S`,
`multivariateGaussian 0 S = volume.withDensity (mvGaussianPDF S)`, with
`mvGaussianPDF S x = (2π)^{-n/2} (det S)^{-1/2} exp(-½ xᵀ S⁻¹ x)`. -/
theorem multivariateGaussian_eq_withDensity {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    multivariateGaussian 0 S = volume.withDensity (mvGaussianPDF S) := by
  set R := CFC.sqrt S with hRdef
  have hR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hRpsd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hRt : Rᵀ = R := by
    have := hRpsd.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hdetR : R.det * R.det = S.det := by rw [← det_mul, hR]
  have hRdet : 0 < R.det := by
    rcases hRpsd.det_nonneg.lt_or_eq with h | h
    · exact h
    · have := hS.det_pos; rw [← hdetR, ← h] at this; simp at this
  have hRu : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).2 (isUnit_iff_ne_zero.2 hRdet.ne')
  have hmv : multivariateGaussian 0 S = (stdGaussian (EuclideanSpace ℝ ι)).map (matrixCLE R hRu) := by
    simp only [multivariateGaussian, zero_add]
    rfl
  rw [hmv, stdGaussian_eq_withDensity, map_withDensity_std_eq S R hRu (by rw [hRt, hR]) hRdet]

end Multivariate

end GaussianLean.Density
