import GaussianLean.Densities.HellingerAffinity
import GaussianLean.Matrices.SimultaneousDiag
import GaussianLean.Elementary.LogCosh

/-!
# Hellinger affinity between centred Gaussian laws

* `map_matMap_multivariateGaussian`: the image of `N(0, S)` under `y ↦ W y` (`W` a rectangular matrix) is
  `N(0, W S Wᵀ)`;
* `lintegral_sqrt_mvGaussianPDF`: **closed form** of the Hellinger affinity,
  `∫ (φ_{S₀} φ_{S₁})^{1/2} = (det S₀)^{1/4} (det S₁)^{1/4} (det ½(S₀+S₁))^{-1/2}`;
* `lintegral_sqrt_mvGaussianPDF_eigen`: in terms of the generalized eigenvalues `λᵢ` of the pencil (`B S₀ Bᵀ = I`,
  `B S₁ Bᵀ = diag λ`), the affinity is `∏ᵢ (2√λᵢ/(1+λᵢ))^{1/2} = exp(-½ ∑ᵢ ζ(log λᵢ))`, `ζ(x) = log cosh(x/2)`;
* `lintegral_sqrt_mvGaussianPDF_le_map`: **data processing**: the affinity of `N(0,S₀)`, `N(0,S₁)` is at most that of
  their images `N(0, W S₀ Wᵀ)`, `N(0, W S₁ Wᵀ)` under any `W` with linearly independent rows; as a corollary
  (`affinityDet_le_map`) the determinant expression increases under such compressions.
-/

namespace GaussianLean.Density

open MeasureTheory ProbabilityTheory Matrix Real WithLp
open scoped ENNReal NNReal RealInnerProductSpace

section Map

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The linear map `y ↦ W y` between Euclidean spaces given by a rectangular matrix. -/
noncomputable def matMap (W : Matrix κ ι ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ κ :=
  toLp 2 (W *ᵥ y.ofLp)

omit [Fintype κ] in
lemma continuous_matMap (W : Matrix κ ι ℝ) : Continuous (matMap W) := by
  unfold matMap; fun_prop

lemma measurable_matMap (W : Matrix κ ι ℝ) : Measurable (matMap W) := (continuous_matMap W).measurable

lemma inner_matMap (W : Matrix κ ι ℝ) (y : EuclideanSpace ℝ ι) (t : EuclideanSpace ℝ κ) :
    ⟪matMap W y, t⟫ = ⟪y, matMap Wᵀ t⟫ := by
  simp only [matMap, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- **Linear image of a centred Gaussian law**: `(N(0,S)).map (y ↦ W y) = N(0, W S Wᵀ)` for any rectangular `W`. -/
theorem map_matMap_multivariateGaussian [DecidableEq ι] [DecidableEq κ] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (W : Matrix κ ι ℝ) :
    (multivariateGaussian 0 S).map (matMap W) = multivariateGaussian 0 (W * S * Wᵀ) := by
  have hS' : (W * S * Wᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same W
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map (measurable_matMap W).aemeasurable (by fun_prop)]
  simp_rw [inner_matMap]
  rw [← charFun_apply, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS']
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 3
  simp only [matMap]
  rw [Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]

end Map

section ClosedForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant expression of the Hellinger affinity: `(det S₀)^{1/4} (det S₁)^{1/4} (det ½(S₀+S₁))^{-1/2}`. -/
noncomputable def affinityDet (S₀ S₁ : Matrix ι ι ℝ) : ℝ :=
  S₀.det ^ (1 / 4 : ℝ) * S₁.det ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) • (S₀ + S₁)).det ^ (-(1 / 2) : ℝ)

/-- A Gaussian density integrates to one. -/
lemma lintegral_mvGaussianPDF {T : Matrix ι ι ℝ} (hT : T.PosDef) : ∫⁻ x, mvGaussianPDF T x = 1 := by
  have := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) => μ Set.univ) (multivariateGaussian_eq_withDensity hT)
  simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  exact this.symm

/-- Pointwise: `(φ_{S₀} φ_{S₁})^{1/2} = (det S₀)^{-1/4} (det S₁)^{-1/4} (det T)^{1/2} φ_T`, `T = (½(S₀⁻¹ + S₁⁻¹))⁻¹`. -/
lemma sqrt_mvGaussianPDFReal_mul {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (x : EuclideanSpace ℝ ι) :
    (mvGaussianPDFReal S₀ x * mvGaussianPDFReal S₁ x) ^ (1 / 2 : ℝ) =
      S₀.det ^ (-(1 / 4) : ℝ) * S₁.det ^ (-(1 / 4) : ℝ) * ((1 / 2 : ℝ) • (S₀⁻¹ + S₁⁻¹))⁻¹.det ^ (1 / 2 : ℝ) *
        mvGaussianPDFReal ((1 / 2 : ℝ) • (S₀⁻¹ + S₁⁻¹))⁻¹ x := by
  set M := (1 / 2 : ℝ) • (S₀⁻¹ + S₁⁻¹)
  have hM : M.PosDef := (hS₀.inv.add hS₁.inv).smul (by norm_num)
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 hM.det_pos.ne'
  have hMM : M⁻¹⁻¹ = M := Matrix.nonsing_inv_nonsing_inv M hMu
  set c := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2)
  have hc : 0 < c := by have := Real.pi_pos; positivity
  set d₀ := S₀.det
  set d₁ := S₁.det
  set dT := M⁻¹.det
  have h₀ : 0 < d₀ := hS₀.det_pos
  have h₁ : 0 < d₁ := hS₁.det_pos
  have hT : 0 < dT := hM.inv.det_pos
  set q₀ := x.ofLp ⬝ᵥ S₀⁻¹ *ᵥ x.ofLp
  set q₁ := x.ofLp ⬝ᵥ S₁⁻¹ *ᵥ x.ofLp
  have hq : x.ofLp ⬝ᵥ M⁻¹⁻¹ *ᵥ x.ofLp = (q₀ + q₁) / 2 := by
    rw [hMM]; simp only [M, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
    ring
  set Y := c * d₀ ^ (-(1 / 4) : ℝ) * d₁ ^ (-(1 / 4) : ℝ) * exp (-((q₀ + q₁) / 2) / 2)
  have hY : 0 ≤ Y := by positivity
  have r4 : ∀ d : ℝ, 0 < d → d ^ (-(1 / 4) : ℝ) * d ^ (-(1 / 4) : ℝ) = d ^ (-(1 : ℝ) / 2) := by
    intro d hd; rw [← rpow_add hd]; norm_num
  have key : mvGaussianPDFReal S₀ x * mvGaussianPDFReal S₁ x = Y * Y := by
    simp only [mvGaussianPDFReal, Y]
    rw [← r4 d₀ h₀, ← r4 d₁ h₁]
    have : exp (-q₀ / 2) * exp (-q₁ / 2) = exp (-((q₀ + q₁) / 2) / 2) * exp (-((q₀ + q₁) / 2) / 2) := by
      rw [← exp_add, ← exp_add]; ring_nf
    calc c * (d₀ ^ (-(1 / 4) : ℝ) * d₀ ^ (-(1 / 4) : ℝ)) * exp (-q₀ / 2) *
          (c * (d₁ ^ (-(1 / 4) : ℝ) * d₁ ^ (-(1 / 4) : ℝ)) * exp (-q₁ / 2))
        = c * c * (d₀ ^ (-(1 / 4) : ℝ) * d₀ ^ (-(1 / 4) : ℝ)) * (d₁ ^ (-(1 / 4) : ℝ) * d₁ ^ (-(1 / 4) : ℝ)) *
          (exp (-q₀ / 2) * exp (-q₁ / 2)) := by ring
      _ = _ := by rw [this]; ring
  rw [key, ← Real.sqrt_eq_rpow, Real.sqrt_mul_self hY]
  simp only [mvGaussianPDFReal, Y]
  rw [hq]
  have hTT : dT ^ (1 / 2 : ℝ) * dT ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← rpow_add hT]; norm_num
  calc c * d₀ ^ (-(1 / 4) : ℝ) * d₁ ^ (-(1 / 4) : ℝ) * exp (-((q₀ + q₁) / 2) / 2)
      = d₀ ^ (-(1 / 4) : ℝ) * d₁ ^ (-(1 / 4) : ℝ) * (dT ^ (1 / 2 : ℝ) * dT ^ (-(1 : ℝ) / 2)) * c *
          exp (-((q₀ + q₁) / 2) / 2) := by rw [hTT]; ring
    _ = _ := by ring

/-- **Hellinger affinity between centred Gaussian laws, closed form.** For positive definite `S₀`, `S₁`,
`∫ (φ_{S₀} φ_{S₁})^{1/2} dx = (det S₀)^{1/4} (det S₁)^{1/4} (det ½(S₀+S₁))^{-1/2}`. -/
theorem lintegral_sqrt_mvGaussianPDF {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    ∫⁻ x, (mvGaussianPDF S₀ x * mvGaussianPDF S₁ x) ^ (1 / 2 : ℝ) = ENNReal.ofReal (affinityDet S₀ S₁) := by
  set M := (1 / 2 : ℝ) • (S₀⁻¹ + S₁⁻¹)
  have hM : M.PosDef := (hS₀.inv.add hS₁.inv).smul (by norm_num)
  set C := S₀.det ^ (-(1 / 4) : ℝ) * S₁.det ^ (-(1 / 4) : ℝ) * M⁻¹.det ^ (1 / 2 : ℝ)
  have hC : 0 ≤ C := by
    have := hS₀.det_pos; have := hS₁.det_pos; have := hM.inv.det_pos; positivity
  have hpt : ∀ x, (mvGaussianPDF S₀ x * mvGaussianPDF S₁ x) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal C * mvGaussianPDF M⁻¹ x := by
    intro x
    simp only [mvGaussianPDF]
    rw [← ENNReal.ofReal_mul (mvGaussianPDFReal_pos hS₀ x).le, ENNReal.ofReal_rpow_of_nonneg
      (mul_pos (mvGaussianPDFReal_pos hS₀ x) (mvGaussianPDFReal_pos hS₁ x)).le (by norm_num),
      sqrt_mvGaussianPDFReal_mul hS₀ hS₁, ENNReal.ofReal_mul hC]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (measurable_mvGaussianPDF _), lintegral_mvGaussianPDF hM.inv, mul_one]
  congr 1
  -- `M = S₀⁻¹ (½(S₀+S₁)) S₁⁻¹`
  set A := (1 / 2 : ℝ) • (S₀ + S₁)
  have h₀ := hS₀.det_pos
  have h₁ := hS₁.det_pos
  have hA : A.PosDef := (hS₀.add hS₁).smul (by norm_num)
  have hAd := hA.det_pos
  have hMeq : M = S₀⁻¹ * A * S₁⁻¹ := by
    have u₀ : S₀⁻¹ * S₀ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h₀.ne')
    have u₁ : S₁ * S₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h₁.ne')
    simp only [M, A, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, u₀, Matrix.one_mul]
    rw [Matrix.mul_assoc, u₁, Matrix.mul_one, add_comm]
  have hdetM : M⁻¹.det = S₀.det * S₁.det / A.det := by
    rw [Matrix.det_nonsing_inv, hMeq, det_mul, det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv]
    simp only [Ring.inverse_eq_inv']
    field_simp
  simp only [C, affinityDet]
  rw [hdetM, div_rpow (by positivity) hAd.le, mul_rpow h₀.le h₁.le, rpow_neg hAd.le]
  have e₀ : S₀.det ^ (-(1 / 4) : ℝ) * S₀.det ^ (1 / 2 : ℝ) = S₀.det ^ (1 / 4 : ℝ) := by
    rw [← rpow_add h₀]; norm_num
  have e₁ : S₁.det ^ (-(1 / 4) : ℝ) * S₁.det ^ (1 / 2 : ℝ) = S₁.det ^ (1 / 4 : ℝ) := by
    rw [← rpow_add h₁]; norm_num
  rw [← e₀, ← e₁]
  ring

lemma affinityDet_pos {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) : 0 < affinityDet S₀ S₁ := by
  have := hS₀.det_pos; have := hS₁.det_pos
  have := ((hS₀.add hS₁).smul (by norm_num : (0 : ℝ) < 1 / 2)).det_pos
  unfold affinityDet; positivity

/-- `log cosh(½ log λ) = log((1+λ)/2) - ½ log λ` for `λ > 0`. -/
lemma zeta_log (l : ℝ) (hl : 0 < l) : zeta (Real.log l) = Real.log ((1 + l) / 2) - (1 / 2) * Real.log l := by
  unfold zeta
  have hs : Real.exp (Real.log l / 2) = Real.sqrt l := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hl]; ring_nf
  have hs' : Real.exp (-(Real.log l / 2)) = (Real.sqrt l)⁻¹ := by rw [Real.exp_neg, hs]
  have hsq : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  have hc : Real.cosh (Real.log l / 2) = ((1 + l) / 2) / Real.sqrt l := by
    rw [Real.cosh_eq, hs, hs']
    have := Real.mul_self_sqrt hl.le
    field_simp
    linarith
  rw [hc, Real.log_div (by positivity) hsq.ne', Real.log_sqrt hl.le]
  ring

/-- **Hellinger affinity in terms of the generalized eigenvalues.** If `B S₀ Bᵀ = I` and `B S₁ Bᵀ = diag λ`
(`λᵢ > 0` the eigenvalues of `S₀⁻¹ S₁`), the affinity is `∏ᵢ (2√λᵢ/(1+λᵢ))^{1/2} = exp(-½ ∑ᵢ ζ(log λᵢ))`. -/
theorem affinityDet_eq_eigen (S₀ S₁ B : Matrix ι ι ℝ) (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) (lam : ι → ℝ)
    (hlam : ∀ i, 0 < lam i) (h₀ : B * S₀ * Bᵀ = 1) (h₁ : B * S₁ * Bᵀ = diagonal lam) :
    affinityDet S₀ S₁ = ∏ i, (2 * Real.sqrt (lam i) / (1 + lam i)) ^ (1 / 2 : ℝ) ∧
      affinityDet S₀ S₁ = Real.exp (-(1 / 2) * ∑ i, zeta (Real.log (lam i))) := by
  set A := (1 / 2 : ℝ) • (S₀ + S₁)
  have hA : A.PosDef := (hS₀.add hS₁).smul (by norm_num)
  have d₀ := hS₀.det_pos
  have d₁ := hS₁.det_pos
  have dA := hA.det_pos
  have hBA : B * A * Bᵀ = diagonal fun i => (1 + lam i) / 2 := by
    simp only [A, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h₀, h₁]
    ext i j; by_cases h : i = j <;> simp [h]; ring
  have e₀ := congrArg det h₀
  have e₁ := congrArg det h₁
  have eA := congrArg det hBA
  rw [det_mul, det_mul, det_transpose, det_one] at e₀
  rw [det_mul, det_mul, det_transpose, det_diagonal] at e₁ eA
  set b := B.det * B.det
  have hb : 0 < b := by
    rcases (mul_self_nonneg B.det).lt_or_eq with h | h
    · exact h
    · exfalso; have : B.det * S₀.det * B.det = 0 := by rw [mul_comm B.det, mul_assoc, ← h]; ring
      linarith
  have lb0 : Real.log b + Real.log S₀.det = 0 := by
    rw [← Real.log_mul hb.ne' d₀.ne', show b * S₀.det = B.det * S₀.det * B.det by ring, e₀, Real.log_one]
  have lb1 : Real.log b + Real.log S₁.det = ∑ i, Real.log (lam i) := by
    rw [← Real.log_mul hb.ne' d₁.ne', show b * S₁.det = B.det * S₁.det * B.det by ring, e₁,
      Real.log_prod (fun i _ => (hlam i).ne')]
  have lbA : Real.log b + Real.log A.det = ∑ i, Real.log ((1 + lam i) / 2) := by
    rw [← Real.log_mul hb.ne' dA.ne', show b * A.det = B.det * A.det * B.det by ring, eA,
      Real.log_prod (fun i _ => by have := hlam i; positivity)]
  -- the logarithm of the affinity
  have hlog : Real.log (affinityDet S₀ S₁) =
      ∑ i, ((1 / 4) * Real.log (lam i) - (1 / 2) * Real.log ((1 + lam i) / 2)) := by
    unfold affinityDet
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow d₀, Real.log_rpow d₁, Real.log_rpow dA, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← lb1, ← lbA]
    change 1 / 4 * Real.log S₀.det + 1 / 4 * Real.log S₁.det + -(1 / 2) * Real.log A.det = _
    linear_combination (1 / 4 : ℝ) * lb0
  have hpos := affinityDet_pos hS₀ hS₁
  constructor
  · rw [← Real.exp_log hpos, hlog, ← Real.exp_log (Finset.prod_pos fun i _ => ?_), Real.log_prod (fun i _ => ?_)]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hl := hlam i
      have hsq : 0 < Real.sqrt (lam i) := Real.sqrt_pos.2 hl
      have e1 : Real.log (2 * Real.sqrt (lam i) / (1 + lam i)) =
          Real.log 2 + (1 / 2) * Real.log (lam i) - Real.log (1 + lam i) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hsq.ne', Real.log_sqrt hl.le]
        ring
      have e2 : Real.log ((1 + lam i) / 2) = Real.log (1 + lam i) - Real.log 2 :=
        Real.log_div (by positivity) (by norm_num)
      rw [Real.log_rpow (by positivity), e1, e2]
      ring
    · have hl := hlam i; have : 0 < Real.sqrt (lam i) := Real.sqrt_pos.2 hl; positivity
    · have hl := hlam i; have : 0 < Real.sqrt (lam i) := Real.sqrt_pos.2 hl; positivity
  · rw [← Real.exp_log hpos, hlog, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zeta_log _ (hlam i)]
    ring

end ClosedForm

section DataProcessing

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
lemma posDef_mul_mul_transpose {S : Matrix ι ι ℝ} (hS : S.PosDef) {W : Matrix κ ι ℝ}
    (hW : Function.Injective W.vecMul) : (W * S * Wᵀ).PosDef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same hW

omit [DecidableEq ι] [DecidableEq κ] in
/-- `W S Wᵀ ⪰ 0` for `S ⪰ 0` and any rectangular `W` (real form of `PosSemidef.mul_mul_conjTranspose_same`). -/
lemma posSemidef_mul_mul_transpose {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (W : Matrix κ ι ℝ) :
    (W * S * Wᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same W

/-- **Data processing for Gaussian laws.** For positive definite `S₀`, `S₁` and any `W` with linearly independent rows,
the Hellinger affinity of `N(0,S₀)`, `N(0,S₁)` is at most that of their images `N(0, W S₀ Wᵀ)`, `N(0, W S₁ Wᵀ)`
(the laws of `W Y`). -/
theorem lintegral_sqrt_mvGaussianPDF_le_map {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (W : Matrix κ ι ℝ) (hW : Function.Injective W.vecMul) :
    ∫⁻ x, (mvGaussianPDF S₀ x * mvGaussianPDF S₁ x) ^ (1 / 2 : ℝ) ≤
      ∫⁻ y, (mvGaussianPDF (W * S₀ * Wᵀ) y * mvGaussianPDF (W * S₁ * Wᵀ) y) ^ (1 / 2 : ℝ) := by
  have h₀ := posDef_mul_mul_transpose hS₀ hW
  have h₁ := posDef_mul_mul_transpose hS₁ hW
  refine lintegral_sqrt_mul_le_of_map volume volume (measurable_mvGaussianPDF _) (measurable_mvGaussianPDF _)
    (measurable_mvGaussianPDF _) (measurable_mvGaussianPDF _) (measurable_matMap W) ?_ ?_
    (fun y => (mvGaussianPDF_pos h₀ y).ne') (mvGaussianPDF_ne_top _) (fun y => (mvGaussianPDF_pos h₁ y).ne')
    (mvGaussianPDF_ne_top _)
  · rw [← multivariateGaussian_eq_withDensity hS₀, map_matMap_multivariateGaussian hS₀.posSemidef,
      multivariateGaussian_eq_withDensity h₀]
  · rw [← multivariateGaussian_eq_withDensity hS₁, map_matMap_multivariateGaussian hS₁.posSemidef,
      multivariateGaussian_eq_withDensity h₁]

/-- Matrix corollary of data processing: `affinityDet S₀ S₁ ≤ affinityDet (W S₀ Wᵀ) (W S₁ Wᵀ)`. -/
theorem affinityDet_le_map {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (W : Matrix κ ι ℝ) (hW : Function.Injective W.vecMul) :
    affinityDet S₀ S₁ ≤ affinityDet (W * S₀ * Wᵀ) (W * S₁ * Wᵀ) := by
  have h := lintegral_sqrt_mvGaussianPDF_le_map hS₀ hS₁ W hW
  rw [lintegral_sqrt_mvGaussianPDF hS₀ hS₁, lintegral_sqrt_mvGaussianPDF (posDef_mul_mul_transpose hS₀ hW)
    (posDef_mul_mul_transpose hS₁ hW)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (affinityDet_pos (posDef_mul_mul_transpose hS₀ hW)
    (posDef_mul_mul_transpose hS₁ hW)).le).1 h

end DataProcessing

end GaussianLean.Density
