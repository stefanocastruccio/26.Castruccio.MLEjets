import GaussianLean.Densities.Density
import GaussianLean.Densities.Jacobi

/-!
# Gaussian likelihood ratios and scores

* `multivariateGaussian_eq_withDensity_ratio`, `rnDeriv_multivariateGaussian`: the likelihood ratio
  `dN(0,S₁)/dN(0,S₀)` is the ratio of densities `φ_{S₁}/φ_{S₀}`;
* `log_mvGaussianPDFReal_ratio`: in whitened coordinates `z = B y` (`B S₀ Bᵀ = I`), with `I + E = B S₁ Bᵀ` and
  `N = E (I+E)⁻¹`, `log(φ_{S₁}/φ_{S₀})(y) = ½(zᵀ N z - tr N) - ½(log det(I+E) - tr N)`;
* `hasDerivAt_inv_curve'`: derivative of `t ↦ Σ(t)⁻¹`;
* `hasDerivAt_log_mvGaussianPDFReal` (**score**): `d/dt log φ_{Σ(t)}(y) = ½(yᵀ Σ⁻¹ Σ' Σ⁻¹ y - tr(Σ⁻¹ Σ'))`, by Jacobi's
  formula.
-/

namespace GaussianLean.Density

open MeasureTheory ProbabilityTheory Matrix Real WithLp
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Ratio

/-- `N(0,S₁) = N(0,S₀).withDensity (φ_{S₁}/φ_{S₀})`. -/
theorem multivariateGaussian_eq_withDensity_ratio {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    multivariateGaussian 0 S₁ =
      (multivariateGaussian 0 S₀).withDensity (fun y => ENNReal.ofReal (mvGaussianPDFReal S₁ y / mvGaussianPDFReal S₀ y)) := by
  rw [multivariateGaussian_eq_withDensity hS₀, multivariateGaussian_eq_withDensity hS₁,
    ← withDensity_mul _ (measurable_mvGaussianPDF _) (by fun_prop)]
  congr 1
  funext y
  simp only [Pi.mul_apply, mvGaussianPDF]
  rw [← ENNReal.ofReal_mul (mvGaussianPDFReal_pos hS₀ y).le, mul_div_cancel₀ _ (mvGaussianPDFReal_pos hS₀ y).ne']

/-- **Likelihood ratio between centred Gaussian laws**: `dN(0,S₁)/dN(0,S₀) = φ_{S₁}/φ_{S₀}` almost everywhere. -/
theorem rnDeriv_multivariateGaussian {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    (multivariateGaussian 0 S₁).rnDeriv (multivariateGaussian 0 S₀) =ᵐ[multivariateGaussian 0 S₀]
      fun y => ENNReal.ofReal (mvGaussianPDFReal S₁ y / mvGaussianPDFReal S₀ y) := by
  conv_lhs => rw [multivariateGaussian_eq_withDensity_ratio hS₀ hS₁]
  exact Measure.rnDeriv_withDensity _ (by fun_prop)

lemma log_mvGaussianPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef) (y : EuclideanSpace ℝ ι) :
    Real.log (mvGaussianPDFReal S y) = Real.log ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) -
      (1 / 2) * Real.log S.det - (1 / 2) * (y.ofLp ⬝ᵥ S⁻¹ *ᵥ y.ofLp) := by
  have h := hS.det_pos
  have hc : 0 < (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := by have := Real.pi_pos; positivity
  unfold mvGaussianPDFReal
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hc.ne' (by positivity), Real.log_rpow h,
    Real.log_exp]
  ring

omit [DecidableEq ι] in
/-- `xᵀ (Bᵀ M B) x = (B x)ᵀ M (B x)`. -/
lemma dotProduct_transpose_mul_mul (B M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (Bᵀ * M * B) *ᵥ x = (B *ᵥ x) ⬝ᵥ (M *ᵥ (B *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- **Log-likelihood ratio in whitened coordinates** (`lem:tr-kl`, `lem:lk-quad`). If `B S₀ Bᵀ = I`, `I + E = B S₁ Bᵀ`,
`N = E (I+E)⁻¹` and `z = B y`, then
`log(φ_{S₁}(y)/φ_{S₀}(y)) = ½(zᵀ N z - tr N) - ½(log det(I+E) - tr N)`. -/
theorem log_mvGaussianPDFReal_ratio {S₀ S₁ B : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (h₀ : B * S₀ * Bᵀ = 1) (y : EuclideanSpace ℝ ι) :
    Real.log (mvGaussianPDFReal S₁ y / mvGaussianPDFReal S₀ y) =
      (1 / 2) * ((B *ᵥ y.ofLp) ⬝ᵥ ((B * S₁ * Bᵀ - 1) * (1 + (B * S₁ * Bᵀ - 1))⁻¹) *ᵥ (B *ᵥ y.ofLp) -
        ((B * S₁ * Bᵀ - 1) * (1 + (B * S₁ * Bᵀ - 1))⁻¹).trace) -
      (1 / 2) * (Real.log (1 + (B * S₁ * Bᵀ - 1)).det - ((B * S₁ * Bᵀ - 1) * (1 + (B * S₁ * Bᵀ - 1))⁻¹).trace) := by
  set E := B * S₁ * Bᵀ - 1
  have hIE : 1 + E = B * S₁ * Bᵀ := by simp [E]
  have d₀ := hS₀.det_pos
  have d₁ := hS₁.det_pos
  have e₀ := congrArg det h₀
  rw [det_mul, det_mul, det_transpose, det_one] at e₀
  have hB : B.det ≠ 0 := by intro h; rw [h] at e₀; simp at e₀
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  have hdetIE : (1 + E).det = B.det * S₁.det * B.det := by rw [hIE, det_mul, det_mul, det_transpose]
  have hIEu : IsUnit (1 + E).det := isUnit_iff_ne_zero.2 (by rw [hdetIE]; positivity)
  have hBB : B⁻¹ * B = 1 := nonsing_inv_mul B hBu
  -- inverses in whitened coordinates
  have hinv0 : S₀⁻¹ = Bᵀ * 1 * B := by
    apply inv_eq_right_inv
    calc S₀ * (Bᵀ * 1 * B) = (B⁻¹ * B) * S₀ * Bᵀ * B := by rw [hBB]; simp [Matrix.mul_assoc]
      _ = B⁻¹ * (B * S₀ * Bᵀ) * B := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₀, Matrix.mul_one, hBB]
  have hinv1 : S₁⁻¹ = Bᵀ * (1 + E)⁻¹ * B := by
    apply inv_eq_right_inv
    calc S₁ * (Bᵀ * (1 + E)⁻¹ * B) = (B⁻¹ * B) * S₁ * Bᵀ * (1 + E)⁻¹ * B := by rw [hBB]; simp [Matrix.mul_assoc]
      _ = B⁻¹ * ((B * S₁ * Bᵀ) * (1 + E)⁻¹) * B := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← hIE, mul_nonsing_inv _ hIEu, Matrix.mul_one, hBB]
  -- `(I+E)⁻¹ = I - N`
  have hN : (1 + E)⁻¹ = 1 - E * (1 + E)⁻¹ := by
    have := mul_nonsing_inv (1 + E) hIEu
    rw [Matrix.add_mul, Matrix.one_mul] at this
    calc (1 + E)⁻¹ = ((1 + E)⁻¹ + E * (1 + E)⁻¹) - E * (1 + E)⁻¹ := by abel
      _ = 1 - E * (1 + E)⁻¹ := by rw [this]
  rw [Real.log_div (mvGaussianPDFReal_pos hS₁ y).ne' (mvGaussianPDFReal_pos hS₀ y).ne', log_mvGaussianPDFReal hS₁,
    log_mvGaussianPDFReal hS₀, hinv0, hinv1.trans (congrArg (fun M => Bᵀ * M * B) hN), dotProduct_transpose_mul_mul,
    dotProduct_transpose_mul_mul,
    Matrix.sub_mulVec, dotProduct_sub, hdetIE]
  have hl : Real.log (B.det * S₁.det * B.det) = Real.log S₁.det - Real.log S₀.det := by
    have hb0 : Real.log (B.det * S₀.det * B.det) = 0 := by rw [e₀, Real.log_one]
    rw [show B.det * S₁.det * B.det = (B.det * B.det) * S₁.det by ring,
      Real.log_mul (mul_ne_zero hB hB) d₁.ne']
    rw [show B.det * S₀.det * B.det = (B.det * B.det) * S₀.det by ring,
      Real.log_mul (mul_ne_zero hB hB) d₀.ne'] at hb0
    linarith
  rw [hl, Matrix.one_mulVec]
  ring

end Ratio

section Score

open scoped Matrix.Norms.L2Operator

/-- **Derivative of the inverse along a curve**: if `Σ(t₀)` is invertible and `Σ'(t₀) = D`, then
`d/dt Σ(t)⁻¹ = -Σ⁻¹ D Σ⁻¹` at `t₀` (`L²` operator norm on matrices). -/
theorem hasDerivAt_inv_curve' (Sig : ℝ → Matrix ι ι ℝ) (D : Matrix ι ι ℝ) (t₀ : ℝ)
    (hd : HasDerivAt Sig D t₀) (hu : IsUnit (Sig t₀)) :
    HasDerivAt (fun t => (Sig t)⁻¹) (-((Sig t₀)⁻¹ * D * (Sig t₀)⁻¹)) t₀ := by
  obtain ⟨u, hu⟩ := hu
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h1
  have h2 := h1.comp_hasDerivAt t₀ hd
  have e : ∀ M : Matrix ι ι ℝ, Ring.inverse M = M⁻¹ := fun M => (Matrix.nonsing_inv_eq_ringInverse M).symm
  have hinv : (Sig t₀)⁻¹ = ↑u⁻¹ := by rw [← hu, ← e, Ring.inverse_unit]
  have hfun : (fun t => (Sig t)⁻¹) = Ring.inverse ∘ Sig := by funext t; simp [e]
  rw [hfun, hinv]
  convert h2 using 1
  simp [ContinuousLinearMap.mulLeftRight_apply, Matrix.mul_assoc]

/-- **Gaussian score** (`lem:lk-quad`, eq. `lk-scorep`). If `Σ(t)` is differentiable at `t₀` (`L²` operator norm) with
derivative `D` and `Σ(t₀)` is positive definite, then
`d/dt log φ_{Σ(t)}(y) = ½(yᵀ Σ⁻¹ D Σ⁻¹ y - tr(Σ⁻¹ D))` at `t₀`. -/
theorem hasDerivAt_log_mvGaussianPDFReal {Sig : ℝ → Matrix ι ι ℝ} {D : Matrix ι ι ℝ} {t₀ : ℝ}
    (hd : HasDerivAt Sig D t₀) (hpos : (Sig t₀).PosDef) (y : EuclideanSpace ℝ ι) :
    HasDerivAt (fun t => Real.log (mvGaussianPDFReal (Sig t) y))
      ((1 / 2) * (y.ofLp ⬝ᵥ ((Sig t₀)⁻¹ * D * (Sig t₀)⁻¹) *ᵥ y.ofLp - ((Sig t₀)⁻¹ * D).trace)) t₀ := by
  set c := Real.log ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2))
  have hdet : HasDerivAt (fun t => (Sig t).det) ((adjugate (Sig t₀) * D).trace) t₀ :=
    hasDerivAt_det_of_hasDerivAt hd
  have hlogdet := hasDerivAt_log_det_of_hasDerivAt hd hpos.det_pos
  have hu : IsUnit (Sig t₀) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hpos.det_pos.ne')
  have hinv := hasDerivAt_inv_curve' Sig D t₀ hd hu
  -- the quadratic form `M ↦ yᵀ M y` is a continuous linear map
  let Q : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => y.ofLp ⬝ᵥ M *ᵥ y.ofLp
      map_add' := fun M N => by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r M => by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hq : HasDerivAt (fun t => y.ofLp ⬝ᵥ (Sig t)⁻¹ *ᵥ y.ofLp)
      (y.ofLp ⬝ᵥ (-((Sig t₀)⁻¹ * D * (Sig t₀)⁻¹)) *ᵥ y.ofLp) t₀ :=
    (LinearMap.toContinuousLinearMap Q).hasFDerivAt.comp_hasDerivAt t₀ hinv
  have hmain : HasDerivAt (fun t => c - (1 / 2) * Real.log (Sig t).det - (1 / 2) * (y.ofLp ⬝ᵥ (Sig t)⁻¹ *ᵥ y.ofLp))
      ((1 / 2) * (y.ofLp ⬝ᵥ ((Sig t₀)⁻¹ * D * (Sig t₀)⁻¹) *ᵥ y.ofLp - ((Sig t₀)⁻¹ * D).trace)) t₀ := by
    convert ((hasDerivAt_const t₀ c).sub (hlogdet.const_mul (1 / 2))).sub (hq.const_mul (1 / 2)) using 1
    rw [Matrix.neg_mulVec, dotProduct_neg]
    ring
  -- `det Σ(t) > 0` near `t₀`
  have hev : ∀ᶠ t in nhds t₀, 0 < (Sig t).det :=
    hdet.continuousAt.eventually (lt_mem_nhds hpos.det_pos)
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  have hc : 0 < (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := by have := Real.pi_pos; positivity
  unfold mvGaussianPDFReal
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hc.ne' (by positivity), Real.log_rpow ht,
    Real.log_exp]
  ring

end Score

section Moments

/-- Coordinates of a centred Gaussian vector are square integrable. -/
lemma memLp_eval_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    MemLp (fun y : EuclideanSpace ℝ ι => y i) 2 (multivariateGaussian 0 S) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval_multivariateGaussian hS (i := i))

/-- `E[yᵢ yⱼ] = Sᵢⱼ` under `N(0,S)`. -/
lemma integral_mul_eval_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    ∫ y, y i * y j ∂(multivariateGaussian 0 S) = S i j := by
  have hmean : ∀ k, ∫ y, y k ∂(multivariateGaussian 0 S) = 0 := by
    intro k
    have h := (measurePreserving_eval_multivariateGaussian hS (μ := 0) (i := k))
    rw [show (∫ y, y k ∂(multivariateGaussian 0 S)) =
        ∫ x, x ∂((multivariateGaussian 0 S).map (fun y : EuclideanSpace ℝ ι => y k)) from
      (integral_map h.measurable.aemeasurable aestronglyMeasurable_id).symm, h.map_eq]
    simp
  have := covariance_eval_multivariateGaussian (μ := 0) hS i j
  rw [covariance, hmean, hmean] at this
  simpa using this

/-- **Mean of a Gaussian quadratic form**: `E[yᵀ M y] = tr(M S)` under `N(0,S)`. -/
theorem integral_quadForm_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (M : Matrix ι ι ℝ) :
    ∫ y, y.ofLp ⬝ᵥ M *ᵥ y.ofLp ∂(multivariateGaussian 0 S) = (M * S).trace := by
  have hint : ∀ i j, Integrable (fun y : EuclideanSpace ℝ ι => y i * y j) (multivariateGaussian 0 S) :=
    fun i j => (memLp_eval_multivariateGaussian hS i).integrable_mul (memLp_eval_multivariateGaussian hS j)
  have hexp : ∀ y : EuclideanSpace ℝ ι, y.ofLp ⬝ᵥ M *ᵥ y.ofLp = ∑ i, ∑ j, M i j * (y i * y j) := by
    intro y
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexp]
  rw [integral_finsetSum (s := Finset.univ) (f := fun i (y : EuclideanSpace ℝ ι) => ∑ j, M i j * (y i * y j))
    fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
  have hin : ∀ i, ∫ y, ∑ j, M i j * (y i * y j) ∂(multivariateGaussian 0 S) = ∑ j, M i j * S i j := by
    intro i
    rw [integral_finsetSum (s := Finset.univ) (f := fun j (y : EuclideanSpace ℝ ι) => M i j * (y i * y j))
      fun j _ => (hint i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_mul_eval_multivariateGaussian hS]
  simp_rw [hin]
  have hSt : Sᵀ = S := by
    have := hS.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hSt, transpose_apply, hSt]

end Moments

end GaussianLean.Density
