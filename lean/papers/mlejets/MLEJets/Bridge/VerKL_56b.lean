import MLEJets.Bridge.VerMeas_56b
import GaussianLean.GaussianMeasures.KLComparison

/-!
# Both Kullback-Leibler divergences are comparable when the spectrum of `I + E` lies in `[c, C]`

`lem:kl-main`(a) in the form used by `pa-lem:verify`(K): `kl_compare_56b`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Verify56b

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.R1 MLEJets.Wendland MLEJets.TrSigmaR55e Metric Matrix ProbabilityTheory
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Simultaneous diagonalisation of two positive definite matrices with the bounds of the quadratic forms. -/
theorem simdiag_56b {n : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) {c C : ℝ}
    (h : ∀ x : Fin n → ℝ, c * (x ⬝ᵥ (S₀ *ᵥ x)) ≤ x ⬝ᵥ (S₁ *ᵥ x) ∧ x ⬝ᵥ (S₁ *ᵥ x) ≤ C * (x ⬝ᵥ (S₀ *ᵥ x))) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), IsUnit B ∧ B * S₀ * Bᵀ = 1 ∧ B * S₁ * Bᵀ = diagonal lam ∧
      ∀ i, c ≤ lam i ∧ lam i ≤ C := by
  -- a whitening of `S₀`
  obtain ⟨hE0, hV0⟩ := real_spectral S₀ h₀.isHermitian
  set V₀ : Matrix (Fin n) (Fin n) ℝ := (h₀.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set l₀ := h₀.isHermitian.eigenvalues
  have hl₀ : ∀ i, 0 < l₀ i := h₀.eigenvalues_pos
  set R : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => (√(l₀ i))⁻¹
  set W := R * V₀ᵀ
  have hW : W * S₀ * Wᵀ = 1 := by
    have h1 : W * S₀ * Wᵀ = R * (V₀ᵀ * S₀ * V₀) * R := by
      have hRt : Rᵀ = R := by simp [R]
      simp only [W, transpose_mul, transpose_transpose, hRt, Matrix.mul_assoc]
    have h2 : V₀ᵀ * S₀ * V₀ = diagonal l₀ := by
      conv_lhs => rw [hE0]
      calc V₀ᵀ * (V₀ * diagonal l₀ * V₀ᵀ) * V₀ = (V₀ᵀ * V₀) * diagonal l₀ * (V₀ᵀ * V₀) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV0, Matrix.one_mul, Matrix.mul_one]
    rw [h1, h2]
    simp only [R, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i
    have := Real.sq_sqrt (hl₀ i).le
    have h3 : √(l₀ i) ≠ 0 := (Real.sqrt_pos.2 (hl₀ i)).ne'
    field_simp
    exact this.symm
  -- spectral decomposition of `W S₁ Wᵀ`
  have hS₁t : S₁ᵀ = S₁ := by have := h₁.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hP : (W * S₁ * Wᵀ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [transpose_mul, transpose_transpose, hS₁t, Matrix.mul_assoc]
  obtain ⟨hE1, hV1⟩ := real_spectral _ hP
  set V₁ : Matrix (Fin n) (Fin n) ℝ := (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set lam := hP.eigenvalues
  set B := V₁ᵀ * W
  have hB0 : B * S₀ * Bᵀ = 1 := by
    calc B * S₀ * Bᵀ = V₁ᵀ * (W * S₀ * Wᵀ) * V₁ := by simp only [B, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hW, Matrix.mul_one, hV1]
  have hB1 : B * S₁ * Bᵀ = diagonal lam := by
    calc B * S₁ * Bᵀ = V₁ᵀ * (W * S₁ * Wᵀ) * V₁ := by simp only [B, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = V₁ᵀ * (V₁ * diagonal lam * V₁ᵀ) * V₁ := by rw [← hE1]
      _ = (V₁ᵀ * V₁) * diagonal lam * (V₁ᵀ * V₁) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV1, Matrix.one_mul, Matrix.mul_one]
  have hBu : IsUnit B := by
    have hd : B.det * (S₀ * Bᵀ).det = 1 := by rw [← det_mul, ← Matrix.mul_assoc, hB0, det_one]
    exact (isUnit_iff_isUnit_det B).2 (IsUnit.of_mul_eq_one _ hd)
  refine ⟨B, lam, hBu, hB0, hB1, fun i => ?_⟩
  -- test vector `Bᵀe_i`
  have hq : ∀ S : Matrix (Fin n) (Fin n) ℝ, (Bᵀ *ᵥ Pi.single i 1) ⬝ᵥ (S *ᵥ (Bᵀ *ᵥ Pi.single i 1)) = (B * S * Bᵀ) i i := fun S => by
    have e1 : (Bᵀ *ᵥ Pi.single i 1) ⬝ᵥ (S *ᵥ (Bᵀ *ᵥ Pi.single i 1)) = Pi.single i 1 ⬝ᵥ ((B * S * Bᵀ) *ᵥ Pi.single i 1) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (Pi.single i 1), ← Matrix.mulVec_transpose]
    rw [e1]; simp
  have h2 := h (Bᵀ *ᵥ Pi.single i 1)
  rw [hq, hq, hB0, hB1, diagonal_apply_eq, one_apply_eq, mul_one, mul_one] at h2
  exact h2

/-- **One divergence bounds the other** when `S₁` is between `cS₀` and `CS₀`. -/
theorem kl_compare_56b {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) : ∃ ρ > 0, ∀ {n : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ},
    S₀.PosDef → S₁.PosDef →
    (∀ x : Fin n → ℝ, c * (x ⬝ᵥ (S₀ *ᵥ x)) ≤ x ⬝ᵥ (S₁ *ᵥ x) ∧ x ⬝ᵥ (S₁ *ᵥ x) ≤ C * (x ⬝ᵥ (S₀ *ᵥ x))) →
    ρ * (InformationTheory.klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₀)).toReal ≤
      (InformationTheory.klDiv (multivariateGaussian 0 S₀) (multivariateGaussian 0 S₁)).toReal := by
  have hC : 0 < C := hc.trans_le hcC
  set X := C ^ 2 * (√c⁻¹ + 1) ^ 2
  have hX : 0 < X := by positivity
  refine ⟨c / X, by positivity, fun {n S₀ S₁} h₀ h₁ h => ?_⟩
  obtain ⟨B, lam, hB, hB0, hB1, hl⟩ := simdiag_56b h₀ h₁ h
  obtain ⟨-, h2, h3, -⟩ := klDiv_multivariateGaussian_comparable S₀ S₁ B h₀ h₁ hB lam hc hl hB0 hB1
  set T := (1 / 2) * (∑ i, (lam i - 1) ^ 2)
  calc c / X * (InformationTheory.klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₀)).toReal
      ≤ c / X * (T / c) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = T / X := by field_simp
    _ ≤ _ := h3

/-- For real coefficients, `xᵀΣ[f]x = ∫|∑x_ke^{i⟨t_k,·⟩}|²f`; so `SpecIn_56b` bounds `Σ[(1+r)f₀]` by `Σ[f₀]`. -/
theorem spec_quad_56b {f₀ f₁ : E → ℝ} (hI0 : Integrable f₀) (hI1 : Integrable f₁) (h0 : ∀ ω, 0 < f₀ ω) (h1 : ∀ ω, 0 ≤ f₁ ω)
    (he0 : ∀ ω, f₀ (-ω) = f₀ ω) (he1 : ∀ ω, f₁ (-ω) = f₁ ω) {n : ℕ} (t : Fin n → E) {r : E → ℝ}
    (hr : ∀ ω, (1 + r ω) * f₀ ω = f₁ ω) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (h : SpecIn_56b f₀ t r c C) (x : Fin n → ℝ) :
    c * (x ⬝ᵥ (specCov volume t f₀ *ᵥ x)) ≤ x ⬝ᵥ (specCov volume t f₁ *ᵥ x) ∧
      x ⬝ᵥ (specCov volume t f₁ *ᵥ x) ≤ C * (x ⬝ᵥ (specCov volume t f₀ *ᵥ x)) := by
  set a : Fin n → ℂ := fun j => (x j : ℂ)
  have key : ∀ f : E → ℝ, Integrable f → (∀ ω, f (-ω) = f ω) →
      x ⬝ᵥ (specCov volume t f *ᵥ x) = ∫ ω, f ω * ‖trig t a ω‖ ^ 2 := fun f hf hfe => by
    have h := quadC_specCov_55e hf hfe t a
    rw [← h]
    unfold quadC
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp [a]
  have hlin : ∀ f : E → ℝ, Integrable f → (∀ ω, 0 ≤ f ω) →
      ∫⁻ ω, ENNReal.ofReal (f ω * ‖trig t a ω‖ ^ 2) = ENNReal.ofReal (∫ ω, f ω * ‖trig t a ω‖ ^ 2) := fun f hf hf0 =>
    (ofReal_integral_eq_lintegral_ofReal (integrable_mul_norm_trig_sq t a hf)
      (Eventually.of_forall fun ω => mul_nonneg (hf0 ω) (sq_nonneg _))).symm
  have hv : vNormSq_55e f₀ 0 t a = ENNReal.ofReal (∫ ω, f₀ ω * ‖trig t a ω‖ ^ 2) := by
    rw [vNorm_56b, ← hlin f₀ hI0 fun ω => (h0 ω).le]
    exact lintegral_congr fun ω => by rw [mul_comm]
  have hv1 : ∫⁻ ω, ENNReal.ofReal ((1 + r ω) * ‖trig t a ω‖ ^ 2 * f₀ ω) = ENNReal.ofReal (∫ ω, f₁ ω * ‖trig t a ω‖ ^ 2) := by
    rw [← hlin f₁ hI1 h1]
    exact lintegral_congr fun ω => by rw [← hr ω]; congr 1; ring
  have hn0 : 0 ≤ ∫ ω, f₀ ω * ‖trig t a ω‖ ^ 2 := integral_nonneg fun ω => mul_nonneg (h0 ω).le (sq_nonneg _)
  have hn1 : 0 ≤ ∫ ω, f₁ ω * ‖trig t a ω‖ ^ 2 := integral_nonneg fun ω => mul_nonneg (h1 ω) (sq_nonneg _)
  obtain ⟨h2, h3⟩ := h a
  rw [hv, hv1, ← ENNReal.ofReal_mul hc] at h2
  rw [hv, hv1, ← ENNReal.ofReal_mul hC] at h3
  rw [key f₀ hI0 he0, key f₁ hI1 he1]
  exact ⟨(ENNReal.ofReal_le_ofReal_iff hn1).1 h2, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hn0)).1 h3⟩

end MLEJets.Verify56b
