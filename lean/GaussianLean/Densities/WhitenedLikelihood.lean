import GaussianLean.Densities.Likelihood
import GaussianLean.Densities.LikelihoodAlgebra

/-!
# Measure-level steps of `lem:tr-kl` and `lem:lk-quad`

With the Gaussian density library:

* `tr_kl_logLik` (`lem:tr-kl`, `lem:lk-quad`): `log dP_p/dP_0 = 𝒱(p) - 𝒦(p)` almost surely under `P_0`, with
  `𝒱 = ½(Zᵀ N Z - tr N)`, `𝒦 = ½ ∑ ψ(λᵢ)`, `ψ(λ) = log(1+λ) - λ/(1+λ)`, `Z = B Y` the whitened observation
  (`B Σ₀ Bᵀ = I`), `I + E = B Σ_p Bᵀ` with eigenvalues `1 + λᵢ`, `N = E (I+E)⁻¹`;
* `integral_whitened_quadForm` (`lem:lk-quad`): `E₀[Zᵀ N Z] = tr N`, i.e. `E₀ 𝒱 = 0`;
* `lk_quad_score` (`lem:lk-quad`, eq. `lk-scorep`): the derivative of `t ↦ log dP_{p(t)}/dP_0 (Y)` is
  `½(Yᵀ Σ⁻¹ Σ' Σ⁻¹ Y - tr(Σ⁻¹ Σ'))` (Jacobi's formula).
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Matrix Real WithLp GaussianLean.Density

variable {n : ℕ}

/-- The whitened covariance `B S₁ Bᵀ - I` is symmetric. -/
lemma isHermitian_whitened {S₁ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosDef) (B : Matrix (Fin n) (Fin n) ℝ) :
    (B * S₁ * Bᵀ - 1).IsHermitian := by
  have h := hS₁.isHermitian
  unfold IsHermitian at h ⊢
  rw [conjTranspose_eq_transpose_of_trivial] at h ⊢
  simp [transpose_sub, Matrix.mul_assoc, h]

/-- If `I + E` is positive definite, `1 + λᵢ > 0` for the eigenvalues `λᵢ` of the symmetric `E`. -/
lemma one_add_eigenvalues_pos {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsHermitian) (h : (1 + E).PosDef)
    (i : Fin n) : 0 < 1 + hE.eigenvalues i := by
  set v := hE.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hE.eigenvectorBasis.orthonormal.1 i
  have hv0 : (v : Fin n → ℝ) ≠ 0 := by
    intro h0; apply one_ne_zero (α := ℝ); rw [← hv]
    have : v = 0 := by ext j; simpa using congrFun h0 j
    simp [this]
  have hpos := h.re_dotProduct_pos hv0
  have hvv : star (v : Fin n → ℝ) ⬝ᵥ (v : Fin n → ℝ) = 1 := by
    have := EuclideanSpace.inner_eq_star_dotProduct v v
    rw [real_inner_self_eq_norm_sq, hv, one_pow, dotProduct_comm] at this
    exact this.symm
  rw [hE.eigenvalues_eq i]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, map_add, RCLike.re_to_real] at hpos ⊢
  rw [hvv] at hpos
  exact hpos

/-- **`lem:tr-kl` / `lem:lk-quad`, the log-likelihood ratio.** For positive definite `Σ₀`, `Σ_p` and a whitening `B`
(`B Σ₀ Bᵀ = I`), let `E = B Σ_p Bᵀ - I` (symmetric, `I + E > 0`) with eigenvalues `λᵢ`, `N = E (I+E)⁻¹` and
`Z = B Y`. Then, `P₀`-almost surely,
`log (dP_p/dP_0)(Y) = ½(Zᵀ N Z - tr N) - ½ ∑ᵢ ψ(λᵢ)`, `ψ(λ) = log(1+λ) - λ/(1+λ)`.
(`𝒦 = ½ ∑ ψ(λᵢ)` is the divergence of `P₀` from `P_p`: `klDiv_multivariateGaussian`.) -/
theorem tr_kl_logLik {S₀ Sp B : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef) (hSp : Sp.PosDef)
    (h₀ : B * S₀ * Bᵀ = 1) :
    ∀ᵐ y ∂(multivariateGaussian 0 S₀),
      Real.log ((multivariateGaussian 0 Sp).rnDeriv (multivariateGaussian 0 S₀) y).toReal =
        (1 / 2) * ((B *ᵥ y.ofLp) ⬝ᵥ ((B * Sp * Bᵀ - 1) * (1 + (B * Sp * Bᵀ - 1))⁻¹) *ᵥ (B *ᵥ y.ofLp) -
          ((B * Sp * Bᵀ - 1) * (1 + (B * Sp * Bᵀ - 1))⁻¹).trace) -
        (1 / 2) * ∑ i, (Real.log (1 + (isHermitian_whitened hSp B).eigenvalues i) -
          (isHermitian_whitened hSp B).eigenvalues i / (1 + (isHermitian_whitened hSp B).eigenvalues i)) := by
  set E := B * Sp * Bᵀ - 1
  have hE := isHermitian_whitened hSp B
  -- `I + E = B Σ_p Bᵀ` is positive definite
  have e₀ := congrArg det h₀
  rw [det_mul, det_mul, det_transpose, det_one] at e₀
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 (by
    intro h; rw [h] at e₀; simp at e₀))
  have hIE : (1 + E).PosDef := by
    have : 1 + E = B * Sp * Bᵀ := by simp [E]
    rw [this]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hSp.mul_mul_conjTranspose_same ((Matrix.vecMul_injective_iff_isUnit).mpr hB)
  have hpos := one_add_eigenvalues_pos hE hIE
  have hspec := (lk_quad_spectral E hE hpos).2.2.1
  filter_upwards [rnDeriv_multivariateGaussian hS₀ hSp] with y hy
  rw [hy, ENNReal.toReal_ofReal (div_pos (mvGaussianPDFReal_pos hSp y) (mvGaussianPDFReal_pos hS₀ y)).le,
    log_mvGaussianPDFReal_ratio hS₀ hSp h₀]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **`lem:lk-quad`, score** (eq. `lk-scorep` before the change of coordinates of `lk_score_coords`). If
`t ↦ Σ(t)` is differentiable at `t₀` with derivative `Σ'` and `Σ(t₀)` is positive definite, then
`d/dt log (φ_{Σ(t)}/φ_{Σ₀})(Y) = ½(Yᵀ Σ⁻¹ Σ' Σ⁻¹ Y - tr(Σ⁻¹ Σ'))` at `t₀`; this uses Jacobi's formula. -/
theorem lk_quad_score {Sig : ℝ → Matrix (Fin n) (Fin n) ℝ} {D S₀ : Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ}
    (hd : HasDerivAt Sig D t₀) (hpos : (Sig t₀).PosDef) (hS₀ : S₀.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t => Real.log (mvGaussianPDFReal (Sig t) y / mvGaussianPDFReal S₀ y))
      ((1 / 2) * (y.ofLp ⬝ᵥ ((Sig t₀)⁻¹ * D * (Sig t₀)⁻¹) *ᵥ y.ofLp - ((Sig t₀)⁻¹ * D).trace)) t₀ := by
  have h := (hasDerivAt_log_mvGaussianPDFReal hd hpos y).sub_const (Real.log (mvGaussianPDFReal S₀ y))
  refine h.congr_of_eventuallyEq ?_
  have hdet : ∀ᶠ t in nhds t₀, 0 < (Sig t).det :=
    (hasDerivAt_det_of_hasDerivAt hd).continuousAt.eventually (lt_mem_nhds hpos.det_pos)
  filter_upwards [hdet] with t ht
  have hp : 0 < mvGaussianPDFReal (Sig t) y := by
    unfold mvGaussianPDFReal; have := Real.pi_pos; positivity
  rw [Real.log_div hp.ne' (mvGaussianPDFReal_pos hS₀ y).ne']

/-- **`lem:lk-quad`, `E₀ 𝒱 = 0`.** Under `P₀ = N(0,Σ₀)` with `B Σ₀ Bᵀ = I`, the whitened `Z = B Y` satisfies
`E₀[Zᵀ N Z] = tr N` for every matrix `N`, so `E₀[Zᵀ N Z - tr N] = 0`. -/
theorem integral_whitened_quadForm {S₀ B : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef) (h₀ : B * S₀ * Bᵀ = 1)
    (N : Matrix (Fin n) (Fin n) ℝ) :
    ∫ y, (B *ᵥ y.ofLp) ⬝ᵥ N *ᵥ (B *ᵥ y.ofLp) ∂(multivariateGaussian 0 S₀) = N.trace := by
  simp_rw [← dotProduct_transpose_mul_mul]
  rw [integral_quadForm_multivariateGaussian hS₀.posSemidef, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, h₀, Matrix.mul_one]

end GaussianLean
