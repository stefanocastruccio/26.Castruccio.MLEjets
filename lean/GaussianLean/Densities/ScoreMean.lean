import Mathlib
import GaussianLean.Densities.Likelihood
import GaussianLean.Traces.TraceRepresentation
import GaussianLean.Traces.Compressions

/-!
# Mean of the Gaussian score at a wrong covariance

Under `N(0, Σ₀)`, the score of the Gaussian log-likelihood at a covariance `Σ` in a direction with covariance
derivative `D`, `½(yᵀ Σ⁻¹ D Σ⁻¹ y - tr(Σ⁻¹ D))`, has mean `½ tr(Σ⁻¹ D Σ⁻¹ (Σ₀ - Σ))` (zero when `Σ₀ = Σ`):

* `integrable_quadForm_multivariateGaussian`: `y ↦ yᵀ M y` is integrable under `N(0, S)`;
* `integral_score_multivariateGaussian`: the mean formula;
* `integral_deriv_log_mvGaussianPDFReal`: the same for the derivative of `t ↦ log φ_{Σ(t)}(y)` (the score itself);
* `integral_score_trace_rep`: in a representation `Σ = ΦᵀΦ`, `D = Φᵀ S Φ`, `Σ₀ - Σ = Φᵀ R Φ`, the mean is
  `½ tr(S Π R Π)`, `Π = Φ(ΦᵀΦ)⁻¹Φᵀ`;
* `trace_one_proj_diagonal_proj`: for `S = I` and `R = diag r`, `tr(Π R Π) = ∑_j r_j Π_jj`;
* `abs_sum_mul_sub_le_of_christoffel`: a comparison `|∑ r_j p_j - c ∑ r_j λ_j| ≤ ε ∑_G m λ + (C₀ + c) ∑_{Gᶜ} m λ`
  when `|p_j - c λ_j| ≤ ε λ_j` on `G`, `0 ≤ p_j ≤ C₀ λ_j` and `|r_j| ≤ m_j` (the Christoffel step for
  `∫ r Π(ω, ω) dω`).
-/

namespace GaussianLean.Density

open Matrix MeasureTheory ProbabilityTheory WithLp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gaussian quadratic forms are integrable. -/
theorem integrable_quadForm_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (M : Matrix ι ι ℝ) :
    Integrable (fun y : EuclideanSpace ℝ ι => y.ofLp ⬝ᵥ M *ᵥ y.ofLp) (multivariateGaussian 0 S) := by
  have hint : ∀ i j, Integrable (fun y : EuclideanSpace ℝ ι => y i * y j) (multivariateGaussian 0 S) :=
    fun i j => (memLp_eval_multivariateGaussian hS i).integrable_mul (memLp_eval_multivariateGaussian hS j)
  have hexp : (fun y : EuclideanSpace ℝ ι => y.ofLp ⬝ᵥ M *ᵥ y.ofLp) =
      fun y => ∑ i, ∑ j, M i j * (y i * y j) := by
    funext y
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexp]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _

/-- **Mean of the score at a wrong covariance**: under `N(0, Σ₀)`,
`E ½(yᵀ Σ⁻¹ D Σ⁻¹ y - tr(Σ⁻¹ D)) = ½ tr(Σ⁻¹ D Σ⁻¹ (Σ₀ - Σ))`. -/
theorem integral_score_multivariateGaussian {S S₀ D : Matrix ι ι ℝ} (hS : S.PosDef) (hS₀ : S₀.PosSemidef) :
    ∫ y, (1 / 2) * (y.ofLp ⬝ᵥ (S⁻¹ * D * S⁻¹) *ᵥ y.ofLp - (S⁻¹ * D).trace) ∂(multivariateGaussian 0 S₀) =
      (1 / 2) * (S⁻¹ * D * S⁻¹ * (S₀ - S)).trace := by
  have hu : IsUnit S.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  rw [integral_const_mul, integral_sub (integrable_quadForm_multivariateGaussian hS₀ _) (integrable_const _),
    integral_quadForm_multivariateGaussian hS₀, integral_const]
  simp only [probReal_univ, one_smul]
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc (S⁻¹ * D) S⁻¹ S, Matrix.nonsing_inv_mul _ hu,
    Matrix.mul_one]

/-- **Mean of the score**, for the derivative of `t ↦ log φ_{Σ(t)}(y)` at `t₀` with `Σ(t₀) = Σ`. -/
theorem integral_deriv_log_mvGaussianPDFReal {Sig : ℝ → Matrix ι ι ℝ} {D S₀ : Matrix ι ι ℝ} {t₀ : ℝ}
    (hd : HasDerivAt Sig D t₀) (hpos : (Sig t₀).PosDef) (hS₀ : S₀.PosSemidef) :
    ∫ y, deriv (fun t => Real.log (mvGaussianPDFReal (Sig t) y)) t₀ ∂(multivariateGaussian 0 S₀) =
      (1 / 2) * ((Sig t₀)⁻¹ * D * (Sig t₀)⁻¹ * (S₀ - Sig t₀)).trace := by
  rw [← integral_score_multivariateGaussian hpos hS₀]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    (hasDerivAt_log_mvGaussianPDFReal hd hpos y).deriv)

/-- **The mean of the score in a trace representation**: `Σ = ΦᵀΦ`, `D = Φᵀ S Φ`, `Σ₀ - Σ = Φᵀ R Φ` give
`½ tr(Σ⁻¹ D Σ⁻¹ (Σ₀ - Σ)) = ½ tr(S Π R Π)`. -/
theorem score_mean_trace_rep {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (S R : Matrix (Fin N) (Fin N) ℝ)
    {Sig D S₀ : Matrix (Fin n) (Fin n) ℝ} (hSig : Sig = Φᵀ * Φ) (hD : D = Φᵀ * S * Φ)
    (hR : S₀ - Sig = Φᵀ * R * Φ) :
    (1 / 2) * (Sig⁻¹ * D * Sig⁻¹ * (S₀ - Sig)).trace =
      (1 / 2) * (S * (Φ * (Φᵀ * Φ)⁻¹ * Φᵀ) * R * (Φ * (Φᵀ * Φ)⁻¹ * Φᵀ)).trace := by
  rw [hR, hD, hSig, trace_rep]

/-- For `S = I` and `R = diag r`: `tr(I Π R Π) = ∑_j r_j Π_jj` (`Π` idempotent). -/
theorem trace_one_proj_diagonal_proj {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (hP : P * P = P) (r : Fin N → ℝ) :
    (1 * P * diagonal r * P).trace = ∑ j, r j * P j j := by
  rw [Matrix.one_mul, trace_proj_sandwich P _ hP, trace_proj_diagonal]

/-- **Christoffel comparison** for `∑ r_j p_j` (`p_j = Π(ω_j, ω_j) λ_j`): if `|p_j - c λ_j| ≤ ε λ_j` on `G`,
`0 ≤ p_j ≤ C₀ λ_j` everywhere, `0 ≤ c ≤ C₀` and `|r_j| ≤ m_j`, then
`|∑ r_j p_j - c ∑ r_j λ_j| ≤ ε ∑_{G} m_j λ_j + 2 C₀ ∑_{Gᶜ} m_j λ_j`. -/
theorem abs_sum_mul_sub_le_of_christoffel {κ : Type*} [Fintype κ] (G : Finset κ) [DecidablePred (· ∈ G)]
    (p lam r m : κ → ℝ) (c C₀ ε : ℝ) (hc : 0 ≤ c) (hcC : c ≤ C₀) (hlam : ∀ j, 0 ≤ lam j)
    (hG : ∀ j ∈ G, |p j - c * lam j| ≤ ε * lam j) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ C₀ * lam j)
    (hr : ∀ j, |r j| ≤ m j) :
    |∑ j, r j * p j - c * ∑ j, r j * lam j| ≤
      ε * ∑ j ∈ G, m j * lam j + 2 * C₀ * ∑ j ∈ Finset.univ.filter (· ∉ G), m j * lam j := by
  have e : ∑ j, r j * p j - c * ∑ j, r j * lam j = ∑ j, r j * (p j - c * lam j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ G)]
  have hfil : Finset.univ.filter (· ∈ G) = G := by ext j; simp
  rw [hfil]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [abs_mul]
    calc |r j| * |p j - c * lam j| ≤ m j * (ε * lam j) :=
          mul_le_mul (hr j) (hG j hj) (abs_nonneg _) ((abs_nonneg _).trans (hr j))
      _ = ε * (m j * lam j) := by ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    have hm : 0 ≤ m j := (abs_nonneg _).trans (hr j)
    have h1 : |p j - c * lam j| ≤ 2 * C₀ * lam j := by
      obtain ⟨h0, h1⟩ := hp j
      have := hlam j
      rw [abs_le]; constructor <;> nlinarith
    calc |r j| * |p j - c * lam j| ≤ m j * (2 * C₀ * lam j) :=
          mul_le_mul (hr j) h1 (abs_nonneg _) hm
      _ = 2 * C₀ * (m j * lam j) := by ring

end GaussianLean.Density
