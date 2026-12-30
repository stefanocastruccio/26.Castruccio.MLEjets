import Mathlib
import AsymptoticStats.QuadFormCLT
import GaussianLean.Densities.Likelihood
import GaussianLean.Traces.TraceRepresentation

/-!
# The Fisher information of a Gaussian covariance family as a trace (`lem:tr-rep`(b))

* `gaussian_fisher_trace`: for covariance curves `Σ_a(t)`, `Σ_b(t)` through `Σ₀` (positive definite) with symmetric
  derivatives `D_a`, `D_b` at `0`, the Fisher information `E₀[ℓ̇_a ℓ̇_b]`, `ℓ̇_a(y) = d/dt log φ_{Σ_a(t)}(y)|_{t=0}`
  (Mathlib's `deriv`, the Gaussian density `mvGaussianPDFReal`, the law `multivariateGaussian 0 Σ₀`), equals
  `½ tr(Σ₀⁻¹ D_a Σ₀⁻¹ D_b)`.
* `tr_rep_b`: **`lem:tr-rep`(b), eq. `infotrace`**, in the finite-dimensional form of `lem:tr-rep`(a)
  (`Σ₀ = ΦᵀΦ`, `M[S] = Φᵀ S Φ`, `Π = Φ Σ₀⁻¹ Φᵀ`): if `∂_aΣ = M[S_a]`, then `I_{n,ab} = ½ tr(Π S_a Π S_b)`.
* `hasDerivAt_covariance_entry`: the dominated-convergence step `∂_a Σ_{kl} = ∫ c_{kl} ∂_a f_p = M[S_a]_{kl}`: for a
  bounded measurable weight `c` (`c = cos⟨t_k - t_l, ·⟩`, the real part of `e^{i⟨t_k-t_l,·⟩}`, as `f_p` is even) and a
  family of densities differentiable in the parameter with an integrable dominating function of the derivative,
  `t ↦ ∫ c f_t` is differentiable with derivative `∫ c ∂_t f`.
-/

open MeasureTheory ProbabilityTheory Matrix

namespace AsymptoticStats

variable {n : ℕ}

/-- **Gaussian Fisher information** for covariance curves through `Σ₀`. -/
theorem gaussian_fisher_trace {Sa Sb : ℝ → Matrix (Fin n) (Fin n) ℝ} {S₀ Da Db : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosDef) (ha0 : Sa 0 = S₀) (hb0 : Sb 0 = S₀) (hDa : HasDerivAt Sa Da 0) (hDb : HasDerivAt Sb Db 0)
    (hDaT : Daᵀ = Da) (hDbT : Dbᵀ = Db) :
    ∫ y, deriv (fun t => Real.log (GaussianLean.Density.mvGaussianPDFReal (Sa t) y)) 0 *
        deriv (fun t => Real.log (GaussianLean.Density.mvGaussianPDFReal (Sb t) y)) 0 ∂multivariateGaussian 0 S₀ =
      (1 / 2) * (S₀⁻¹ * Da * S₀⁻¹ * Db).trace := by
  have hpa : (Sa 0).PosDef := ha0 ▸ hS₀
  have hpb : (Sb 0).PosDef := hb0 ▸ hS₀
  have hu : IsUnit S₀.det := isUnit_iff_ne_zero.2 hS₀.det_pos.ne'
  have hT : S₀ᵀ = S₀ := by
    have := hS₀.isHermitian; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hTi : (S₀⁻¹)ᵀ = S₀⁻¹ := by rw [transpose_nonsing_inv, hT]
  set Aa := S₀⁻¹ * Da * S₀⁻¹
  set Ab := S₀⁻¹ * Db * S₀⁻¹
  have hAa : Aaᵀ = Aa := by simp only [Aa, transpose_mul, hTi, hDaT, Matrix.mul_assoc]
  have hAb : Abᵀ = Ab := by simp only [Ab, transpose_mul, hTi, hDbT, Matrix.mul_assoc]
  have htra : (Aa * S₀).trace = (S₀⁻¹ * Da).trace := by
    simp only [Aa, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have htrb : (Ab * S₀).trace = (S₀⁻¹ * Db).trace := by
    simp only [Ab, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have hscore : ∀ y : EuclideanSpace ℝ (Fin n),
      deriv (fun t => Real.log (GaussianLean.Density.mvGaussianPDFReal (Sa t) y)) 0 *
        deriv (fun t => Real.log (GaussianLean.Density.mvGaussianPDFReal (Sb t) y)) 0 =
      (GaussianLean.quadForm Aa y - (Aa * S₀).trace) * (GaussianLean.quadForm Ab y - (Ab * S₀).trace) / 4 := by
    intro y
    rw [(GaussianLean.Density.hasDerivAt_log_mvGaussianPDFReal hDa hpa y).deriv,
      (GaussianLean.Density.hasDerivAt_log_mvGaussianPDFReal hDb hpb y).deriv, ha0, hb0, htra, htrb]
    simp only [GaussianLean.quadForm, Aa, Ab]
    ring
  simp_rw [hscore]
  rw [integral_div, integral_quadForm_mul S₀ Aa Ab hS₀.posSemidef hAa hAb]
  have e : (Aa * S₀ * Ab * S₀).trace = (S₀⁻¹ * Da * S₀⁻¹ * Db).trace := by
    simp only [Aa, Ab, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [e]; ring

/-- **`lem:tr-rep`(b), eq. `infotrace`** (finite-dimensional form): with `Σ₀ = ΦᵀΦ` positive definite and covariance
curves `Σ_a(t)` through `Σ₀` with `∂_aΣ = M[S_a] = Φᵀ S_a Φ` (`S_a` symmetric multiplication operators), the Fisher
information is `I_{n,ab} = ½ tr(Π S_a Π S_b)`, `Π = Φ Σ₀⁻¹ Φᵀ`. -/
theorem tr_rep_b {N : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (hS₀ : (Φᵀ * Φ).PosDef)
    {Sa Sb : ℝ → Matrix (Fin n) (Fin n) ℝ} {Ga Gb : Matrix (Fin N) (Fin N) ℝ} (hGa : Gaᵀ = Ga) (hGb : Gbᵀ = Gb)
    (ha0 : Sa 0 = Φᵀ * Φ) (hb0 : Sb 0 = Φᵀ * Φ) (hDa : HasDerivAt Sa (Φᵀ * Ga * Φ) 0)
    (hDb : HasDerivAt Sb (Φᵀ * Gb * Φ) 0) :
    ∫ y, deriv (fun t => Real.log (GaussianLean.Density.mvGaussianPDFReal (Sa t) y)) 0 *
        deriv (fun t => Real.log (GaussianLean.Density.mvGaussianPDFReal (Sb t) y)) 0 ∂multivariateGaussian 0 (Φᵀ * Φ) =
      (1 / 2) * ((Φ * (Φᵀ * Φ)⁻¹ * Φᵀ) * Ga * (Φ * (Φᵀ * Φ)⁻¹ * Φᵀ) * Gb).trace := by
  have hsa : (Φᵀ * Ga * Φ)ᵀ = Φᵀ * Ga * Φ := by simp [transpose_mul, hGa, Matrix.mul_assoc]
  have hsb : (Φᵀ * Gb * Φ)ᵀ = Φᵀ * Gb * Φ := by simp [transpose_mul, hGb, Matrix.mul_assoc]
  rw [gaussian_fisher_trace hS₀ ha0 hb0 hDa hDb hsa hsb, GaussianLean.trace_rep]
  congr 1
  set P := Φ * (Φᵀ * Φ)⁻¹ * Φᵀ
  calc (Ga * P * Gb * P).trace = (P * (Ga * P * Gb)).trace := by
        rw [Matrix.trace_mul_comm]
    _ = (P * Ga * P * Gb).trace := by simp only [Matrix.mul_assoc]

/-- **Dominated convergence for the covariance entries** (proof of `lem:tr-rep`(b)): let `c` be measurable with
`|c| ≤ 1`, `f t` integrable for `t` near `0`, `t ↦ f t ω` differentiable on `(-ε, ε)` with derivative `f' t ω` dominated
by an integrable `F`. Then `t ↦ ∫ c f_t` has derivative `∫ c f'_0` at `0`. With `f_t = f_{p + t e_a}`,
`f'_0 = ∂_a f_p = s_a f₀` and `c = cos⟨t_k - t_l, ·⟩` this is `∂_a Σ_{kl} = M[S_a]_{kl}`. -/
theorem hasDerivAt_covariance_entry {X : Type*} [MeasurableSpace X] {μ : Measure X} {c F : X → ℝ}
    {f f' : ℝ → X → ℝ} {ε : ℝ} (hε : 0 < ε) (hc : Measurable c) (hc1 : ∀ x, |c x| ≤ 1)
    (hfm : ∀ t, AEStronglyMeasurable (f t) μ) (hf0 : Integrable (f 0) μ) (hf'm : AEStronglyMeasurable (f' 0) μ)
    (hF : Integrable F μ) (hbound : ∀ x, ∀ t ∈ Metric.ball (0 : ℝ) ε, |f' t x| ≤ F x)
    (hdiff : ∀ x, ∀ t ∈ Metric.ball (0 : ℝ) ε, HasDerivAt (fun s => f s x) (f' t x) t) :
    HasDerivAt (fun t => ∫ x, c x * f t x ∂μ) (∫ x, c x * f' 0 x ∂μ) 0 := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun t x => c x * f t x)
    (F' := fun t x => c x * f' t x) (x₀ := 0) (bound := F) (Metric.ball_mem_nhds 0 hε)
    (Filter.Eventually.of_forall fun t => hc.aestronglyMeasurable.mul (hfm t))
    (hf0.bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hc1 x))
    (hc.aestronglyMeasurable.mul hf'm)
    (Filter.Eventually.of_forall fun x t ht => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |c x| * |f' t x| ≤ 1 * F x := mul_le_mul (hc1 x) (hbound x t ht) (abs_nonneg _) zero_le_one
        _ = F x := one_mul _)
    hF (Filter.Eventually.of_forall fun x t ht => (hdiff x t ht).const_mul (c x))
  exact h.2

end AsymptoticStats
