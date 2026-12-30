import GaussianLean.Traces.GramBessel

/-!
# Linearity of spectral covariance matrices and the chain rule for the Gaussian information

* `specCov_finsetSum`: `specCov x (∑ cᵢwᵢ) = ∑ cᵢ specCov x wᵢ` for integrable weights `wᵢ`;
* `trace_info_finsetSum`: if `Σ'_a = ∑_k A_{ka}R_k`, then `½tr(Σ⁻¹Σ'_aΣ⁻¹Σ'_b) = (AᵀIA)_{ab}`,
  `I_{kl} = ½tr(Σ⁻¹R_kΣ⁻¹R_l)` (the Gaussian information under a linear change of coordinates).
-/

noncomputable section

set_option autoImplicit false

namespace GaussianLean

open Matrix MeasureTheory
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V}

lemma specCov_finsetSum {ι : Type*} (s : Finset ι) {n : ℕ} (x : Fin n → V) (c : ι → ℝ) (w : ι → V → ℝ)
    (hw : ∀ i ∈ s, Integrable (w i) μ) :
    specCov μ x (fun ω => ∑ i ∈ s, c i * w i ω) = ∑ i ∈ s, c i • specCov μ x (w i) := by
  ext j k
  simp only [specCov, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]; congr 1; funext ω; ring
  · intro i hi
    have hc : Continuous fun ω : V => Real.cos ⟪ω, x j - x k⟫_ℝ :=
      Real.continuous_cos.comp (continuous_id.inner continuous_const)
    have := ((hw i hi).bdd_mul (c := 1) hc.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).const_mul (c i)
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only; ring

/-- **Chain rule for the Gaussian information**: if `Σ'_a = ∑_k A_{ka}R_k` then
`½tr(Σ⁻¹Σ'_aΣ⁻¹Σ'_b) = (AᵀIA)_{ab}`, `I_{kl} = ½tr(Σ⁻¹R_kΣ⁻¹R_l)`. -/
lemma trace_info_finsetSum {ι κ m : Type*} [Fintype ι] [Fintype κ] [Fintype m] (S : Matrix m m ℝ)
    (R : κ → Matrix m m ℝ) (A : Matrix κ ι ℝ) (D : ι → Matrix m m ℝ) (hD : ∀ a, D a = ∑ k, A k a • R k)
    (a b : ι) :
    (S * D a * S * D b).trace / 2 =
      (Aᵀ * (Matrix.of fun k l => (S * R k * S * R l).trace / 2) * A) a b := by
  rw [hD, hD]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sum, trace_smul,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end GaussianLean
