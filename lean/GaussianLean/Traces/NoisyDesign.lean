import GaussianLean.Traces.GramBessel
import GaussianLean.Traces.InverseBlocks

/-!
# The design density with measurement error (`eq:tr-noisyk` of the MLE-jets paper)

With noise of variance `σ² > 0`, the spectral measure of the design is `μ^ε = k^ε_T f dω`,
`k^ε_T(ω) = e(ω)*(Σ_f + σ²I)⁻¹e(ω)`, `e(ω) = (e^{i⟨ω,x_j⟩})_j` (`gramDensEps`; `gramDens` is the case `σ² = 0`).

* `sum_inv_cos_eq`: `∑_{jk}A_{jk}cos⟨ω,x_j-x_k⟩ = cᵀAc + sᵀAs`, `c_j = cos⟨ω,x_j⟩`, `s_j = sin⟨ω,x_j⟩`;
* `gramDensEps_le_gramDens`: `k^ε_Tf ≤ k_Tf` (dropping the noise term of the constraint; Loewner antitonicity);
* `gramDensEps_le_noise`: `k^ε_Tf ≤ nf/σ²` (dropping the signal term);
* `gramDensEps_nonneg`, `measurable_gramDensEps`.
-/

namespace GaussianLean

open MeasureTheory Matrix
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V}

/-- The design density with measurement error: `k^ε_T f = f · e*(Σ_f + σ²I)⁻¹e`. -/
noncomputable def gramDensEps {n : ℕ} (μ : Measure V) (x : Fin n → V) (f : V → ℝ) (σ2 : ℝ) (ω : V) : ℝ :=
  f ω * ∑ j, ∑ k, (specCov μ x f + σ2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ j k * Real.cos ⟪ω, x j - x k⟫_ℝ

/-- `∑_{jk}A_{jk}cos⟨ω,x_j-x_k⟩ = cᵀAc + sᵀAs`. -/
lemma sum_inv_cos_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → V) (ω : V) :
    ∑ j, ∑ k, A j k * Real.cos ⟪ω, x j - x k⟫_ℝ =
      (fun j => Real.cos ⟪ω, x j⟫_ℝ) ⬝ᵥ (A *ᵥ fun j => Real.cos ⟪ω, x j⟫_ℝ) +
        (fun j => Real.sin ⟪ω, x j⟫_ℝ) ⬝ᵥ (A *ᵥ fun j => Real.sin ⟪ω, x j⟫_ℝ) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [inner_sub_right, Real.cos_sub]; ring

lemma sum_cos_sq_add_sin_sq {n : ℕ} (x : Fin n → V) (ω : V) :
    (fun j => Real.cos ⟪ω, x j⟫_ℝ) ⬝ᵥ (fun j => Real.cos ⟪ω, x j⟫_ℝ) +
      (fun j => Real.sin ⟪ω, x j⟫_ℝ) ⬝ᵥ (fun j => Real.sin ⟪ω, x j⟫_ℝ) = n := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  simp [← sq, Real.cos_sq_add_sin_sq]

/-- `vᵀ(Σ + σ²I)⁻¹v ≤ vᵀΣ⁻¹v` for `Σ ≻ 0`, `σ² ≥ 0`. -/
lemma quad_inv_add_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (v : Fin n → ℝ) : v ⬝ᵥ ((S + σ2 • 1)⁻¹ *ᵥ v) ≤ v ⬝ᵥ (S⁻¹ *ᵥ v) := by
  have hle : ((S + σ2 • 1) - S).PosSemidef := by
    simp only [add_sub_cancel_left]
    exact (PosSemidef.one).smul hσ
  have h := (posSemidef_iff_dotProduct_mulVec.1 (posSemidef_inv_sub_inv hS hle)).2 v
  simp only [star_trivial, sub_mulVec, dotProduct_sub] at h
  linarith

/-- `vᵀ(Σ + σ²I)⁻¹v ≤ |v|²/σ²` for `Σ ⪰ 0`, `σ² > 0`. -/
lemma quad_inv_add_le_noise {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {σ2 : ℝ} (hσ : 0 < σ2)
    (v : Fin n → ℝ) : v ⬝ᵥ ((S + σ2 • 1)⁻¹ *ᵥ v) ≤ (v ⬝ᵥ v) / σ2 := by
  have hD : (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := PosDef.one.smul hσ
  have hle : ((S + σ2 • 1) - σ2 • 1).PosSemidef := by simpa using hS
  have h := (posSemidef_iff_dotProduct_mulVec.1 (posSemidef_inv_sub_inv hD hle)).2 v
  simp only [star_trivial, sub_mulVec, dotProduct_sub] at h
  have hinv : (σ2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = σ2⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hσ.ne', one_mul, one_smul]
  rw [hinv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h
  rw [div_eq_inv_mul]
  linarith

lemma posDef_add_noise {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {σ2 : ℝ} (hσ : 0 < σ2) :
    (S + σ2 • 1).PosDef := by
  simpa [add_comm] using (PosDef.one.smul hσ).add_posSemidef hS

/-- **`k^ε_Tf ≤ k_Tf`** for `Σ_f ≻ 0`, `σ² ≥ 0`, `f ≥ 0`. -/
theorem gramDensEps_le_gramDens {n : ℕ} (x : Fin n → V) {f : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω)
    (hS : (specCov μ x f).PosDef) {σ2 : ℝ} (hσ : 0 ≤ σ2) (ω : V) :
    gramDensEps μ x f σ2 ω ≤ gramDens μ x f ω := by
  unfold gramDensEps gramDens
  rw [sum_inv_cos_eq, sum_inv_cos_eq]
  refine mul_le_mul_of_nonneg_left ?_ (hf0 ω)
  exact add_le_add (quad_inv_add_le hS hσ _) (quad_inv_add_le hS hσ _)

/-- **`k^ε_Tf ≤ nf/σ²`** for `σ² > 0`, `f ≥ 0` integrable. -/
theorem gramDensEps_le_noise {n : ℕ} (x : Fin n → V) {f : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f μ)
    {σ2 : ℝ} (hσ : 0 < σ2) (ω : V) : gramDensEps μ x f σ2 ω ≤ n * f ω / σ2 := by
  have hS := specCov_posSemidef (μ := μ) x hf0 hf
  unfold gramDensEps
  rw [sum_inv_cos_eq]
  have h1 := quad_inv_add_le_noise hS hσ (fun j => Real.cos ⟪ω, x j⟫_ℝ)
  have h2 := quad_inv_add_le_noise hS hσ (fun j => Real.sin ⟪ω, x j⟫_ℝ)
  have h3 := sum_cos_sq_add_sin_sq x ω
  have h4 : (fun j => Real.cos ⟪ω, x j⟫_ℝ) ⬝ᵥ (fun j => Real.cos ⟪ω, x j⟫_ℝ) / σ2 +
      (fun j => Real.sin ⟪ω, x j⟫_ℝ) ⬝ᵥ (fun j => Real.sin ⟪ω, x j⟫_ℝ) / σ2 = n / σ2 := by
    rw [← add_div, h3]
  calc f ω * _ ≤ f ω * (n / σ2) := mul_le_mul_of_nonneg_left (by linarith) (hf0 ω)
    _ = n * f ω / σ2 := by ring

theorem gramDensEps_nonneg {n : ℕ} (x : Fin n → V) {f : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f μ)
    {σ2 : ℝ} (hσ : 0 < σ2) (ω : V) : 0 ≤ gramDensEps μ x f σ2 ω := by
  have hP := (posDef_add_noise (specCov_posSemidef (μ := μ) x hf0 hf) hσ).inv.posSemidef
  unfold gramDensEps
  rw [sum_inv_cos_eq]
  have h1 := (posSemidef_iff_dotProduct_mulVec.1 hP).2 (fun j => Real.cos ⟪ω, x j⟫_ℝ)
  have h2 := (posSemidef_iff_dotProduct_mulVec.1 hP).2 (fun j => Real.sin ⟪ω, x j⟫_ℝ)
  simp only [star_trivial] at h1 h2
  exact mul_nonneg (hf0 ω) (by linarith)

lemma measurable_gramDensEps {n : ℕ} (x : Fin n → V) {f : V → ℝ} (hfm : Measurable f) (σ2 : ℝ) :
    Measurable (gramDensEps μ x f σ2) :=
  hfm.mul (Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (continuous_cos_inner _).measurable)

end GaussianLean
