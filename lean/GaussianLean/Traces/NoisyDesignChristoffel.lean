import GaussianLean.Traces.NoisyDesign
import GaussianLean.Traces.GramChristoffel

/-!
# The noisy design density for arbitrary (possibly repeated) locations

For `n` locations `x_j` in `ℝ^d` (`Freq d`), **not necessarily distinct**, a spectral density `f ≥ 0` (even,
integrable) and noise of variance `σ² > 0`, `Σ₀ = Σ_f + σ²I` is positive definite, and the noisy design density
`k^ε_Tf = f · e*Σ₀⁻¹e` (`gramDensEps`) satisfies:

* `gramDensEps_le_christDens`: `k^ε_Tf ≤ k_{T'}f = christDens f T'`, `T'` the **set of distinct locations**
  (the extremal characterization: the polynomial with coefficients `(Σ₀⁻¹c - iΣ₀⁻¹s)/√Q` at `x_j`, coefficients at a
  repeated location added, has `‖p‖²_f = λ²(αᵀΣ_fα + βᵀΣ_fβ) ≤ λ²(αᵀΣ₀α + βᵀΣ₀β) = 1` and `|p(ω)|² = Q`);
* `integral_gramDensEps`, `lintegral_gramDensEps`: `μ^ε_T(ℝ^d) = ∫k^ε_Tf = tr(Σ_fΣ₀⁻¹)`.

These remove the injectivity hypothesis of `gramDens_le_christDens` in the noisy case (`lem:nlmass`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Matrix Complex Finset
open scoped RealInnerProductSpace ENNReal ComplexConjugate

variable {d n : ℕ}

/-- **`k^ε_Tf ≤ k_{T'}f`** for any `n` locations (repeated ones allowed), `T'` the set of distinct locations
(`christDens_ge_of_dominating` with `Σ₀ = Σ_f + σ²I`). -/
theorem gramDensEps_le_christDens [DecidableEq (Freq d)] (x : Fin n → Freq d) {f : Freq d → ℝ}
    (hf : Integrable f) (hf0 : ∀ ω, 0 ≤ f ω) (hfe : ∀ ω, f (-ω) = f ω) {σ2 : ℝ} (hσ : 0 < σ2) (ω : Freq d) :
    ENNReal.ofReal (gramDensEps volume x f σ2 ω) ≤ Christoffel.christDens f (Finset.univ.image x) ω := by
  refine christDens_ge_of_dominating x hf hf0 hfe (posDef_add_noise (specCov_posSemidef (μ := volume) x hf0 hf) hσ)
    (fun v => ?_) ω
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  nlinarith

/-- **`μ^ε_T(ℝ^d) = n - σ²tr(Σ₀⁻¹)`** (`gd-lem:bessel`(a)): `Σ₀ = Σ_f + σ²I` invertible gives
`tr(Σ_fΣ₀⁻¹) = n - σ²tr(Σ₀⁻¹)`. -/
theorem trace_mul_inv_eq_sub_noise (Sf S0 : Matrix (Fin n) (Fin n) ℝ) (σ2 : ℝ) (hS : S0 = Sf + σ2 • 1)
    (hdet : IsUnit S0.det) : (Sf * S0⁻¹).trace = n - σ2 * (S0⁻¹).trace := by
  have hSf : Sf = S0 - σ2 • 1 := by rw [hS]; abel
  rw [hSf, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V}

/-- **Mass of the noisy spectral measure**: `∫ k^ε_Tf dμ = tr(Σ_fΣ₀⁻¹)`, `Σ₀ = Σ_f + σ²I` (any locations). -/
theorem integral_gramDensEps {m : ℕ} (x : Fin m → V) {f : V → ℝ} (hf : Integrable f μ) (σ2 : ℝ) :
    ∫ ω, gramDensEps μ x f σ2 ω ∂μ =
      (specCov μ x f * (specCov μ x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹).trace := by
  set A := (specCov μ x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ with hA
  have h := integral_sum_cos (μ := μ) x (fun j k => A j k) hf
  have e : (fun ω => gramDensEps μ x f σ2 ω) =
      fun ω => (∑ j, ∑ k, A j k * Real.cos ⟪ω, x j - x k⟫) * f ω := by
    funext ω; simp only [gramDensEps, hA]; ring
  rw [e, h, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [specCov_comm x _ j k]

/-- `μ^ε_T(ℝ^d) = ∫⁻ k^ε_Tf = tr(Σ_fΣ₀⁻¹)` for `f ≥ 0` integrable and `σ² > 0` (any locations). -/
theorem lintegral_gramDensEps {m : ℕ} (x : Fin m → V) {f : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f μ)
    (hfm : Measurable f) {σ2 : ℝ} (hσ : 0 < σ2) :
    ∫⁻ ω, ENNReal.ofReal (gramDensEps μ x f σ2 ω) ∂μ =
      ENNReal.ofReal (specCov μ x f * (specCov μ x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹).trace := by
  have hk0 := gramDensEps_nonneg (μ := μ) x hf0 hf hσ
  have hint : Integrable (gramDensEps μ x f σ2) μ := by
    refine Integrable.mono' ((hf.const_mul (m : ℝ)).div_const σ2)
      (measurable_gramDensEps x hfm σ2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hk0 ω)]
    exact gramDensEps_le_noise x hf0 hf hσ ω
  rw [← integral_gramDensEps x hf σ2, ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hk0)]

end GaussianLean
