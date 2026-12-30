import GaussianLean.Traces.CsBasisGramDens
import GaussianLean.Matrices.Whitening

/-!
# Comparing Christoffel weights of two spectral densities

For the whitened cosine/sine bases of two spectral densities `f₀, f₁ > 0` on the same design, with
`c f₀ ≤ f₁ ≤ C f₀`, the Christoffel weights compare pointwise: `Π₁(p) ≤ (C/c) Π₀(p)` (`chrW_csBasis_le_ratio`),
hence `k_T f₁ ≤ (C/c) k_T f₀` for the design densities (`gramDens_le_ratio`).

Proof: `∑cᵢφ¹ᵢ = (f₁/f₀)^{1/2}∑c'ᵢφ⁰ᵢ` with `B₀ᵀc' = B₁ᵀc`; Cauchy–Schwarz at `p` and
`|c'|² = ‖∑c'ᵢφ⁰ᵢ‖² ≤ c⁻¹‖∑cᵢφ¹ᵢ‖² = c⁻¹|c|²`.
-/

namespace GaussianLean.L2CosSin

open MeasureTheory Matrix GaussianLean.L2Compression

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {N : ℕ} {μ : Measure V}

omit [MeasurableSpace V] [BorelSpace V] in
lemma lin_csBasis_eq (w : V → ℝ) (x : Fin N → V) (B : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ)
    (p : V × Fin 2) : lin (csBasis w x B) c p = ∑ s, (Bᵀ *ᵥ c) s * csWave w (x s) p := by
  simp only [lin, csBasis, mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring

omit [MeasurableSpace V] [BorelSpace V] in
lemma csWave_ratio {f₀ f₁ : V → ℝ} (hf₀ : ∀ ω, 0 < f₀ ω) (hf₁ : ∀ ω, 0 ≤ f₁ ω) (y : V) (p : V × Fin 2) :
    csWave f₁ y p = Real.sqrt (f₁ p.1 / f₀ p.1) * csWave f₀ y p := by
  simp only [csWave]
  rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg (hf₁ _) (hf₀ _).le), div_mul_cancel₀ _ (hf₀ _).ne']

/-- **Christoffel weights under a density ratio**: `c f₀ ≤ f₁ ≤ C f₀` gives `Π₁ ≤ (C/c)Π₀` pointwise. -/
theorem chrW_csBasis_le_ratio {f₀ f₁ : V → ℝ} (hf₀ : ∀ ω, 0 < f₀ ω) (hf₁ : ∀ ω, 0 < f₁ ω)
    (hm₀ : Measurable f₀) (hm₁ : Measurable f₁) (hi₀ : Integrable f₀ μ) (hi₁ : Integrable f₁ μ) (x : Fin N → V)
    (B₀ B₁ : Matrix (Fin N) (Fin N) ℝ) (hB₀ : B₀ * specCov μ x f₀ * B₀ᵀ = 1) (hB₁ : B₁ * specCov μ x f₁ * B₁ᵀ = 1)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hlo : ∀ ω, c * f₀ ω ≤ f₁ ω) (hhi : ∀ ω, f₁ ω ≤ C * f₀ ω)
    (p : V × Fin 2) : chrW (csBasis f₁ x B₁) p ≤ C / c * chrW (csBasis f₀ x B₀) p := by
  have hO₀ := l2Ortho_csBasis (fun ω => (hf₀ ω).le) hm₀ hi₀ x B₀ hB₀
  have hO₁ := l2Ortho_csBasis (fun ω => (hf₁ ω).le) hm₁ hi₁ x B₁ hB₁
  have hu : IsUnit B₀ᵀ.det := by rw [det_transpose]; exact isUnit_det_of_whiten hB₀
  refine chrW_le_of_unit _ p fun v hv => ?_
  set v' := (B₀ᵀ)⁻¹ *ᵥ (B₁ᵀ *ᵥ v)
  have hv' : B₀ᵀ *ᵥ v' = B₁ᵀ *ᵥ v := by
    simp only [v', mulVec_mulVec]
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
  have hlin : ∀ p, lin (csBasis f₁ x B₁) v p = Real.sqrt (f₁ p.1 / f₀ p.1) * lin (csBasis f₀ x B₀) v' p := by
    intro p
    rw [lin_csBasis_eq, lin_csBasis_eq, hv', Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [csWave_ratio hf₀ (fun ω => (hf₁ ω).le)]; ring
  have hsq : ∀ p, lin (csBasis f₁ x B₁) v p ^ 2 = f₁ p.1 / f₀ p.1 * lin (csBasis f₀ x B₀) v' p ^ 2 := by
    intro p; rw [hlin, mul_pow, Real.sq_sqrt (div_nonneg (hf₁ _).le (hf₀ _).le)]
  have hnorm : ∑ i, v' i ^ 2 ≤ 1 / c := by
    rw [← integral_lin_sq hO₀ v']
    have hi : Integrable (fun p => lin (csBasis f₁ x B₁) v p ^ 2) (csMeas μ) := (memLp_lin hO₁ v).integrable_sq
    calc ∫ p, lin (csBasis f₀ x B₀) v' p ^ 2 ∂csMeas μ
        ≤ ∫ p, 1 / c * lin (csBasis f₁ x B₁) v p ^ 2 ∂csMeas μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) (hi.const_mul _)
            (ae_of_all _ fun p => ?_)
          have h1 := hsq p
          have hp0 := hf₀ p.1
          have hp1 := hf₁ p.1
          have hL := sq_nonneg (lin (csBasis f₀ x B₀) v' p)
          show lin (csBasis f₀ x B₀) v' p ^ 2 ≤ 1 / c * lin (csBasis f₁ x B₁) v p ^ 2
          rw [h1, ← mul_assoc]
          refine le_mul_of_one_le_left hL ?_
          rw [div_mul_div_comm, one_mul, le_div_iff₀ (mul_pos hc hp0), one_mul]
          exact hlo p.1
      _ = 1 / c * ∑ i, v i ^ 2 := by rw [integral_const_mul, integral_lin_sq hO₁]
      _ ≤ 1 / c := mul_le_of_le_one_right (by positivity) hv
  have hr : f₁ p.1 / f₀ p.1 ≤ C := by rw [div_le_iff₀ (hf₀ _)]; exact hhi p.1
  calc lin (csBasis f₁ x B₁) v p ^ 2 = f₁ p.1 / f₀ p.1 * lin (csBasis f₀ x B₀) v' p ^ 2 := hsq p
    _ ≤ C * ((∑ i, v' i ^ 2) * chrW (csBasis f₀ x B₀) p) :=
        mul_le_mul hr (lin_sq_le _ _ _) (sq_nonneg _) hC
    _ ≤ C * (1 / c * chrW (csBasis f₀ x B₀) p) := by
        gcongr; exact chrW_nonneg _ _
    _ = C / c * chrW (csBasis f₀ x B₀) p := by ring

/-- **Design densities under a density ratio**: `c f₀ ≤ f₁ ≤ C f₀` gives `k_T f₁ ≤ (C/c) k_T f₀`. -/
theorem gramDens_le_ratio {f₀ f₁ : V → ℝ} (hf₀ : ∀ ω, 0 < f₀ ω) (hf₁ : ∀ ω, 0 < f₁ ω)
    (hm₀ : Measurable f₀) (hm₁ : Measurable f₁) (hi₀ : Integrable f₀ μ) (hi₁ : Integrable f₁ μ) (x : Fin N → V)
    (W₀ W₁ : Matrix (Fin N) (Fin N) ℝ) (hu₀ : IsUnit W₀.det) (hu₁ : IsUnit W₁.det)
    (hW₀ : W₀ * W₀ᵀ = specCov μ x f₀) (hW₁ : W₁ * W₁ᵀ = specCov μ x f₁)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hlo : ∀ ω, c * f₀ ω ≤ f₁ ω) (hhi : ∀ ω, f₁ ω ≤ C * f₀ ω) (ω : V) :
    gramDens μ x f₁ ω ≤ C / c * gramDens μ x f₀ ω := by
  have hinv : ∀ W : Matrix (Fin N) (Fin N) ℝ, IsUnit W.det → W⁻¹ * (W * Wᵀ) * (W⁻¹)ᵀ = 1 := fun W hu => by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
  have hB₀ := hinv W₀ hu₀; rw [hW₀] at hB₀
  have hB₁ := hinv W₁ hu₁; rw [hW₁] at hB₁
  rw [← chrW_csBasis_add_eq_gramDens (fun ω => (hf₁ ω).le) x W₁ hW₁,
    ← chrW_csBasis_add_eq_gramDens (fun ω => (hf₀ ω).le) x W₀ hW₀, mul_add]
  exact add_le_add
    (chrW_csBasis_le_ratio hf₀ hf₁ hm₀ hm₁ hi₀ hi₁ x _ _ hB₀ hB₁ hc hC hlo hhi _)
    (chrW_csBasis_le_ratio hf₀ hf₁ hm₀ hm₁ hi₀ hi₁ x _ _ hB₀ hB₁ hc hC hlo hhi _)

end GaussianLean.L2CosSin
