import GaussianLean.Densities.GaussianAffinity
import GaussianLean.Densities.LoewnerBrackets
import GaussianLean.Elementary.LogCoshBounds

/-!
# `gaussDens` as the density of `multivariateGaussian`; affinity bounds

Moved from `MLEJets.FarDensity` (general part):
* `gaussDens_eq_mvGaussianPDFReal`, `withDensity_gaussDens`: the formula `gaussDens` of `Densities/LoewnerBrackets.lean`
  is the Lebesgue density of `multivariateGaussian 0 S` (transported to `Fin n → ℝ`);
* `lintegral_sqrt_gaussDens_eq`, `lintegral_sqrt_gaussDens_le`: the Hellinger affinity of `gaussDens` densities, and its
  bound by the closed-form affinity of the laws of any statistic `W Y` (`W` with independent rows);
* `affinityDet_le_exp_Phi`: the affinity of `N(0,A₁)`, `N(0,A₂)` is `exp(-½ ∑ ζ(log μᵢ)) ≤ exp(-½ ∑ min{ζ(log μᵢ),1})`.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Matrix Real WithLp Finset GaussianLean.Density
open scoped ENNReal

variable {n : ℕ}

/-! ### `gaussDens` is the density of `multivariateGaussian` -/

lemma gaussDens_eq_mvGaussianPDFReal (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    gaussDens S x = mvGaussianPDFReal S (toLp 2 x) := by
  simp [gaussDens, mvGaussianPDFReal]

/-- **`gaussDens` is the Lebesgue density of `N(0,S)`**: `volume.withDensity (gaussDens S)` is the law of the
coordinates of `multivariateGaussian 0 S`. -/
theorem withDensity_gaussDens {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    volume.withDensity (fun x => ENNReal.ofReal (gaussDens S x)) =
      (multivariateGaussian 0 S).map (ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) := by
  rw [multivariateGaussian_eq_withDensity hS]
  ext s hs
  have hmo : Measurable (ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) := by fun_prop
  rw [Measure.map_apply hmo hs, withDensity_apply _ hs, withDensity_apply _ (hmo hs)]
  have := (PiLp.volume_preserving_toLp (Fin n)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding (mvGaussianPDF S) (ofLp ⁻¹' s)
  rw [← this]
  simp only [Set.preimage_preimage, Set.preimage_id', mvGaussianPDF,
    gaussDens_eq_mvGaussianPDFReal]

/-- Transport of the affinity of `gaussDens` densities to `EuclideanSpace`. -/
lemma lintegral_sqrt_gaussDens_eq (S₀ S₁ : Matrix (Fin n) (Fin n) ℝ) :
    ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens S₁ x)) ^ (1 / 2 : ℝ) =
      ∫⁻ y, (mvGaussianPDF S₀ y * mvGaussianPDF S₁ y) ^ (1 / 2 : ℝ) := by
  simp_rw [gaussDens_eq_mvGaussianPDFReal]
  exact (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp
    (f := fun y => (mvGaussianPDF S₀ y * mvGaussianPDF S₁ y) ^ (1 / 2 : ℝ)) (by fun_prop)

/-- The affinity of `N(0,S₀)`, `N(0,S₁)` is at most the closed-form affinity of the laws of `W Y`. -/
theorem lintegral_sqrt_gaussDens_le {m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (W : Matrix (Fin m) (Fin n) ℝ) (hW : Function.Injective W.vecMul) :
    ∫⁻ x, (ENNReal.ofReal (gaussDens S₀ x) * ENNReal.ofReal (gaussDens S₁ x)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (affinityDet (W * S₀ * Wᵀ) (W * S₁ * Wᵀ)) := by
  rw [lintegral_sqrt_gaussDens_eq, ← lintegral_sqrt_mvGaussianPDF (posDef_mul_mul_transpose hS₀ hW)
    (posDef_mul_mul_transpose hS₁ hW)]
  exact lintegral_sqrt_mvGaussianPDF_le_map hS₀ hS₁ W hW

/-! ### `lem:far-affinity`: `-log 𝒜 ≥ Φ` -/

/-- **`lem:far-affinity`, measure part.** For positive definite `A₁, A₂` with generalized eigenvalues `μ` (`B A₁ Bᵀ = I`,
`B A₂ Bᵀ = diag μ`), the Hellinger affinity of `N(0,A₁)`, `N(0,A₂)` is `exp(-½ ∑ ζ(log μᵢ)) ≤ exp(-Φ(A₁,A₂))`,
`Φ = ½ ∑ min{ζ(log μᵢ), 1}`. -/
theorem affinityDet_le_exp_Phi {m : ℕ} (A₁ A₂ B : Matrix (Fin m) (Fin m) ℝ) (h₁ : A₁.PosDef) (h₂ : A₂.PosDef)
    (mu : Fin m → ℝ) (hmu : ∀ i, 0 < mu i) (hB₁ : B * A₁ * Bᵀ = 1) (hB₂ : B * A₂ * Bᵀ = diagonal mu) :
    affinityDet A₁ A₂ ≤ exp (-((1 / 2) * ∑ i, min (zeta (Real.log (mu i))) 1)) := by
  rw [(affinityDet_eq_eigen A₁ A₂ B h₁ h₂ mu hmu hB₁ hB₂).2]
  refine exp_le_exp.2 ?_
  have : ∑ i, min (zeta (Real.log (mu i))) 1 ≤ ∑ i, zeta (Real.log (mu i)) :=
    Finset.sum_le_sum fun i _ => min_le_left _ _
  linarith

end GaussianLean
