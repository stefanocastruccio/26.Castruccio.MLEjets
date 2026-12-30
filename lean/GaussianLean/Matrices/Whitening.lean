import GaussianLean.Densities.Likelihood

/-!
# Whitening matrices

For a positive definite real matrix `S`, the inverse symmetric square root `S^{-1/2} = invSqrt S = (CFC.sqrt S)⁻¹`
whitens `S`: `S^{-1/2} S S^{-1/2} = I` (`invSqrt_whiten`). For any whitening matrix `B` (`B S Bᵀ = I`):
`B` is invertible (`isUnit_det_of_whiten`), `S⁻¹ = BᵀB` (`inv_eq_of_whiten`), `B S' Bᵀ` is positive definite with `S'`
(`posDef_congr`, for any invertible `B`), and traces and Gaussian log-likelihood ratios transform accordingly
(`trace_whiten`, `trace_whiten₂`, `log_ratio_whiten`).

Split from the MLE-jets file `MLEJets.Bridge.IdentifyExper` (December 2026).
-/

namespace GaussianLean

open Matrix
open scoped MatrixOrder
open GaussianLean.Density

section Whitening

variable {k : ℕ}

/-- The inverse symmetric square root `S^{-1/2} = (√S)⁻¹` (`√S = CFC.sqrt S`). -/
noncomputable def invSqrt (S : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ := (CFC.sqrt S)⁻¹

lemma cfcSqrt_mul_cfcSqrt {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) : CFC.sqrt S * CFC.sqrt S = S :=
  CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg

lemma transpose_sqrt (S : Matrix (Fin k) (Fin k) ℝ) : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  have := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at this

lemma isUnit_det_sqrt {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) : IsUnit (CFC.sqrt S).det := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  have := congrArg det (cfcSqrt_mul_cfcSqrt hS)
  rw [det_mul, h, zero_mul] at this
  exact hS.det_pos.ne' this.symm

lemma isUnit_det_invSqrt {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) : IsUnit (invSqrt S).det := by
  rw [invSqrt, det_nonsing_inv]
  exact (isUnit_det_sqrt hS).ringInverse

lemma transpose_invSqrt (S : Matrix (Fin k) (Fin k) ℝ) : (invSqrt S)ᵀ = invSqrt S := by
  rw [invSqrt, transpose_nonsing_inv, transpose_sqrt]

lemma invSqrt_inv {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) : (invSqrt S)⁻¹ = CFC.sqrt S :=
  nonsing_inv_nonsing_inv _ (isUnit_det_sqrt hS)

/-- `S^{-1/2} S (S^{-1/2})ᵀ = I`. -/
lemma invSqrt_whiten {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) : invSqrt S * S * (invSqrt S)ᵀ = 1 := by
  have hu := isUnit_det_sqrt hS
  have hR := cfcSqrt_mul_cfcSqrt hS
  rw [transpose_invSqrt, invSqrt]
  obtain ⟨R, hRdef⟩ : ∃ R, R = CFC.sqrt S := ⟨_, rfl⟩
  rw [← hRdef] at hu hR ⊢
  rw [← hR, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul, mul_nonsing_inv _ hu]

/-- A whitening matrix is invertible. -/
lemma isUnit_det_of_whiten {S B : Matrix (Fin k) (Fin k) ℝ} (h : B * S * Bᵀ = 1) : IsUnit B.det := by
  refine isUnit_iff_ne_zero.2 fun hB => ?_
  have := congrArg det h
  rw [det_mul, det_mul, hB, zero_mul, zero_mul, det_one] at this
  exact zero_ne_one this

/-- If `B S Bᵀ = I` then `S⁻¹ = BᵀB`. -/
lemma inv_eq_of_whiten {S B : Matrix (Fin k) (Fin k) ℝ} (h : B * S * Bᵀ = 1) : S⁻¹ = Bᵀ * B := by
  have hB := isUnit_det_of_whiten h
  apply inv_eq_right_inv
  calc S * (Bᵀ * B) = B⁻¹ * (B * S * Bᵀ) * B := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹ B, nonsing_inv_mul _ hB, Matrix.one_mul]
    _ = 1 := by rw [h, Matrix.mul_one, nonsing_inv_mul _ hB]

/-- The congruence `B S Bᵀ` of a positive definite `S` by an invertible `B` is positive definite. -/
lemma posDef_congr {S B : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hB : IsUnit B.det) :
    (B * S * Bᵀ).PosDef := by
  have hinj : Function.Injective fun v : Fin k → ℝ => v ᵥ* B := by
    intro v w h
    have := congrArg (fun x => x ᵥ* B⁻¹) h
    simpa [vecMul_vecMul, mul_nonsing_inv _ hB] using this
  simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same hinj

/-- **Log-likelihood ratio in whitened coordinates**: if `B S₀ Bᵀ = I`, then
`log(φ_{S₁}(y)/φ_{S₀}(y)) = log(φ_{B S₁ Bᵀ}(By)/φ_I(By))`. -/
lemma log_ratio_whiten {S₀ S₁ B : Matrix (Fin k) (Fin k) ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (h₀ : B * S₀ * Bᵀ = 1) (y : EuclideanSpace ℝ (Fin k)) :
    Real.log (mvGaussianPDFReal S₁ y / mvGaussianPDFReal S₀ y) =
      Real.log (mvGaussianPDFReal (B * S₁ * Bᵀ) (toEuclideanCLM (𝕜 := ℝ) B y) /
        mvGaussianPDFReal 1 (toEuclideanCLM (𝕜 := ℝ) B y)) := by
  have hB := isUnit_det_of_whiten h₀
  have hpd := posDef_congr hS₁ hB
  rw [log_mvGaussianPDFReal_ratio hS₀ hS₁ h₀,
    log_mvGaussianPDFReal_ratio (B := 1) PosDef.one hpd (by simp)]
  simp [ofLp_toEuclideanCLM]

/-- If `B S Bᵀ = I`, then `tr(S⁻¹S') = tr(BS'Bᵀ)`. -/
lemma trace_whiten {S S' B : Matrix (Fin k) (Fin k) ℝ} (h : B * S * Bᵀ = 1) :
    (S⁻¹ * S').trace = (B * S' * Bᵀ).trace := by
  rw [inv_eq_of_whiten h, Matrix.mul_assoc, trace_mul_comm]

/-- If `B S Bᵀ = I`, then `tr(S⁻¹S'ₐS⁻¹S'ᵦ) = tr((BS'ₐBᵀ)(BS'ᵦBᵀ))`. -/
lemma trace_whiten₂ {S S₁ S₂ B : Matrix (Fin k) (Fin k) ℝ} (h : B * S * Bᵀ = 1) :
    (S⁻¹ * S₁ * S⁻¹ * S₂).trace = (B * S₁ * Bᵀ * (B * S₂ * Bᵀ)).trace := by
  rw [inv_eq_of_whiten h]
  have : Bᵀ * B * S₁ * (Bᵀ * B) * S₂ = Bᵀ * (B * S₁ * Bᵀ * B * S₂) := by simp only [Matrix.mul_assoc]
  rw [this, trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Whitening

end GaussianLean
