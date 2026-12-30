import MLEJets.FarBlockRows
import GaussianLean.Tapers.PVecWave

/-!
# `eq:form` on an arbitrary design for the statistic of `lem:nlsparse`, and the normalized covariance

Paper: `supp/tool_far.tex`, `lem:nlsparse`(a) (statistic `X_k = ∑_j \bar a_j(k) Y(t_j)` with the local-polynomial-
reproduction coefficients `a_j(k) = a_j(χe^{-i⟨k,·⟩})`, so that `E X_k \bar X_l = ⟨p_k, p_l⟩_{L²(g)}`,
`E X_k X_l = ⟨p_k, p_{-l}⟩_{L²(g)}`, `p_k = 𝓜(χe^{-i⟨k,·⟩})`). General (any design `t`, any even `g`).

* `inner_pVec_specCov`: `⟨p_k, p_l⟩_{L²(g)} = ∑_{ij} \bar a_i(k) a_j(l) Σ[g]_{ij}` (`Σ[g] = specCov t g`).
* `lprCoef_modul_neg`: `a_j(-l) = \bar a_j(l)` (real `χ`, `u`).
* `rowsOn_pVec_cov`: for the rows `w_{k,j} = \bar a_j(k)`, `W_S Σ[g] W_Sᵀ = ½ realCov(⟨p_k,p_l⟩, ⟨p_k,p_{-l}⟩)`.
* `nrmDiag_half_realCov`: `Δ(D)(½R)Δ(D) = Δ(2D) R Δ(2D)`; with `realCov_normalize`, the normalized matrix of
  `farBlockRows_split` at nominal variances `D(k)` is `realCov` of the entrywise normalized matrices by
  `{(2D_k)(2D_l)}^{1/2}` (`D(k) = ½N₂g(k)` gives exactly the matrices `⟨p̃_k, p̃_l⟩`, `⟨p̃_k, p̃'_l⟩` of
  `lem_nlsparse_a`).
* `normalized_add_noise`: the noise term `σ²I` of `Σ = Σ[f] + σ²I` in the normalized bound (triangle inequality).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Matrix Complex GaussianLean.WeightedL2 GaussianLean.Taper
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`eq:form` on any design**: `⟨p_k, p_l⟩_{L²(g)} = ∑_{ij} \bar a_i(k) a_j(l) Σ[g]_{ij}`. -/
theorem inner_pVec_specCov {n : ℕ} {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f)
    (hfe : ∀ ω, f (-ω) = f ω) (χ : E → ℝ) (t : Fin n → E) (u : Fin n → E → ℝ) (k l : E) :
    ⟪pVec f χ t u k, pVec f χ t u l⟫_ℂ = ∑ i, ∑ j, conj (lprCoef u (modul k (cplx χ)) i) *
      lprCoef u (modul l (cplx χ)) j * ((specCov volume t f i j : ℝ) : ℂ) := by
  rw [pVec_eq_sum_wave hf, pVec_eq_sum_wave hf, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, WaveCoords.inner_vec_wave hfm hf0 hf hfe]
  simp only [specCov, Matrix.of_apply]
  ring

/-- `a_j(-l) = \bar a_j(l)` for real `χ` and real weights `u`. -/
theorem lprCoef_modul_neg {ι : Type*} (u : ι → E → ℝ) (χ : E → ℝ) (l : E) (j : ι) :
    lprCoef u (modul (-l) (cplx χ)) j = conj (lprCoef u (modul l (cplx χ)) j) := by
  unfold lprCoef
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [modul, cplx, map_mul, conj_ofReal, ← Complex.exp_conj, map_neg, conj_I, inner_neg_right]
  push_cast
  ring_nf

/-- The rows of `lem:nlsparse`: `w_{k,j} = \bar a_j(k)`, `X_k = ∑_j w_{k,j}Y(t_j)`. -/
def nlRows {ι : Type*} (χ : E → ℝ) (u : ι → E → ℝ) (k : E) (j : ι) : ℂ := conj (lprCoef u (modul k (cplx χ)) j)

/-- **`eq:form` for the statistic of `lem:nlsparse` on any design**:
`W_S Σ[g] W_Sᵀ = ½ realCov(⟨p_k,p_l⟩, ⟨p_k,p_{-l}⟩)`, `W_S` the rows `(Re X_k, Im X_k)_{k ∈ S}`. -/
theorem rowsOn_pVec_cov {n : ℕ} {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f)
    (hfe : ∀ ω, f (-ω) = f ω) (χ : E → ℝ) (t : Fin n → E) (u : Fin n → E → ℝ) (S : Finset E) :
    rowsOn (nlRows χ u) S * specCov volume t f * (rowsOn (nlRows χ u) S)ᵀ = (1 / 2 : ℝ) •
      realCov (Matrix.of fun k l : S => ⟪pVec f χ t u k, pVec f χ t u l⟫_ℂ)
        (Matrix.of fun k l : S => ⟪pVec f χ t u k, pVec f χ t u (-(l : E))⟫_ℂ) := by
  rw [rowsOn, mul_mul_transpose_realRows]
  congr 2
  · ext k l
    simp only [Matrix.of_apply, inner_pVec_specCov hfm hf0 hf hfe, nlRows, Complex.conj_conj]
  · ext k l
    simp only [Matrix.of_apply, inner_pVec_specCov hfm hf0 hf hfe, nlRows, lprCoef_modul_neg]

/-- `Δ(D)(½R)Δ(D) = Δ(2D)RΔ(2D)`. -/
theorem nrmDiag_half {κ : Type*} [Fintype κ] [DecidableEq κ] (D : κ → ℝ) (R : Matrix κ κ ℝ) :
    nrmDiag D * ((1 / 2 : ℝ) • R) * nrmDiag D = nrmDiag (fun i => 2 * D i) * R * nrmDiag (fun i => 2 * D i) := by
  ext p q
  simp only [nrmDiag, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv, mul_inv]
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  calc (Real.sqrt (D p))⁻¹ * (1 / 2 * R p q) * (Real.sqrt (D q))⁻¹
      = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * ((Real.sqrt (D p))⁻¹ * R p q * (Real.sqrt (D q))⁻¹) := by
        rw [h2]; ring
    _ = _ := by ring

/-- `nomOn (2D) S = 2 • nomOn D S` pointwise. -/
lemma nomOn_two {κ' : Type*} (D : κ' → ℝ) (S : Finset κ') :
    (fun p => 2 * nomOn D S p) = nomOn (fun k => 2 * D k) S := by
  funext p; cases p <;> rfl

/-- **The normalized covariance of the statistic of `lem:nlsparse` on any design**: at nominal variances `D(k) ≥ 0`,
`Δ(D)W_SΣ[g]W_SᵀΔ(D) = realCov(⟨p_k,p_l⟩/√(2D_k·2D_l), ⟨p_k,p_{-l}⟩/√(2D_k·2D_l))`. -/
theorem rowsOn_pVec_normalized {n : ℕ} {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f)
    (hfe : ∀ ω, f (-ω) = f ω) (χ : E → ℝ) (t : Fin n → E) (u : Fin n → E → ℝ) (S : Finset E) {D : E → ℝ}
    (hD : ∀ k, 0 ≤ D k) :
    nrmDiag (nomOn D S) * (rowsOn (nlRows χ u) S * specCov volume t f * (rowsOn (nlRows χ u) S)ᵀ) *
        nrmDiag (nomOn D S) =
      realCov (Matrix.of fun k l : S => ⟪pVec f χ t u k, pVec f χ t u l⟫_ℂ /
          ((Real.sqrt (2 * D k * (2 * D l)) : ℝ) : ℂ))
        (Matrix.of fun k l : S => ⟪pVec f χ t u k, pVec f χ t u (-(l : E))⟫_ℂ /
          ((Real.sqrt (2 * D k * (2 * D l)) : ℝ) : ℂ)) := by
  rw [rowsOn_pVec_cov hfm hf0 hf hfe, nrmDiag_half, nomOn_two]
  have := realCov_normalize (Matrix.of fun k l : S => ⟪pVec f χ t u k, pVec f χ t u l⟫_ℂ)
    (Matrix.of fun k l : S => ⟪pVec f χ t u k, pVec f χ t u (-(l : E))⟫_ℂ) (D := fun k : S => 2 * D k)
    (fun k => by have := hD k; positivity)
  simp only [Matrix.of_apply] at this
  rw [this]
  have e : nrmDiag (nomOn (fun k => 2 * D k) S) =
      diagonal (Sum.elim (fun k : S => (Real.sqrt (2 * D k))⁻¹) (fun k : S => (Real.sqrt (2 * D k))⁻¹)) := by
    unfold nrmDiag
    congr 1
    funext p; cases p <;> rfl
  rw [e]

/-- **Noise in the normalized bound**: `‖Δ W(A + σI)Wᵀ Δ - I‖ ≤ ‖Δ WAWᵀ Δ - I‖ + |σ|‖Δ WWᵀ Δ‖` (the truth
`Σ₀ = Σ[f₀] + σ₀²I` of `lem:nlsparse`(a): signal part and noise matrices `N`, `N'` separately). -/
theorem normalized_add_noise {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (W : Matrix κ ι ℝ) (A : Matrix ι ι ℝ) (σ : ℝ) (D : κ → ℝ) :
    ‖nrmDiag D * (W * (A + σ • (1 : Matrix ι ι ℝ)) * Wᵀ) * nrmDiag D - 1‖ ≤
      ‖nrmDiag D * (W * A * Wᵀ) * nrmDiag D - 1‖ + |σ| * ‖nrmDiag D * (W * Wᵀ) * nrmDiag D‖ := by
  have e : nrmDiag D * (W * (A + σ • (1 : Matrix ι ι ℝ)) * Wᵀ) * nrmDiag D - 1 =
      (nrmDiag D * (W * A * Wᵀ) * nrmDiag D - 1) + σ • (nrmDiag D * (W * Wᵀ) * nrmDiag D) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]

end GaussianLean
