import GaussianLean.Matrices.GramIncrement

/-!
# Monotonicity of the Gaussian information in the design (sub-designs carry less information)

For a positive definite `G` (the covariance `Σ`), a symmetric `M` (a derivative `Σ̇`) and an injective
`e : ι' → ι` (a sub-design), with principal submatrices `G_e = G.submatrix e e`, `M_e = M.submatrix e e`:

* `trace_info_submatrix_le`: `tr(G_e⁻¹M_eG_e⁻¹M_e) ≤ tr(G⁻¹MG⁻¹M)` (library `gram_info_increment` with
  `Q = MG⁻¹M`, for which the block form `aᵀGa + 2aᵀMb + bᵀMG⁻¹Mb = (a+G⁻¹Mb)ᵀG(a+G⁻¹Mb) ≥ 0`);
* `trace_inv_mul_inv_self_nonneg`: `0 ≤ tr(G⁻¹MG⁻¹M)` (the empty sub-design);
* `quad_info_eq`: `vᵀ(½tr(SD_aSD_b))_{ab}v = ½tr(SD_vSD_v)`, `D_v = ∑ v_a D_a`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace GaussianLean

open Matrix

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The block form `aᵀGa + 2aᵀMb + bᵀ(MG⁻¹M)b ≥ 0` for `G ≻ 0`, `M` symmetric. -/
lemma block_nonneg_inv (G M : Matrix ι ι ℝ) (hG : G.PosDef) (hM : Mᵀ = M) (a b : ι → ℝ) :
    0 ≤ a ⬝ᵥ (G *ᵥ a) + 2 * (a ⬝ᵥ (M *ᵥ b)) + b ⬝ᵥ ((M * G⁻¹ * M) *ᵥ b) := by
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.2 hG.det_pos.ne'
  have hGt : Gᵀ = G := by rw [← conjT_gen]; exact hG.1.eq
  set y := G⁻¹ *ᵥ (M *ᵥ b)
  have hGy : G *ᵥ y = M *ᵥ b := by
    simp only [y]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have h0 := (posSemidef_iff_dotProduct_mulVec.1 hG.posSemidef).2 (a + y)
  simp only [star_trivial] at h0
  have e1 : (a + y) ⬝ᵥ (G *ᵥ (a + y)) = a ⬝ᵥ (G *ᵥ a) + 2 * (a ⬝ᵥ (M *ᵥ b)) + y ⬝ᵥ (M *ᵥ b) := by
    have hya : y ⬝ᵥ (G *ᵥ a) = a ⬝ᵥ (M *ᵥ b) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hGt, hGy, dotProduct_comm]
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hGy, hya]; ring
  have e2 : b ⬝ᵥ ((M * G⁻¹ * M) *ᵥ b) = y ⬝ᵥ (M *ᵥ b) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  rw [e2]; linarith

/-- **A sub-design has less information**: `tr(G_e⁻¹M_eG_e⁻¹M_e) ≤ tr(G⁻¹MG⁻¹M)`. -/
theorem trace_info_submatrix_le (G M : Matrix ι ι ℝ) (hG : G.PosDef) (hM : Mᵀ = M) (e : ι' → ι)
    (he : Function.Injective e) :
    ((G.submatrix e e)⁻¹ * M.submatrix e e * (G.submatrix e e)⁻¹ * M.submatrix e e).trace ≤
      (G⁻¹ * M * G⁻¹ * M).trace := by
  have hGt : Gᵀ = G := by rw [← conjT_gen]; exact hG.1.eq
  have hQ : (M * G⁻¹ * M)ᵀ = M * G⁻¹ * M := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hGt, hM, Matrix.mul_assoc]
  have h := (gram_info_increment G M (M * G⁻¹ * M) hG hM hQ (block_nonneg_inv G M hG hM) e he).1
  linarith

/-- `0 ≤ tr(G⁻¹MG⁻¹M)` for `G ≻ 0`, `M` symmetric (the empty sub-design). -/
theorem trace_inv_mul_inv_self_nonneg (G M : Matrix ι ι ℝ) (hG : G.PosDef) (hM : Mᵀ = M) :
    0 ≤ (G⁻¹ * M * G⁻¹ * M).trace := by
  have h := trace_info_submatrix_le G M hG hM (Fin.elim0 : Fin 0 → ι) (fun a => Fin.elim0 a)
  have h0 : (((G.submatrix (Fin.elim0 : Fin 0 → ι) Fin.elim0)⁻¹ * M.submatrix Fin.elim0 Fin.elim0 *
      (G.submatrix Fin.elim0 Fin.elim0)⁻¹ * M.submatrix Fin.elim0 Fin.elim0).trace) = 0 := by
    simp [Matrix.trace]
  linarith

/-- The quadratic form of the information matrix `(½tr(SD_aSD_b))_{ab}` is `½tr(SD_vSD_v)`, `D_v = ∑ v_a D_a`. -/
lemma quad_info_eq {κ : Type*} [Fintype κ] (S : Matrix ι ι ℝ) (D : κ → Matrix ι ι ℝ) (v : κ → ℝ) :
    v ⬝ᵥ ((Matrix.of fun a b => (S * D a * S * D b).trace / 2) *ᵥ v) =
      (S * (∑ a, v a • D a) * S * (∑ a, v a • D a)).trace / 2 := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sum, trace_smul,
    smul_eq_mul, dotProduct, mulVec, Matrix.of_apply, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end GaussianLean
