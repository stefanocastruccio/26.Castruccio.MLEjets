import GaussianLean.Traces.GramBessel
import GaussianLean.Eigenvalues.SubPencil

/-!
# Information increments for nested Gram matrices (adding design points)

For a positive definite Gram matrix `G` (index type `ι`), a symmetric `M` (the derivative `Σ̇`) and a symmetric `Q`
(the Gram matrix of `s e_t`) with the block form `aᵀGa + 2aᵀMb + bᵀQb ≥ 0`, and an injective `e : ι' → ι`
(a sub-design), write `Z = ½tr(G⁻¹MG⁻¹M)`, `Φ = tr(G⁻¹Q)` and `Z'`, `Φ'` for the principal submatrices on `e`.

* `gram_info_increment`: `0 ≤ Z - Z' ≤ Φ - Φ'`, `0 ≤ Φ - Φ'`, and `Φ - Φ' ≤ B²(|ι| - |ι'|)` when `Q ⪯ B²G`
  (the matrix form of the update identity `ΔZ = ‖Π_{T'}Sr‖² + ½⟨Sr,r⟩² ∈ [0, ‖Sr‖²]` of `prop:random`).
  Proof: `G⁻¹ = P + R` with `P = Eᵀ(EGEᵀ)⁻¹E` and `R = (1 - PG)G⁻¹(1 - GP) ⪰ 0`.
Uses the library `trace_mul_nonneg_of_posSemidef` (`Traces/LoewnerHS`), `schur_posSemidef_of_block`,
`trace_inv_mul_le_of_block` (`Traces/GramBessel`) and `selMatrix`, `selMatrix_mul_mul` (`Eigenvalues/SubPencil`),
all for any index type.
* `efficient_min`: `½tr(G⁻¹(M - cG)G⁻¹(M - cG)) = Z - c tr(G⁻¹M) + c²|ι|/2`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GaussianLean

open Matrix
open scoped MatrixOrder

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

lemma conjT_gen (A : Matrix ι ι ℝ) : Aᴴ = Aᵀ := conjTranspose_eq_transpose_of_trivial A

lemma posSemidef_of_dot {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (h : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) :
    A.PosSemidef :=
  posSemidef_iff_dotProduct_mulVec.2 ⟨by simpa [IsHermitian, conjT_gen] using hA, fun x => by simpa using h x⟩

/-- Positive semidefinite `Q ⪯ B²G` in dot form gives `tr(R(B²G - Q)) ≥ 0`. -/
theorem gram_info_increment (G M Q : Matrix ι ι ℝ) (hG : G.PosDef) (hM : Mᵀ = M) (hQ : Qᵀ = Q)
    (hblock : ∀ a b : ι → ℝ, 0 ≤ a ⬝ᵥ (G *ᵥ a) + 2 * (a ⬝ᵥ (M *ᵥ b)) + b ⬝ᵥ (Q *ᵥ b))
    (e : ι' → ι) (he : Function.Injective e) :
    let Z := (1 / 2 : ℝ) * (G⁻¹ * M * G⁻¹ * M).trace
    let Z' := (1 / 2 : ℝ) * ((G.submatrix e e)⁻¹ * M.submatrix e e * (G.submatrix e e)⁻¹ *
      M.submatrix e e).trace
    let Φ := (G⁻¹ * Q).trace
    let Φ' := ((G.submatrix e e)⁻¹ * Q.submatrix e e).trace
    0 ≤ Z - Z' ∧ Z - Z' ≤ Φ - Φ' ∧ 0 ≤ Φ - Φ' ∧
      ∀ B2 : ℝ, (∀ a : ι → ℝ, a ⬝ᵥ (Q *ᵥ a) ≤ B2 * a ⬝ᵥ (G *ᵥ a)) →
        Φ - Φ' ≤ B2 * (Fintype.card ι - Fintype.card ι') := by
  intro Z Z' Φ Φ'
  set E := selMatrix (ι' := ι') e
  set Gs := G.submatrix e e
  have hGs : Gs.PosDef := hG.submatrix he
  have hGsE : E * G * Eᵀ = Gs := selMatrix_mul_mul e G
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.2 hG.det_pos.ne'
  have hdets : IsUnit Gs.det := isUnit_iff_ne_zero.2 hGs.det_pos.ne'
  have hGt : Gᵀ = G := by rw [← conjT_gen]; exact hG.1.eq
  have hGit : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGt]
  have hGst : Gsᵀ = Gs := by rw [← conjT_gen]; exact hGs.1.eq
  have hGsit : (Gs⁻¹)ᵀ = Gs⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGst]
  set P := Eᵀ * Gs⁻¹ * E with hPdef
  have hPt : Pᵀ = P := by simp only [P, transpose_mul, transpose_transpose, hGsit, Matrix.mul_assoc]
  have hP : P.PosSemidef := by
    have := hGs.inv.posSemidef.conjTranspose_mul_mul_same E
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  have hPGP : P * G * P = P := by
    calc P * G * P = Eᵀ * Gs⁻¹ * (E * G * Eᵀ) * Gs⁻¹ * E := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hGsE, Matrix.mul_assoc (Eᵀ * Gs⁻¹), Matrix.mul_nonsing_inv _ hdets, Matrix.mul_one]
  set R := G⁻¹ - P with hRdef
  have hRt : Rᵀ = R := by simp only [R, transpose_sub, hGit, hPt]
  have hReq : R = (1 - P * G) * G⁻¹ * (1 - G * P) := by
    have a1 : G⁻¹ * (G * P) = P := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    have a2 : P * G * G⁻¹ = P := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    symm
    calc (1 - P * G) * G⁻¹ * (1 - G * P) = (G⁻¹ - P * G * G⁻¹) * (1 - G * P) := by
          rw [Matrix.sub_mul, Matrix.one_mul]
      _ = (G⁻¹ - P) * (1 - G * P) := by rw [a2]
      _ = G⁻¹ - G⁻¹ * (G * P) - (P - P * (G * P)) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one]
      _ = R := by rw [a1, ← Matrix.mul_assoc, hPGP]; simp only [R]; abel
  have hR : R.PosSemidef := by
    have := hG.inv.posSemidef.conjTranspose_mul_mul_same (1 - G * P)
    rw [conjT_gen, transpose_sub, transpose_one, transpose_mul, hPt, hGt] at this
    rw [hReq]; exact this
  have hGinv : G⁻¹ = P + R := by simp only [R]; abel
  -- traces of `P`-terms are those of the sub-design
  have trP : ∀ A B : Matrix ι ι ℝ, (P * A * P * B).trace =
      (Gs⁻¹ * (E * A * Eᵀ) * Gs⁻¹ * (E * B * Eᵀ)).trace := by
    intro A B
    simp only [P, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have trP1 : ∀ A : Matrix ι ι ℝ, (P * A).trace = (Gs⁻¹ * (E * A * Eᵀ)).trace := by
    intro A
    simp only [P, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hZ' : Z' = (1 / 2 : ℝ) * (P * M * P * M).trace := by
    simp only [Z', trP, selMatrix_mul_mul, Gs, E]
  have hΦ' : Φ' = (P * Q).trace := by simp only [Φ', trP1, selMatrix_mul_mul, Gs, E]
  have hΦd : Φ - Φ' = (R * Q).trace := by
    simp only [Φ, hΦ', hGinv, Matrix.add_mul, trace_add]; ring
  -- expansion of `Z`
  have hcyc : (R * M * P * M).trace = (P * M * R * M).trace := by
    rw [show R * M * P * M = R * M * (P * M) by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hZd : Z - Z' = (R * (M * P * M)).trace + (1 / 2 : ℝ) * (R * (M * R * M)).trace := by
    have e1 : (R * (M * P * M)).trace = (P * M * R * M).trace := by
      rw [← hcyc]; simp only [Matrix.mul_assoc]
    have e2 : (R * (M * R * M)).trace = (R * M * R * M).trace := by simp only [Matrix.mul_assoc]
    rw [e1, e2, hZ']
    simp only [Z, hGinv, Matrix.add_mul, Matrix.mul_add, trace_add]
    rw [hcyc]; ring
  have hMPM : (M * P * M).PosSemidef := by
    have := hP.conjTranspose_mul_mul_same M
    simpa [conjT_gen, hM] using this
  have hMRM : (M * R * M).PosSemidef := by
    have := hR.conjTranspose_mul_mul_same M
    simpa [conjT_gen, hM] using this
  have n1 := trace_mul_nonneg_of_posSemidef hR hMPM
  have n2 := trace_mul_nonneg_of_posSemidef hR hMRM
  have hX := schur_posSemidef_of_block G M Q hG.posSemidef (isUnit_iff_ne_zero.2 hG.det_pos.ne') hM hQ hblock
  have n3 := trace_mul_nonneg_of_posSemidef hR hX
  have hRMG : (R * (M * G⁻¹ * M)).trace = (R * (M * P * M)).trace + (R * (M * R * M)).trace := by
    rw [hGinv]; simp only [Matrix.mul_add, Matrix.add_mul, trace_add]
  have hQpsd : Q.PosSemidef := posSemidef_of_dot hQ fun b => by simpa using hblock 0 b
  refine ⟨by rw [hZd]; positivity, ?_, by rw [hΦd]; exact trace_mul_nonneg_of_posSemidef hR hQpsd, ?_⟩
  · rw [hZd, hΦd]
    simp only [Matrix.mul_sub, trace_sub] at n3
    linarith
  · intro B2 hB
    have hY : (B2 • G - Q).PosSemidef := by
      refine posSemidef_of_dot (by simp [transpose_sub, hGt, hQ]) fun a => ?_
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
      linarith [hB a]
    have n4 := trace_mul_nonneg_of_posSemidef hR hY
    have hRG : (R * G).trace = Fintype.card ι - Fintype.card ι' := by
      have h1 : (G⁻¹ * G).trace = Fintype.card ι := by
        rw [Matrix.nonsing_inv_mul _ hdet, trace_one]
      have h2 : (P * G).trace = Fintype.card ι' := by
        rw [trP1, hGsE, Matrix.nonsing_inv_mul _ hdets, trace_one]
      simp only [R, Matrix.sub_mul, trace_sub, h1, h2]
    rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul, smul_eq_mul, hRG] at n4
    rw [hΦd]; linarith

/-- **Efficient information as a quadratic in `c`**: `½tr(G⁻¹(M - cG)G⁻¹(M - cG)) = ½tr(G⁻¹MG⁻¹M) - c tr(G⁻¹M)
+ c²|ι|/2` for invertible `G`. -/
theorem efficient_quadratic (G M : Matrix ι ι ℝ) (hG : IsUnit G.det) (c : ℝ) :
    (1 / 2 : ℝ) * (G⁻¹ * (M - c • G) * G⁻¹ * (M - c • G)).trace =
      (1 / 2 : ℝ) * (G⁻¹ * M * G⁻¹ * M).trace - c * (G⁻¹ * M).trace + c ^ 2 * Fintype.card ι / 2 := by
  have h1 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hG
  have h2 : (G⁻¹ * M * G⁻¹ * G).trace = (G⁻¹ * M).trace := by
    rw [Matrix.mul_assoc (G⁻¹ * M), h1, Matrix.mul_one]
  have h3 : (G⁻¹ * G * G⁻¹ * M).trace = (G⁻¹ * M).trace := by rw [h1, Matrix.one_mul]
  have h4 : (G⁻¹ * G * G⁻¹ * G).trace = Fintype.card ι := by
    rw [h1, Matrix.one_mul, h1, trace_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sub, trace_smul,
    smul_eq_mul, h2, h3, h4]
  ring

end GaussianLean
