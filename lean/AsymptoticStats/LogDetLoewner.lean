import Mathlib
import GaussianLean.Densities.LoewnerBrackets
import GaussianLean.Matrices.SimultaneousDiag

/-!
# Log-determinants of compressed inverses under Loewner brackets

For positive definite `S, S'` (`m × m`) and an injective `B` (`m × r`), a two-sided quadratic-form bracket
`a S' ≤ S ≤ b S'` (`a, b > 0`) gives

`r log(1/b) ≤ log det(BᵀS⁻¹B) - log det(BᵀS'⁻¹B) ≤ r log(1/a)`

(`log_det_congr_inv_sub_mem`). This is the bound behind the admissibility of the profile correction
`Dₙ(u,η) = ½ log det(MᵀΣ_{u,η}⁻¹M) - ½ log det(MᵀΣ₀⁻¹M)` of a Gaussian model with an unknown mean (`thm:lk-main`(e) of
the MLE-jets paper).

## Main results

* `dotProduct_congr_rect`: `zᵀ(BᵀMB)z = (Bz)ᵀM(Bz)` for rectangular `B`;
* `det_congr_inv_le_of_quad`: `S₀ ≤ S₁` (quadratic forms, both positive definite) gives
  `det(BᵀS₁⁻¹B) ≤ det(BᵀS₀⁻¹B)` for injective `B`;
* `log_det_congr_inv_sub_mem`: the two-sided log-determinant bound above;
* `quad_one_add_mem_of_eigenvalues`: every eigenvalue of `I + E` in `[c, C]` gives `c xᵀx ≤ xᵀ(I + E)x ≤ C xᵀx` (the
  converse of `AsymptoticStats.eigenvalues_one_add_mem_of_quad`);
* `abs_le_of_log_bracket`: `r log(1+t)⁻¹ ≤ Δ ≤ r log(1-t)⁻¹`, `0 ≤ t ≤ ½`, give `|Δ| ≤ 2rt`.

Uses `GaussianLean.det_le_det_of_loewner`, `GaussianLean.quad_inv_le_of_loewner`, `GaussianLean.real_spectral`. No
`sorry`, no `axiom`.
-/

namespace AsymptoticStats

open Matrix Real GaussianLean

variable {m r : ℕ}

/-- `zᵀ(BᵀMB)z = (Bz)ᵀM(Bz)` for a rectangular `B`. -/
lemma dotProduct_congr_rect (B : Matrix (Fin m) (Fin r) ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (z : Fin r → ℝ) :
    z ⬝ᵥ (Bᵀ * M * B) *ᵥ z = (B *ᵥ z) ⬝ᵥ M *ᵥ (B *ᵥ z) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- **Compressed inverses are antitone in determinant**: if `xᵀS₀x ≤ xᵀS₁x` for every `x` (`S₀`, `S₁` positive
definite) and `B` is injective, then `det(BᵀS₁⁻¹B) ≤ det(BᵀS₀⁻¹B)`. -/
theorem det_congr_inv_le_of_quad {S₀ S₁ : Matrix (Fin m) (Fin m) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef)
    (h : ∀ x, x ⬝ᵥ S₀ *ᵥ x ≤ x ⬝ᵥ S₁ *ᵥ x) {B : Matrix (Fin m) (Fin r) ℝ} (hB : Function.Injective B.mulVec) :
    (Bᵀ * S₁⁻¹ * B).det ≤ (Bᵀ * S₀⁻¹ * B).det := by
  have hpsd : (S₁ - S₀).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (h₁.isHermitian.sub h₀.isHermitian) fun x => ?_
    have := h x
    simp only [star_trivial, sub_mulVec, dotProduct_sub]
    linarith
  have hG : ∀ {S : Matrix (Fin m) (Fin m) ℝ}, S.PosDef → (Bᵀ * S⁻¹ * B).PosDef := fun hS => by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.inv.conjTranspose_mul_mul_same hB
  refine det_le_det_of_loewner (hG h₁) (hG h₀) ?_
  refine PosSemidef.of_dotProduct_mulVec_nonneg ((hG h₀).isHermitian.sub (hG h₁).isHermitian) fun z => ?_
  have := quad_inv_le_of_loewner h₀ h₁ hpsd (B *ᵥ z)
  simp only [star_trivial, sub_mulVec, dotProduct_sub, dotProduct_congr_rect]
  linarith

/-- **Log-determinant of compressed inverses under a Loewner bracket**: if `a xᵀS'x ≤ xᵀSx ≤ b xᵀS'x` for every `x`
(`a, b > 0`, `S, S'` positive definite) and `B` (`m × r`) is injective, then
`r log(1/b) ≤ log det(BᵀS⁻¹B) - log det(BᵀS'⁻¹B) ≤ r log(1/a)`. -/
theorem log_det_congr_inv_sub_mem {S S' : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hS' : S'.PosDef) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x, a * (x ⬝ᵥ S' *ᵥ x) ≤ x ⬝ᵥ S *ᵥ x ∧ x ⬝ᵥ S *ᵥ x ≤ b * (x ⬝ᵥ S' *ᵥ x))
    {B : Matrix (Fin m) (Fin r) ℝ} (hB : Function.Injective B.mulVec) :
    r * Real.log b⁻¹ ≤ Real.log (Bᵀ * S⁻¹ * B).det - Real.log (Bᵀ * S'⁻¹ * B).det ∧
      Real.log (Bᵀ * S⁻¹ * B).det - Real.log (Bᵀ * S'⁻¹ * B).det ≤ r * Real.log a⁻¹ := by
  have hG : ∀ {S : Matrix (Fin m) (Fin m) ℝ}, S.PosDef → (Bᵀ * S⁻¹ * B).PosDef := fun hS => by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.inv.conjTranspose_mul_mul_same hB
  have hsm : ∀ {c : ℝ}, c ≠ 0 → (Bᵀ * (c • S')⁻¹ * B).det = c⁻¹ ^ r * (Bᵀ * S'⁻¹ * B).det := by
    intro c hc
    have e : (c • S')⁻¹ = c⁻¹ • S'⁻¹ := by
      have := inv_smul' (A := S') (Units.mk0 c hc) (isUnit_iff_ne_zero.2 hS'.det_pos.ne')
      rw [Units.smul_def, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] at this
      exact this
    rw [e, Matrix.mul_smul, Matrix.smul_mul, det_smul, Fintype.card_fin]
  have hq : ∀ (c : ℝ) (x : Fin m → ℝ), x ⬝ᵥ (c • S') *ᵥ x = c * (x ⬝ᵥ S' *ᵥ x) := fun c x => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have dG := (hG hS).det_pos
  have dG' := (hG hS').det_pos
  have hlog : ∀ c : ℝ, 0 < c → Real.log (c⁻¹ ^ r * (Bᵀ * S'⁻¹ * B).det) =
      r * Real.log c⁻¹ + Real.log (Bᵀ * S'⁻¹ * B).det := fun c hc => by
    rw [Real.log_mul (pow_pos (inv_pos.2 hc) r).ne' dG'.ne', Real.log_pow]
  constructor
  · have h1 := det_congr_inv_le_of_quad hS (hS'.smul hb) (fun x => by rw [hq]; exact (h x).2) hB
    rw [hsm hb.ne'] at h1
    have := Real.log_le_log (mul_pos (pow_pos (inv_pos.2 hb) r) dG') h1
    rw [hlog b hb] at this
    linarith
  · have h1 := det_congr_inv_le_of_quad (hS'.smul ha) hS (fun x => by rw [hq]; exact (h x).1) hB
    rw [hsm ha.ne'] at h1
    have := Real.log_le_log dG h1
    rw [hlog a ha] at this
    linarith

/-- **Quadratic-form bounds from eigenvalue bounds**: if every eigenvalue of `I + E` (`E` symmetric) lies in `[c, C]`,
then `c xᵀx ≤ xᵀ(I + E)x ≤ C xᵀx` (converse of `eigenvalues_one_add_mem_of_quad`). -/
theorem quad_one_add_mem_of_eigenvalues {k : ℕ} {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian) {c C : ℝ}
    (h : ∀ i, c ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ C) (x : Fin k → ℝ) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (1 + E) *ᵥ x ∧ x ⬝ᵥ (1 + E) *ᵥ x ≤ C * (x ⬝ᵥ x) := by
  obtain ⟨hspec, hVV⟩ := real_spectral E hE
  set V : Matrix (Fin k) (Fin k) ℝ := (hE.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  have hVV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hVV
  set y := Vᵀ *ᵥ x
  have hxx : x ⬝ᵥ x = ∑ i, y i ^ 2 := by
    have : x ⬝ᵥ x = x ⬝ᵥ (V * 1 * Vᵀ) *ᵥ x := by rw [Matrix.mul_one, hVV', one_mulVec]
    have h2 := dotProduct_congr_rect Vᵀ 1 x
    rw [transpose_transpose] at h2
    rw [this, h2, one_mulVec]
    simp [dotProduct, sq, y]
  have hxE : x ⬝ᵥ (1 + E) *ᵥ x = ∑ i, (1 + hE.eigenvalues i) * y i ^ 2 := by
    have : x ⬝ᵥ (1 + E) *ᵥ x = x ⬝ᵥ (V * diagonal (fun i => 1 + hE.eigenvalues i) * Vᵀ) *ᵥ x := by
      congr 2
      have e : diagonal (fun i => 1 + hE.eigenvalues i) = 1 + diagonal (fun i => hE.eigenvalues i) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV', ← hspec]
    have h2 := dotProduct_congr_rect Vᵀ (diagonal (fun i => 1 + hE.eigenvalues i)) x
    rw [transpose_transpose] at h2
    rw [this, h2]
    simp only [dotProduct, mulVec_diagonal, y]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hxx, hxE, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).2 (sq_nonneg _)⟩

/-- `r log(1+t)⁻¹ ≤ Δ ≤ r log(1-t)⁻¹`, `0 ≤ t ≤ ½`, `r ≥ 0`, give `|Δ| ≤ 2rt`. -/
lemma abs_le_of_log_bracket {r t Δ : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (ht2 : t ≤ 1 / 2)
    (h1 : r * Real.log (1 + t)⁻¹ ≤ Δ) (h2 : Δ ≤ r * Real.log (1 - t)⁻¹) : |Δ| ≤ 2 * r * t := by
  have a1 : Real.log (1 + t)⁻¹ ≥ -t := by
    rw [Real.log_inv]; have := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith); linarith
  have a2 : Real.log (1 - t)⁻¹ ≤ 2 * t := by
    have hpos : 0 < (1 - t)⁻¹ := inv_pos.2 (by linarith)
    refine (Real.log_le_sub_one_of_pos hpos).trans ?_
    rw [inv_eq_one_div, div_sub_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

end AsymptoticStats
