import GaussianLean.Matrices.RealComplexCovariance
import GaussianLean.Matrices.QuadFormBounds

/-!
# From a normalized operator-norm bound to Loewner brackets; the real covariance of complex statistics

* `bracket_of_normalized`: if `A` is symmetric, `D > 0` and `‖D^{-1/2} A D^{-1/2} - I‖ ≤ ε` (`ℓ²` operator norm),
  then `(1 - ε) D ≤ A ≤ (1 + ε) D` in the Loewner order (the step from `far-H2` to the brackets `hA₀u/hA₀l/hsu/hsl`
  of `FarBlock`);
* `mul_mul_transpose_realRows`: for complex rows `w_k ∈ ℂ^ι` (`X_k = ∑_i w_{ki} Y_i`) and any real `Σ`, the real matrix
  `W` of rows `(Re w_k, Im w_k)` satisfies `W Σ Wᵀ = ½ realCov(C, P)`,
  `C_{kl} = ∑_{ij} w_{ki} \bar w_{lj} Σ_{ij}` (`= E X_k \bar X_l`), `P_{kl} = ∑_{ij} w_{ki} w_{lj} Σ_{ij}` (`= E X_k X_l`);
* `realCov_normalize`: normalizing `C`, `P` entrywise by `{D_k D_l}^{1/2}` conjugates `realCov` by the diagonal
  `D^{-1/2}` (on both copies of the index set).
-/

namespace GaussianLean

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Brackets from a normalized bound.** `A` symmetric, `D > 0`, `‖D^{-1/2}AD^{-1/2} - I‖ ≤ ε` give
`(1+ε)D - A ≥ 0` and `A - (1-ε)D ≥ 0`. -/
theorem bracket_of_normalized {A : Matrix n n ℝ} (hA : A.IsHermitian) {D : n → ℝ} (hD : ∀ i, 0 < D i) {ε : ℝ}
    (h : ‖diagonal (fun i => (Real.sqrt (D i))⁻¹) * A * diagonal (fun i => (Real.sqrt (D i))⁻¹) - 1‖ ≤ ε) :
    ((1 + ε) • diagonal D - A).PosSemidef ∧ (A - (1 - ε) • diagonal D).PosSemidef := by
  set Δ := diagonal (fun i => (Real.sqrt (D i))⁻¹)
  set N := Δ * A * Δ
  have hs : ∀ i, Real.sqrt (D i) ≠ 0 := fun i => (Real.sqrt_pos.2 (hD i)).ne'
  -- the quadratic forms in the variable `y = D^{1/2}x`
  have key : ∀ x : n → ℝ, let y : n → ℝ := fun i => Real.sqrt (D i) * x i
      x ⬝ᵥ (A *ᵥ x) = y ⬝ᵥ (N *ᵥ y) ∧ x ⬝ᵥ (diagonal D *ᵥ x) = y ⬝ᵥ y := by
    intro x y
    have hΔy : Δ *ᵥ y = x := by
      ext i; simp [Δ, y, mulVec_diagonal, hs i]
    constructor
    · rw [show N *ᵥ y = Δ *ᵥ (A *ᵥ (Δ *ᵥ y)) by simp only [N, mulVec_mulVec, Matrix.mul_assoc], hΔy,
        dotProduct_mulVec y Δ, show y ᵥ* Δ = x by ext i; simp only [Δ, y, vecMul_diagonal]; field_simp [hs i]]
    · simp only [dotProduct, mulVec_diagonal, y]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := Real.mul_self_sqrt (hD i).le
      rw [show √(D i) * x i * (√(D i) * x i) = (√(D i) * √(D i)) * (x i * x i) by ring, this]; ring
  have hq : ∀ y : n → ℝ, |y ⬝ᵥ ((N - 1) *ᵥ y)| ≤ ε * (y ⬝ᵥ y) := fun y =>
    (abs_dotProduct_mulVec_le_opNorm _ y).trans (mul_le_mul_of_nonneg_right h (dotProduct_self_nonneg' y))
  have hD' : (diagonal D).IsHermitian := isHermitian_diagonal D
  have hsa : ∀ c : ℝ, IsSelfAdjoint c := fun c => rfl
  constructor
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ((hD'.smul (hsa _)).sub hA) fun x => ?_
    obtain ⟨e1, e2⟩ := key x
    have := hq (fun i => Real.sqrt (D i) * x i)
    rw [sub_mulVec, dotProduct_sub, one_mulVec] at this
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, e1, e2]
    linarith [abs_le.1 this]
  · refine PosSemidef.of_dotProduct_mulVec_nonneg (hA.sub (hD'.smul (hsa _))) fun x => ?_
    obtain ⟨e1, e2⟩ := key x
    have := hq (fun i => Real.sqrt (D i) * x i)
    rw [sub_mulVec, dotProduct_sub, one_mulVec] at this
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, e1, e2]
    linarith [abs_le.1 this]

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The real matrix of rows `(Re w_k, Im w_k)`. -/
def realRows (w : κ → ι → ℂ) : Matrix (κ ⊕ κ) ι ℝ :=
  Matrix.of fun p i => Sum.elim (fun k => (w k i).re) (fun k => (w k i).im) p

/-- **The real covariance of complex statistics.** `W Σ Wᵀ = ½ realCov(C, P)` with
`C_{kl} = ∑_{ij} w_{ki}\bar w_{lj}Σ_{ij}`, `P_{kl} = ∑_{ij} w_{ki}w_{lj}Σ_{ij}`. -/
theorem mul_mul_transpose_realRows (w : κ → ι → ℂ) (S : Matrix ι ι ℝ) :
    realRows w * S * (realRows w)ᵀ = (1 / 2 : ℝ) •
      realCov (Matrix.of fun k l => ∑ i, ∑ j, w k i * conj (w l j) * (S i j : ℂ))
        (Matrix.of fun k l => ∑ i, ∑ j, w k i * w l j * (S i j : ℂ)) := by
  ext (k | k) (l | l) <;>
    simp only [realCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, realRows, Sum.elim_inl, Sum.elim_inr,
      smul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Complex.re_sum, Complex.im_sum,
      Finset.mul_sum, Finset.sum_mul] <;>
    rw [Finset.sum_comm] <;>
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_ <;>
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- **Normalization.** Dividing `C_{kl}`, `P_{kl}` by `{D_kD_l}^{1/2}` conjugates `realCov` by `D^{-1/2}` (on both
copies). -/
theorem realCov_normalize [DecidableEq κ] (C P : Matrix κ κ ℂ) {D : κ → ℝ} (hD : ∀ k, 0 ≤ D k) :
    realCov (Matrix.of fun k l => C k l / ((Real.sqrt (D k * D l) : ℝ) : ℂ))
        (Matrix.of fun k l => P k l / ((Real.sqrt (D k * D l) : ℝ) : ℂ)) =
      diagonal (Sum.elim (fun k => (Real.sqrt (D k))⁻¹) (fun k => (Real.sqrt (D k))⁻¹)) * realCov C P *
        diagonal (Sum.elim (fun k => (Real.sqrt (D k))⁻¹) (fun k => (Real.sqrt (D k))⁻¹)) := by
  ext (k | k) (l | l) <;>
    simp only [realCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
      diagonal_mul, mul_diagonal, Sum.elim_inl, Sum.elim_inr, ← add_div, ← sub_div, Complex.div_ofReal_re,
      Complex.div_ofReal_im, Real.sqrt_mul (hD _)] <;>
    field_simp

end GaussianLean
