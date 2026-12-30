import Mathlib

/-!
# Compressions of bounded operators to the span of finitely many vectors

For vectors `z₁,…,z_p` of a complex inner product space `E` with nonsingular Gram matrix
`G = (⟪z_r, z_s⟫)` and linear maps `S, T` with `‖Sx‖ ≤ a‖x‖`, `‖Tx‖ ≤ b‖x‖`, put
`M_S = (⟪z_r, S z_s⟫)`, `M_T = (⟪z_r, T z_s⟫)`. Then

  `|tr(G⁻¹ M_S G⁻¹ M_T)| ≤ p a b`.

This is the "compression bound" of `prop:gdpattern` (`supp/part1.tex`): `G⁻¹M_S` is the matrix of the compression
of `S` to `span{z_r}` in the basis `z`, unitarily equivalent to `(⟪e_i, S e_j⟫)` for an orthonormal basis `e`
of the span (Gram–Schmidt), and the Hilbert–Schmidt norm of a rank-`p` compression is at most `√p‖S‖` (Bessel).

* `sum_sq_compress_le`: `∑ᵢⱼ |⟪eᵢ, S eⱼ⟫|² ≤ p a²` for orthonormal `e` (Bessel's inequality);
* `norm_sum_compress_mul_le`: `|∑ᵢⱼ ⟪eᵢ, S eⱼ⟫⟪eⱼ, T eᵢ⟫| ≤ p a b`;
* `linearIndependent_of_isUnit_det_gram`: a nonsingular Gram matrix has independent vectors;
* `trace_gram_inv_eq`: `tr(G⁻¹M_SG⁻¹M_T) = ∑ᵢⱼ ⟪eᵢ, S eⱼ⟫⟪eⱼ, T eᵢ⟫`, `e` the normalised Gram–Schmidt basis;
* `norm_trace_gram_inv_le`: the bound `|tr(G⁻¹M_SG⁻¹M_T)| ≤ p a b`.
-/

namespace GaussianLean.GramCompression

open Matrix InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {p : ℕ}

/-- Gram matrix `(⟪z_r, z_s⟫)`. -/
def gramC (z : Fin p → E) : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun r s => ⟪z r, z s⟫_ℂ

/-- Compressed operator matrix `(⟪z_r, S z_s⟫)`. -/
def gramOp (S : E →ₗ[ℂ] E) (z : Fin p → E) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun r s => ⟪z r, S (z s)⟫_ℂ

/-- **Bessel**: `∑ᵢⱼ |⟪eᵢ, S eⱼ⟫|² ≤ p a²` for an orthonormal family `e` and `‖Sx‖ ≤ a‖x‖`. -/
lemma sum_sq_compress_le {e : Fin p → E} (he : Orthonormal ℂ e) (S : E → E) {a : ℝ}
    (hS : ∀ x, ‖S x‖ ≤ a * ‖x‖) :
    ∑ i, ∑ j, ‖⟪e i, S (e j)⟫_ℂ‖ ^ 2 ≤ p * a ^ 2 := by
  rw [Finset.sum_comm]
  have hj : ∀ j, ∑ i, ‖⟪e i, S (e j)⟫_ℂ‖ ^ 2 ≤ a ^ 2 := fun j => by
    have h1 := he.sum_inner_products_le (s := Finset.univ) (x := S (e j))
    have h2 : ‖S (e j)‖ ≤ a := by simpa [he.1 j] using hS (e j)
    have h3 : ‖S (e j)‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  calc ∑ j, ∑ i, ‖⟪e i, S (e j)⟫_ℂ‖ ^ 2 ≤ ∑ _j : Fin p, a ^ 2 := Finset.sum_le_sum fun j _ => hj j
    _ = p * a ^ 2 := by simp

/-- `|∑ᵢⱼ ⟪eᵢ, S eⱼ⟫⟪eⱼ, T eᵢ⟫| ≤ p a b` (Cauchy–Schwarz over `(i,j)` and Bessel). -/
lemma norm_sum_compress_mul_le {e : Fin p → E} (he : Orthonormal ℂ e) (S T : E → E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : ∀ x, ‖S x‖ ≤ a * ‖x‖) (hT : ∀ x, ‖T x‖ ≤ b * ‖x‖) :
    ‖∑ i, ∑ j, ⟪e i, S (e j)⟫_ℂ * ⟪e j, T (e i)⟫_ℂ‖ ≤ p * a * b := by
  set X : Fin p × Fin p → ℝ := fun ij => ‖⟪e ij.1, S (e ij.2)⟫_ℂ‖
  set Y : Fin p × Fin p → ℝ := fun ij => ‖⟪e ij.2, T (e ij.1)⟫_ℂ‖
  have h1 : ‖∑ i, ∑ j, ⟪e i, S (e j)⟫_ℂ * ⟪e j, T (e i)⟫_ℂ‖ ≤ ∑ ij : Fin p × Fin p, X ij * Y ij := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
  have hX : ∑ ij : Fin p × Fin p, X ij ^ 2 ≤ p * a ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]; exact sum_sq_compress_le he S hS
  have hY : ∑ ij : Fin p × Fin p, Y ij ^ 2 ≤ p * b ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
    exact sum_sq_compress_le he T hT
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ X Y
  have h3 : Real.sqrt (∑ ij, X ij ^ 2) ≤ Real.sqrt p * a := by
    calc Real.sqrt (∑ ij, X ij ^ 2) ≤ Real.sqrt (p * a ^ 2) := Real.sqrt_le_sqrt hX
      _ = Real.sqrt p * a := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ha]
  have h4 : Real.sqrt (∑ ij, Y ij ^ 2) ≤ Real.sqrt p * b := by
    calc Real.sqrt (∑ ij, Y ij ^ 2) ≤ Real.sqrt (p * b ^ 2) := Real.sqrt_le_sqrt hY
      _ = Real.sqrt p * b := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hb]
  have h5 : Real.sqrt (∑ ij, X ij ^ 2) * Real.sqrt (∑ ij, Y ij ^ 2) ≤ (Real.sqrt p * a) * (Real.sqrt p * b) :=
    mul_le_mul h3 h4 (Real.sqrt_nonneg _) (by positivity)
  have h6 : (Real.sqrt p * a) * (Real.sqrt p * b) = p * a * b := by
    have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) p)
    calc (Real.sqrt p * a) * (Real.sqrt p * b) = (Real.sqrt p * Real.sqrt p) * a * b := by ring
      _ = p * a * b := by rw [this]
  linarith

/-- A nonsingular Gram matrix has linearly independent vectors. -/
lemma linearIndependent_of_isUnit_det_gram {z : Fin p → E} (hG : IsUnit (gramC z).det) :
    LinearIndependent ℂ z := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hinj := (Matrix.mulVec_injective_iff_isUnit (A := gramC z)).mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hG)
  have h0 : gramC z *ᵥ g = gramC z *ᵥ 0 := by
    ext r
    have h1 : ⟪z r, ∑ s, g s • z s⟫_ℂ = 0 := by rw [hg, inner_zero_right]
    have h2 : (gramC z *ᵥ g) r = ⟪z r, ∑ s, g s • z s⟫_ℂ := by
      rw [inner_sum]
      simp only [inner_smul_right, mulVec, dotProduct, gramC, of_apply]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [h2, h1, Matrix.mulVec_zero, Pi.zero_apply]
  have := hinj h0
  intro i; simpa using congrFun this i

/-- **Reduction to an orthonormal basis**: with `e` the normalised Gram–Schmidt basis of `z`,
`tr(G⁻¹M_SG⁻¹M_T) = ∑ᵢⱼ ⟪eᵢ, S eⱼ⟫⟪eⱼ, T eᵢ⟫`. -/
theorem trace_gram_inv_eq {z : Fin p → E} (hG : IsUnit (gramC z).det) (S T : E →ₗ[ℂ] E) :
    ∃ e : Fin p → E, Orthonormal ℂ e ∧
      trace ((gramC z)⁻¹ * gramOp S z * (gramC z)⁻¹ * gramOp T z) =
        ∑ i, ∑ j, ⟪e i, S (e j)⟫_ℂ * ⟪e j, T (e i)⟫_ℂ := by
  have hli := linearIndependent_of_isUnit_det_gram hG
  set e := gramSchmidtNormed ℂ z with he_def
  have he : Orthonormal ℂ e := gramSchmidtNormed_orthonormal hli
  refine ⟨e, he, ?_⟩
  -- coordinates `R a r = ⟪e a, z r⟫`, `z r = ∑ₐ R a r • e a`
  set R : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun a r => ⟪e a, z r⟫_ℂ with hR
  have hspan : ∀ r, z r ∈ Submodule.span ℂ (Set.range e) := fun r => by
    have h1 : Submodule.span ℂ (Set.range e) = Submodule.span ℂ (Set.range z) := by
      rw [he_def, span_gramSchmidtNormed_range, span_gramSchmidt]
    rw [h1]; exact Submodule.subset_span ⟨r, rfl⟩
  have hz : ∀ r, z r = ∑ a, R a r • e a := fun r => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan r)
    have hcR : ∀ a, R a r = c a := fun a => by
      simp only [hR, of_apply]; rw [← hc, he.inner_right_fintype]
    rw [← hc]; exact Finset.sum_congr rfl fun a _ => by rw [hcR]
  set B : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun a b => ⟪e a, S (e b)⟫_ℂ with hB
  set B' : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun a b => ⟪e a, T (e b)⟫_ℂ with hB'
  have hzl : ∀ r (y : E), ⟪z r, y⟫_ℂ = ∑ a, star (R a r) * ⟪e a, y⟫_ℂ := fun r y => by
    conv_lhs => rw [hz r]
    rw [sum_inner]; simp only [inner_smul_left]; rfl
  have hSz : ∀ (U : E →ₗ[ℂ] E) a s, ⟪e a, U (z s)⟫_ℂ = ∑ b, ⟪e a, U (e b)⟫_ℂ * R b s := fun U a s => by
    conv_lhs => rw [hz s]
    rw [map_sum, inner_sum]; simp only [map_smul, inner_smul_right]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hGR : gramC z = Rᴴ * R := by
    ext r s
    simp only [gramC, of_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [hzl r (z s)]; rfl
  have hMR : ∀ (U : E →ₗ[ℂ] E), gramOp U z = Rᴴ * (Matrix.of fun a b => ⟪e a, U (e b)⟫_ℂ) * R := fun U => by
    ext r s
    simp only [gramOp, of_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [hzl r (U (z s))]
    simp only [hSz U, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  have hdet : (gramC z).det = star R.det * R.det := by
    rw [hGR, det_mul, det_conjTranspose]
  have hRu : IsUnit R.det := by
    rw [hdet] at hG; exact isUnit_of_mul_isUnit_right hG
  have hRHu : IsUnit Rᴴ.det := by
    rw [det_conjTranspose]; exact hRu.star
  have hinv : (gramC z)⁻¹ = R⁻¹ * (Rᴴ)⁻¹ := by rw [hGR, Matrix.mul_inv_rev]
  have hGM : ∀ (U : E →ₗ[ℂ] E), (gramC z)⁻¹ * gramOp U z =
      R⁻¹ * (Matrix.of fun a b => ⟪e a, U (e b)⟫_ℂ) * R := fun U => by
    rw [hinv, hMR U]
    calc R⁻¹ * (Rᴴ)⁻¹ * (Rᴴ * (Matrix.of fun a b => ⟪e a, U (e b)⟫_ℂ) * R)
        = R⁻¹ * ((Rᴴ)⁻¹ * Rᴴ) * (Matrix.of fun a b => ⟪e a, U (e b)⟫_ℂ) * R := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hRHu, Matrix.mul_one]
  have hassoc : (gramC z)⁻¹ * gramOp S z * (gramC z)⁻¹ * gramOp T z =
      ((gramC z)⁻¹ * gramOp S z) * ((gramC z)⁻¹ * gramOp T z) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hGM S, hGM T]
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hRu
  have e1 : R⁻¹ * B * R * (R⁻¹ * B' * R) = R⁻¹ * (B * B' * R) := by
    calc R⁻¹ * B * R * (R⁻¹ * B' * R) = R⁻¹ * B * (R * R⁻¹) * B' * R := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (B * B' * R) := by rw [hRR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hRR, Matrix.mul_one]
  simp only [trace, diag, Matrix.mul_apply, hB, hB', of_apply]

/-- **The compression bound**: `|tr(G⁻¹M_SG⁻¹M_T)| ≤ p a b` for a nonsingular Gram matrix `G` of `p` vectors and
`‖S‖ ≤ a`, `‖T‖ ≤ b`. -/
theorem norm_trace_gram_inv_le {z : Fin p → E} (hG : IsUnit (gramC z).det) (S T : E →ₗ[ℂ] E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : ∀ x, ‖S x‖ ≤ a * ‖x‖) (hT : ∀ x, ‖T x‖ ≤ b * ‖x‖) :
    ‖trace ((gramC z)⁻¹ * gramOp S z * (gramC z)⁻¹ * gramOp T z)‖ ≤ p * a * b := by
  obtain ⟨e, he, heq⟩ := trace_gram_inv_eq hG S T
  rw [heq]; exact norm_sum_compress_mul_le he S T ha hb hS hT

end GaussianLean.GramCompression
