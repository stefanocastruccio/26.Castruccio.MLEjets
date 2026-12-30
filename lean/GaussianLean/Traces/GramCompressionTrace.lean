import Mathlib
import GaussianLean.Traces.TraceRepresentation
import GaussianLean.ComparisonOperator.MulOp

/-!
# Traces of Gram-matrix products as traces of compressed operators

For linearly independent vectors `x_1, …, x_n` of a real Hilbert space spanning `K`, with Gram matrix
`G_{st} = ⟪x_s, x_t⟫` and, for bounded operators `A`, `B`, `M_A = (⟪A x_s, x_t⟫)_{st}`:

* `trace_gram_eq_trace_compression`: `tr(G⁻¹ M_A G⁻¹ M_B) = tr_K(P_K A P_K · P_K B P_K)`, the trace of the
  finite-rank operator `A Π B Π` (`Π = P_K`), i.e. `tr(A Π B Π)`.

This is the operator form of `trace_rep` (no symmetry of `A`, `B` is needed).
-/

noncomputable section
set_option autoImplicit false

namespace GaussianLean

open Matrix
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Gram traces as operator traces.** `tr(G⁻¹M_AG⁻¹M_B) = tr_K((P_KAP_K)(P_KBP_K))`. -/
theorem trace_gram_eq_trace_compression {n : ℕ} {x : Fin n → E} (hx : LinearIndependent ℝ x)
    (K : Submodule ℝ E) [FiniteDimensional ℝ K] (hK : K = Submodule.span ℝ (Set.range x)) (A B : E →L[ℝ] E) :
    ((Matrix.of fun s t => ⟪x s, x t⟫_ℝ)⁻¹ * (Matrix.of fun s t => ⟪A (x s), x t⟫_ℝ) *
        (Matrix.of fun s t => ⟪x s, x t⟫_ℝ)⁻¹ * (Matrix.of fun s t => ⟪B (x s), x t⟫_ℝ)).trace =
      LinearMap.trace ℝ K ((compression K A ∘L compression K B : K →L[ℝ] K) : K →ₗ[ℝ] K) := by
  set G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun s t => ⟪x s, x t⟫_ℝ with hGdef
  have hrank : Module.finrank ℝ K = n := by
    subst hK; simpa using finrank_span_eq_card hx
  let φ : OrthonormalBasis (Fin n) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hrank)
  have hmem : ∀ s, x s ∈ K := fun s => hK ▸ Submodule.subset_span (Set.mem_range_self s)
  let Bm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i s => ⟪((φ i : K) : E), x s⟫_ℝ
  let N : (E →L[ℝ] E) → Matrix (Fin n) (Fin n) ℝ :=
    fun T => Matrix.of fun i k => ⟪T ((φ i : K) : E), ((φ k : K) : E)⟫_ℝ
  have hexp : ∀ s, x s = ∑ i, Bm i s • ((φ i : K) : E) := by
    intro s
    have h2 := congrArg Subtype.val (φ.sum_repr' ⟨x s, hmem s⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Bm, Submodule.coe_inner]
  have hG : G = Bmᵀ * Bm := by
    ext s t
    have h := φ.sum_inner_mul_inner (⟨x s, hmem s⟩ : K) ⟨x t, hmem t⟩
    simp only [Submodule.coe_inner] at h
    simp only [G, Bm, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (x s)]
  have hM : ∀ T : E →L[ℝ] E, (Matrix.of fun s t => ⟪T (x s), x t⟫_ℝ) = Bmᵀ * N T * Bm := by
    intro T
    ext s t
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, N]
    conv_lhs => rw [hexp s, hexp t]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hGdet : G.det ≠ 0 := by
    have hpd := Matrix.posDef_gram_of_linearIndependent (𝕜 := ℝ) hx
    have : G = Matrix.gram ℝ x := by
      ext s t; simp [G, Matrix.gram]
    rw [this]; exact hpd.det_pos.ne'
  have hBdet : IsUnit Bm.det := by
    rw [hG, Matrix.det_mul, Matrix.det_transpose] at hGdet
    exact isUnit_iff_ne_zero.2 (fun h => hGdet (by rw [h, mul_zero]))
  have hBt : IsUnit Bmᵀ.det := by rwa [Matrix.det_transpose]
  have hPi : Bm * (Bmᵀ * Bm)⁻¹ * Bmᵀ = 1 := by
    rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBdet, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hBt]
  rw [hG, hM A, hM B, trace_rep Bm (N A) (N B), hPi, Matrix.mul_one, Matrix.mul_one]
  -- the operator side, in the basis `φ`
  have hmat : ∀ T : E →L[ℝ] E,
      LinearMap.toMatrix φ.toBasis φ.toBasis ((compression K T : K →L[ℝ] K) : K →ₗ[ℝ] K) = (N T)ᵀ := by
    intro T
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.coe_toBasis]
    simp only [ContinuousLinearMap.coe_coe, Matrix.transpose_apply, N, Matrix.of_apply]
    rw [real_inner_comm, inner_compression]
  have hcomp : ((compression K A ∘L compression K B : K →L[ℝ] K) : K →ₗ[ℝ] K) =
      ((compression K A : K →L[ℝ] K) : K →ₗ[ℝ] K) ∘ₗ ((compression K B : K →L[ℝ] K) : K →ₗ[ℝ] K) := rfl
  rw [LinearMap.trace_eq_matrix_trace ℝ φ.toBasis, hcomp, LinearMap.toMatrix_comp φ.toBasis φ.toBasis φ.toBasis,
    hmat, hmat, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]

end GaussianLean
