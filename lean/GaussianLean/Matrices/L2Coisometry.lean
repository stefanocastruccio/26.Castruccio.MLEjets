import GaussianLean.Matrices.L2Compression

/-!
# Compressions of an orthonormal family by a co-isometry

For an orthonormal family `φ₁,…,φ_m` in `L²(ν)` and a `k × m` matrix `Q` with `QQᵀ = I` (a co-isometry), the family
`(Qφ)ᵢ = ∑ₗ Qᵢₗφₗ` is again orthonormal, spans a `k`-dimensional subspace of `V = span φ`, and

* `l2Mat_coMap`: `l2Mat ν (Qφ) g = Q (l2Mat ν φ g) Qᵀ` whenever every `gφₐφ_b` is integrable;
* `chrW_coMap_le`: `Π_{Qφ}(x,x) ≤ Π_φ(x,x)` pointwise (the Christoffel weight of a subspace is smaller);
* `L2Ortho.coMap`: orthonormality of `Qφ`;
* `integrable_chrW`, `aestronglyMeasurable_chrW`: the Christoffel weight of an orthonormal family is integrable.

This is the `L²` form of the contrasts of REML: the contrast data `Aᵀy` are whitened by the compressed family.
-/

namespace GaussianLean.L2Compression

open MeasureTheory Matrix

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {k m : ℕ}

/-- The compressed family `(Qφ)ᵢ = ∑ₗ Qᵢₗφₗ`. -/
def coMap (Q : Matrix (Fin k) (Fin m) ℝ) (φ : Fin m → X → ℝ) : Fin k → X → ℝ :=
  fun i x => ∑ l, Q i l * φ l x

/-- **`l2Mat ν (Qφ) g = Q (l2Mat ν φ g) Qᵀ`** when every `gφₐφ_b` is integrable. -/
theorem l2Mat_coMap (Q : Matrix (Fin k) (Fin m) ℝ) (φ : Fin m → X → ℝ) {g : X → ℝ}
    (hint : ∀ a b, Integrable (fun x => g x * (φ a x * φ b x)) ν) :
    l2Mat ν (coMap Q φ) g = Q * l2Mat ν φ g * Qᵀ := by
  ext i l
  simp only [l2Mat, coMap, of_apply]
  have hexp : ∀ x, g x * ((∑ a, Q i a * φ a x) * ∑ b, Q l b * φ b x) =
      ∑ b, ∑ a, Q i a * Q l b * (g x * (φ a x * φ b x)) := fun x => by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => (hint a b).const_mul _]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun a _ => (hint a b).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul]; ring

/-- `(Qᵀw)·(Qᵀw) = w·w` for `QQᵀ = I`. -/
lemma dot_transpose_mulVec_coiso {Q : Matrix (Fin k) (Fin m) ℝ} (hQ : Q * Qᵀ = 1) (w : Fin k → ℝ) :
    (Qᵀ *ᵥ w) ⬝ᵥ (Qᵀ *ᵥ w) = w ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hQ, one_mulVec]

/-- `|Qv|² ≤ |v|²` for `QQᵀ = I`. -/
lemma dot_mulVec_coiso_le {Q : Matrix (Fin k) (Fin m) ℝ} (hQ : Q * Qᵀ = 1) (v : Fin m → ℝ) :
    (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) ≤ v ⬝ᵥ v := by
  set w := Q *ᵥ v
  have h1 : v ⬝ᵥ (Qᵀ *ᵥ w) = w ⬝ᵥ w := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have h0 : 0 ≤ (v - Qᵀ *ᵥ w) ⬝ᵥ (v - Qᵀ *ᵥ w) := by
    simp only [dotProduct, ← sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : (v - Qᵀ *ᵥ w) ⬝ᵥ (v - Qᵀ *ᵥ w) = v ⬝ᵥ v - 2 * (v ⬝ᵥ (Qᵀ *ᵥ w)) + (Qᵀ *ᵥ w) ⬝ᵥ (Qᵀ *ᵥ w) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (Qᵀ *ᵥ w) v]; ring
  rw [e, h1, dot_transpose_mulVec_coiso hQ] at h0
  linarith

/-- **The Christoffel weight of the compressed family is smaller**: `Π_{Qφ}(x,x) ≤ Π_φ(x,x)`. -/
theorem chrW_coMap_le {Q : Matrix (Fin k) (Fin m) ℝ} (hQ : Q * Qᵀ = 1) (φ : Fin m → X → ℝ) (x : X) :
    chrW (coMap Q φ) x ≤ chrW φ x := by
  have h := dot_mulVec_coiso_le hQ (fun l => φ l x)
  simpa [chrW, coMap, dotProduct, mulVec, sq] using h

/-- `Π_φ` is a.e. strongly measurable for an orthonormal family. -/
lemma aestronglyMeasurable_chrW {φ : Fin m → X → ℝ} (hφ : L2Ortho ν φ) :
    AEStronglyMeasurable (chrW φ) ν := by
  unfold chrW
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hφ.memLp i).aestronglyMeasurable.pow 2

/-- `Π_φ` is integrable for an orthonormal family (`∫Π_φ = m`). -/
lemma integrable_chrW {φ : Fin m → X → ℝ} (hφ : L2Ortho ν φ) : Integrable (chrW φ) ν := by
  unfold chrW
  exact integrable_finsetSum _ fun i _ => (hφ.memLp i).integrable_sq

/-- **Orthonormality of the compressed family**. -/
theorem L2Ortho.coMap {φ : Fin m → X → ℝ} (hφ : L2Ortho ν φ) {Q : Matrix (Fin k) (Fin m) ℝ}
    (hQ : Q * Qᵀ = 1) : L2Ortho ν (GaussianLean.L2Compression.coMap Q φ) where
  memLp i := by
    unfold GaussianLean.L2Compression.coMap
    have := memLp_finsetSum' Finset.univ fun l _ => (hφ.memLp l).const_mul (Q i l)
    convert this using 1; ext x; simp
  orth i l := by
    have hint : ∀ a b, Integrable (fun x => (fun _ => (1 : ℝ)) x * (φ a x * φ b x)) ν := fun a b => by
      simp only [one_mul]; exact (hφ.memLp a).integrable_mul (hφ.memLp b)
    have h1 : l2Mat ν φ (fun _ => (1 : ℝ)) = 1 := by
      ext a b; simp only [l2Mat, of_apply, one_mul]; rw [hφ.orth a b, Matrix.one_apply]
    have h := congrFun (congrFun (l2Mat_coMap Q φ hint) i) l
    rw [h1, Matrix.mul_one, hQ] at h
    simpa [l2Mat, Matrix.one_apply] using h

end GaussianLean.L2Compression
