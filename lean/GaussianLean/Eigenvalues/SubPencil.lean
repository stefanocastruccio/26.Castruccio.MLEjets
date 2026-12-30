import GaussianLean.Eigenvalues.Pencil

/-!
# Principal sub-pencils (`lem:lk-pencil`(ii), counting form)

Dropping coordinates: if `P` selects `m'` of the `m` coordinates (`P i j = 1` iff `j = e i`, `e` injective), the generalized
eigenvalues `μ'` of the principal sub-pencil `(P A₀ Pᵀ, P A_g Pᵀ)` satisfy, for every `t`,
`#{μ'ᵢ ≥ t} ≤ #{μᵢ ≥ t} ≤ #{μ'ᵢ ≥ t} + (m - m')`.
-/

namespace GaussianLean

open Matrix Module Submodule Finset

variable {m m' : ℕ}

/-- The selection matrix of a map of indices (any index types): `P i j = 1` iff `j = e i`. -/
def selMatrix {ι' ι : Type*} [DecidableEq ι] (e : ι' → ι) : Matrix ι' ι ℝ := fun i j => if e i = j then 1 else 0

/-- `P A Pᵀ = A.submatrix e e` (any index types). -/
lemma selMatrix_mul_mul {ι' ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι' → ι) (A : Matrix ι ι ℝ) :
    selMatrix e * A * (selMatrix e)ᵀ = A.submatrix e e := by
  ext a b
  simp [selMatrix, Matrix.mul_apply, transpose_apply]

lemma selMatrix_transpose_mulVec_apply (e : Fin m' → Fin m) (he : Function.Injective e) (x : Fin m' → ℝ) (i : Fin m') :
    ((selMatrix e)ᵀ *ᵥ x) (e i) = x i := by
  simp only [mulVec, dotProduct, transpose_apply, selMatrix]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [he.ne hb]
  · simp

lemma selMatrix_transpose_injective (e : Fin m' → Fin m) (he : Function.Injective e) :
    Function.Injective (Matrix.toLin' (selMatrix e)ᵀ) := by
  intro x y hxy
  funext i
  have := congrFun hxy (e i)
  simp only [Matrix.toLin'_apply] at this
  rwa [selMatrix_transpose_mulVec_apply e he, selMatrix_transpose_mulVec_apply e he] at this

/-- The quadratic form of a principal submatrix is the form of the full matrix at the extended vector. -/
lemma quad_sub (A : Matrix (Fin m) (Fin m) ℝ) (e : Fin m' → Fin m) (x : Fin m' → ℝ) :
    x ⬝ᵥ (selMatrix e * A * (selMatrix e)ᵀ) *ᵥ x = ((selMatrix e)ᵀ *ᵥ x) ⬝ᵥ A *ᵥ ((selMatrix e)ᵀ *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

lemma finrank_map_inj {p q : ℕ} (L : (Fin p → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (hL : Function.Injective L)
    (W : Submodule ℝ (Fin p → ℝ)) : finrank ℝ (W.map L) = finrank ℝ W :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective L hL W)).symm

open Classical in
/-- **Sub-pencil, counting form.** -/
theorem subpencil_counts (A₀ Ag B : Matrix (Fin m) (Fin m) ℝ) (hB : IsUnit B) (mu : Fin m → ℝ)
    (h₀ : B * A₀ * Bᵀ = 1) (hg : B * Ag * Bᵀ = diagonal mu)
    (e : Fin m' → Fin m) (he : Function.Injective e)
    (B' : Matrix (Fin m') (Fin m') ℝ) (hB' : IsUnit B') (mu' : Fin m' → ℝ)
    (h₀' : B' * (selMatrix e * A₀ * (selMatrix e)ᵀ) * B'ᵀ = 1)
    (hg' : B' * (selMatrix e * Ag * (selMatrix e)ᵀ) * B'ᵀ = diagonal mu') (t : ℝ) :
    (univ.filter fun i => t ≤ mu' i).card ≤ (univ.filter fun i => t ≤ mu i).card ∧
    (univ.filter fun i => t ≤ mu i).card ≤ (univ.filter fun i => t ≤ mu' i).card + (m - m') := by
  set L := Matrix.toLin' (selMatrix e)ᵀ
  have hL : Function.Injective L := selMatrix_transpose_injective e he
  have hLx : ∀ x, L x = (selMatrix e)ᵀ *ᵥ x := fun x => by
    simp [L]; rw [Matrix.mulVec_transpose]
  -- pencil forms
  have qform : ∀ x : Fin m' → ℝ, ∑ i, (mu' i - t) * (coordEquiv B' hB' x i) ^ 2 =
      ∑ i, (mu i - t) * (coordEquiv B hB (L x) i) ^ 2 := by
    intro x
    rw [← pencil_form _ _ B' hB' mu' h₀' hg' t x, ← pencil_form A₀ Ag B hB mu h₀ hg t (L x), hLx]
    rw [show selMatrix e * Ag * (selMatrix e)ᵀ - t • (selMatrix e * A₀ * (selMatrix e)ᵀ) =
      selMatrix e * (Ag - t • A₀) * (selMatrix e)ᵀ by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]]
    exact quad_sub (Ag - t • A₀) e x
  constructor
  · obtain ⟨W, hWdim, hW⟩ := exists_nonneg_subspace (coordEquiv B' hB') (fun i => mu' i - t)
    have hmap : ∀ y ∈ W.map L, 0 ≤ ∑ i, (mu i - t) * (coordEquiv B hB y i) ^ 2 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      rw [← qform x]; exact hW x hx
    have := finrank_le_card_nonneg (coordEquiv B hB) (fun i => mu i - t) (W.map L) hmap
    rw [finrank_map_inj L hL W, hWdim] at this
    simpa [sub_nonneg] using this
  · obtain ⟨W, hWdim, hW⟩ := exists_nonneg_subspace (coordEquiv B hB) (fun i => mu i - t)
    set W' := W.comap L
    have hW' : ∀ x ∈ W', 0 ≤ ∑ i, (mu' i - t) * (coordEquiv B' hB' x i) ^ 2 := by
      intro x hx; rw [qform x]; exact hW (L x) hx
    have h1 := finrank_le_card_nonneg (coordEquiv B' hB') (fun i => mu' i - t) W' hW'
    have hmc : W'.map L = W ⊓ LinearMap.range L := by
      rw [Submodule.map_comap_eq, inf_comm]
    have h2 : finrank ℝ W' = finrank ℝ ↥(W ⊓ LinearMap.range L) := by
      rw [← hmc, finrank_map_inj L hL W']
    have h3 : finrank ℝ (LinearMap.range L) = m' := by
      rw [LinearMap.finrank_range_of_inj hL, Module.finrank_fin_fun]
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.range L)
    have h5 := Submodule.finrank_le (W ⊔ LinearMap.range L)
    simp only [Module.finrank_fin_fun] at h5
    simp only [sub_nonneg] at hWdim h1
    omega

end GaussianLean
