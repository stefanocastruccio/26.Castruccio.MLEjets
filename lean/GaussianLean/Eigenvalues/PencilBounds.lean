import GaussianLean.Eigenvalues.Ostrowski

/-!
# Generalized eigenvalues from quadratic-form comparisons; kernels of low-rank matrices

Moved from `MLEJets.AffinityEigen` and `MLEJets.FarContrast` (general part):
* `mu_le_of_quad`: if `xᵀ A_g x ≤ c xᵀ A₀ x` for all `x` and `B` diagonalizes the pencil (`B A₀ Bᵀ = 1`,
  `B A_g Bᵀ = diag μ`), every `μᵢ ≤ c`;
* `smul_diag_sub`: `a • diag d - b • diag e = diag (a d - b e)`;
* `finrank_ker_inf`: two `p × p` matrices of rank `≤ r` have kernels meeting in codimension `≤ 2r`.
-/

namespace GaussianLean

open Matrix Module Submodule Finset

variable {n : ℕ}

/-! ### Generalized eigenvalues bounded by a quadratic-form comparison -/

/-- If `xᵀ A_g x ≤ c xᵀ A₀ x` for all `x`, every generalized eigenvalue of `(A₀, A_g)` is `≤ c`. -/
lemma mu_le_of_quad (A₀ Ag B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (mu : Fin n → ℝ)
    (h₀ : B * A₀ * Bᵀ = 1) (hg : B * Ag * Bᵀ = diagonal mu) (c : ℝ)
    (hq : ∀ x, x ⬝ᵥ Ag *ᵥ x ≤ c * (x ⬝ᵥ A₀ *ᵥ x)) (i : Fin n) : mu i ≤ c := by
  set x := (coordEquiv B hB).symm (Pi.single i 1)
  have h := pencil_form A₀ Ag B hB mu h₀ hg c x
  simp only [x, LinearEquiv.apply_symm_apply] at h
  have hs : ∑ j, (mu j - c) * ((Pi.single i (1 : ℝ) : Fin n → ℝ) j) ^ 2 = mu i - c := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]; simp
  rw [hs, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  have := hq x
  linarith


/-- `a • diag d - b • diag e = diag (a d - b e)`. -/
lemma smul_diag_sub (a b : ℝ) (d e : Fin n → ℝ) :
    a • diagonal d - b • diagonal e = diagonal fun i => a * d i - b * e i := by
  ext i j; by_cases h : i = j <;> simp [diagonal_apply, h]


/-- Two matrices of rank `≤ r` each: the intersection of their kernels has codimension `≤ 2r`. -/
lemma finrank_ker_inf {p : ℕ} (M N : Matrix (Fin p) (Fin p) ℝ) (r : ℕ) (hM : M.rank ≤ r) (hN : N.rank ≤ r) :
    p ≤ finrank ℝ (LinearMap.ker M.mulVecLin ⊓ LinearMap.ker N.mulVecLin : Submodule ℝ (Fin p → ℝ)) + 2 * r := by
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [finrank_range_mulVecLin, Module.finrank_fin_fun] at h1 h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker M.mulVecLin) (LinearMap.ker N.mulVecLin)
  have h4 := Submodule.finrank_le (LinearMap.ker M.mulVecLin ⊔ LinearMap.ker N.mulVecLin)
  rw [Module.finrank_fin_fun] at h4
  omega


end GaussianLean
