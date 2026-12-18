import GaussianLean.Eigenvalues.SubPencil

/-!
# Rank facts for selections of rows and projections

* `rank_add_le'`: `rank(X + Y) ≤ rank X + rank Y`;
* `rank_eq_of_vecMul_injective`: a matrix with independent rows has rank equal to its number of rows;
* `exists_sel_vecMul_injective`: some `rank B` rows of `B` are linearly independent (a selection `selMatrix e`);
* `rank_le_of_mul_transpose_eq_zero`: `Q Cᵀ = 0` with `C` of independent rows (`n'` of them) gives `rank Q ≤ n - n'`;
* `rank_proj_cov_sub_le`: with `P = 1 - Q`, `rank(WPΣ(WP)ᵀ - WΣWᵀ) ≤ 2 rank Q`.
-/

namespace GaussianLean

open Matrix Module

variable {m k : ℕ}

/-- `rank(X + Y) ≤ rank X + rank Y`. -/
theorem rank_add_le' (X Y : Matrix (Fin m) (Fin k) ℝ) : (X + Y).rank ≤ X.rank + Y.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  have h : LinearMap.range (X + Y).mulVecLin ≤ LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- Independent rows: `rank W = m`. -/
theorem rank_eq_of_vecMul_injective {W : Matrix (Fin m) (Fin k) ℝ} (hW : Function.Injective W.vecMul) :
    W.rank = m := by
  rw [← Matrix.finrank_span_range_row]
  exact (finrank_span_eq_card (Matrix.vecMul_injective_iff.1 hW)).trans (Fintype.card_fin m)

/-- **Selection of independent rows**: `rank B` rows of `B` are linearly independent. -/
theorem exists_sel_vecMul_injective (B : Matrix (Fin m) (Fin k) ℝ) :
    ∃ (m' : ℕ) (e : Fin m' → Fin m), Function.Injective e ∧ m' = B.rank ∧
      Function.Injective (selMatrix e * B).vecMul := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent'.{0} ℝ (fun i => B i)
  have : Finite κ := Finite.of_injective a ha
  let _ := Fintype.ofFinite κ
  set eq := Fintype.equivFin κ
  refine ⟨Fintype.card κ, a ∘ eq.symm, ha.comp eq.symm.injective, ?_, ?_⟩
  · rw [← Matrix.finrank_span_range_row]
    have : Set.range B.row = Set.range (fun i => B i) := rfl
    rw [this, ← hspan, finrank_span_eq_card hli]
  · rw [Matrix.vecMul_injective_iff]
    have hrow : (fun i => (selMatrix (a ∘ eq.symm) * B) i) = ((fun i => B i) ∘ a) ∘ eq.symm := by
      funext i j
      simp [selMatrix, Matrix.mul_apply]
    change LinearIndependent ℝ (fun i => (selMatrix (a ∘ eq.symm) * B) i)
    rw [hrow]
    exact hli.comp _ eq.symm.injective

/-- `Q Cᵀ = 0` with `C` (`n'` independent rows) gives `rank Q ≤ n - n'`. -/
theorem rank_le_of_mul_transpose_eq_zero {n n' : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n') (Fin n) ℝ)
    (hC : Function.Injective C.vecMul) (hQ : Q * Cᵀ = 0) : Q.rank ≤ n - n' := by
  have h1 := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  have h2 : LinearMap.range Cᵀ.mulVecLin ≤ LinearMap.ker Q.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQ,
      Matrix.zero_mulVec]
  have h3 : finrank ℝ (LinearMap.range Cᵀ.mulVecLin) = n' := by
    have := rank_eq_of_vecMul_injective hC
    rw [← Matrix.rank_transpose] at this
    rw [Matrix.finrank_range_mulVecLin]; exact this
  have h4 := Submodule.finrank_mono h2
  rw [Module.finrank_fin_fun] at h1
  rw [← Matrix.finrank_range_mulVecLin]
  omega

/-- With `P = 1 - Q`: `rank(WPΣ(WP)ᵀ - WΣWᵀ) ≤ 2 rank Q` (the two covariances of `WPY`, `WY` differ by low rank). -/
theorem rank_proj_cov_sub_le {n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (S Q : Matrix (Fin n) (Fin n) ℝ) :
    ((W * (1 - Q)) * S * (W * (1 - Q))ᵀ - W * S * Wᵀ).rank ≤ 2 * Q.rank := by
  have e : (W * (1 - Q)) * S * (W * (1 - Q))ᵀ - W * S * Wᵀ =
      (W * Q) * (-(S * (1 - Qᵀ) * Wᵀ)) + (W * S) * (Qᵀ * (-Wᵀ)) := by
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
    abel
  rw [e]
  refine (rank_add_le' _ _).trans ?_
  have h1 : ((W * Q) * (-(S * (1 - Qᵀ) * Wᵀ))).rank ≤ Q.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have h2 : ((W * S) * (Qᵀ * (-Wᵀ))).rank ≤ Q.rank :=
    (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_transpose Q).le)
  omega

end GaussianLean
