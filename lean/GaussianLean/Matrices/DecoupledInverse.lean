import Mathlib

/-!
# Inverse diagonal entry of a decoupled coordinate

For square matrices `M_N` with positive diagonal, write `Δ_N = diag(M_{N,ii}^{-1/2})` and
`A_N = Δ_N M_N Δ_N` (the normalized matrix, unit diagonal). If `A_N → Γ` with `Γ` invertible and
`Γ_{bj} = 0` for `b ≠ j` (coordinate `j` decouples), then

  `(M_N⁻¹)_{jj} · M_{N,jj} → 1`,

i.e. the inverse-matrix bound for coordinate `j` with the others estimated is asymptotically the inverse diagonal
`M_{N,jj}⁻¹`.

* `inv_apply_self_of_col`: `Γ_{bj} = δ_{bj}` and `Γ` invertible give `(Γ⁻¹)_{jj} = 1`;
* `tendsto_inv_apply`: `A_N → Γ`, `Γ` invertible ⟹ `(A_N⁻¹)_{ik} → (Γ⁻¹)_{ik}` (adjugate formula);
* `normalized_inv_apply_self`: `(Δ M Δ)⁻¹_{jj} = M_{jj} (M⁻¹)_{jj}`;
* **`tendsto_inv_apply_mul_of_decoupled`**: the statement above.

General. No `sorry`, no `axiom`.
-/

open Filter Topology Matrix

namespace GaussianLean.DecoupledInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalized matrix `Δ M Δ`, `Δ = diag(M_ii^{-1/2})`. -/
noncomputable def normalize (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => (Real.sqrt (M i i))⁻¹) * M * diagonal (fun i => (Real.sqrt (M i i))⁻¹)

lemma normalize_apply (M : Matrix ι ι ℝ) (i k : ι) :
    normalize M i k = (Real.sqrt (M i i))⁻¹ * M i k * (Real.sqrt (M k k))⁻¹ := by
  simp [normalize, diagonal_mul, mul_diagonal]

lemma normalize_apply_self (M : Matrix ι ι ℝ) {i : ι} (hi : 0 < M i i) : normalize M i i = 1 := by
  rw [normalize_apply]
  have h := Real.sqrt_pos.2 hi
  have h2 := Real.mul_self_sqrt hi.le
  field_simp
  linarith

/-- `Γ_{bj} = δ_{bj}` and `Γ` invertible give `(Γ⁻¹)_{jj} = 1`. -/
theorem inv_apply_self_of_col (Γ : Matrix ι ι ℝ) (hΓ : IsUnit Γ.det) (j : ι)
    (hcol : ∀ b, Γ b j = if b = j then 1 else 0) : Γ⁻¹ j j = 1 := by
  have hc : Γ *ᵥ (Pi.single j 1) = Pi.single j 1 := by
    funext b
    simp [mulVec, dotProduct, Pi.single_apply, hcol b]
  have : Γ⁻¹ *ᵥ (Pi.single j 1) = Pi.single j 1 := by
    conv_lhs => rw [← hc]
    rw [mulVec_mulVec, nonsing_inv_mul _ hΓ, one_mulVec]
  have h := congrFun this j
  simpa [mulVec, dotProduct, Pi.single_apply] using h

/-- Entries of the inverse are continuous at an invertible matrix. -/
theorem tendsto_inv_apply {α : Type*} {l : Filter α} {A : α → Matrix ι ι ℝ} {Γ : Matrix ι ι ℝ}
    (hA : Tendsto A l (𝓝 Γ)) (hΓ : Γ.det ≠ 0) (i k : ι) :
    Tendsto (fun n => (A n)⁻¹ i k) l (𝓝 (Γ⁻¹ i k)) := by
  have hdet : Tendsto (fun n => (A n).det) l (𝓝 Γ.det) :=
    ((continuous_id.matrix_det).tendsto Γ).comp hA
  have hadj : Tendsto (fun n => (A n).adjugate i k) l (𝓝 (Γ.adjugate i k)) := by
    have := ((continuous_id.matrix_adjugate).tendsto Γ).comp hA
    exact ((continuous_apply k).comp (continuous_apply i)).continuousAt.tendsto.comp this
  have h := (hdet.inv₀ hΓ).mul hadj
  simp only [inv_def, Ring.inverse_eq_inv']
  exact h

/-- `(Δ M Δ)⁻¹_{jj} = M_{jj} (M⁻¹)_{jj}` for a positive diagonal. -/
theorem normalized_inv_apply_self (M : Matrix ι ι ℝ) (hpos : ∀ i, 0 < M i i) (j : ι) :
    (normalize M)⁻¹ j j = M j j * M⁻¹ j j := by
  set δ : ι → ℝ := fun i => (Real.sqrt (M i i))⁻¹
  set δ' : ι → ℝ := fun i => Real.sqrt (M i i)
  have hδ : ∀ i, δ' i * δ i = 1 := fun i => mul_inv_cancel₀ (Real.sqrt_pos.2 (hpos i)).ne'
  have hDinv : (diagonal δ)⁻¹ = diagonal δ' := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact hδ i
  rw [normalize, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hDinv]
  simp only [mul_diagonal, diagonal_mul]
  simp only [δ']
  have hs := Real.mul_self_sqrt (hpos j).le
  linear_combination (M⁻¹ j j) * hs

/-- **Decoupled coordinate**: if `Δ_N M_N Δ_N → Γ` (`M_{N,ii} > 0` eventually), `Γ` invertible and
`Γ_{bj} = 0` for `b ≠ j`, then `(M_N⁻¹)_{jj} · M_{N,jj} → 1`. -/
theorem tendsto_inv_apply_mul_of_decoupled {α : Type*} {l : Filter α} {M : α → Matrix ι ι ℝ}
    {Γ : Matrix ι ι ℝ} (hpos : ∀ᶠ n in l, ∀ i, 0 < M n i i) (hA : Tendsto (fun n => normalize (M n)) l (𝓝 Γ))
    (hΓ : Γ.det ≠ 0) (j : ι) (hoff : ∀ b, b ≠ j → Γ b j = 0) :
    Tendsto (fun n => (M n)⁻¹ j j * M n j j) l (𝓝 1) := by
  rcases l.eq_or_neBot with hl | hl
  · subst hl; exact tendsto_bot
  have hjj : Γ j j = 1 := by
    have h1 : Tendsto (fun n => normalize (M n) j j) l (𝓝 (Γ j j)) :=
      (hA.apply_nhds j).apply_nhds j
    have h2 : Tendsto (fun n => normalize (M n) j j) l (𝓝 1) :=
      tendsto_const_nhds.congr' (hpos.mono fun n hn => (normalize_apply_self _ (hn j)).symm)
    exact tendsto_nhds_unique h1 h2
  have hcol : ∀ b, Γ b j = if b = j then 1 else 0 := fun b => by
    split_ifs with h
    · rw [h, hjj]
    · exact hoff b h
  have hinv := inv_apply_self_of_col Γ (isUnit_iff_ne_zero.2 hΓ) j hcol
  have h := tendsto_inv_apply hA hΓ j j
  rw [hinv] at h
  refine h.congr' (hpos.mono fun n hn => ?_)
  rw [normalized_inv_apply_self _ hn, mul_comm]

end GaussianLean.DecoupledInverse
