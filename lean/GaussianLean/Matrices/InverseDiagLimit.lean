import GaussianLean.Matrices.DecoupledInverse

/-!
# Limit of an inverse diagonal entry, coordinates not decoupled

For square matrices `M_N` with positive diagonal and `Δ_N M_N Δ_N → Γ` (`Δ_N = diag(M_{N,ii}^{-1/2})`), `Γ`
invertible:

* **`tendsto_inv_apply_mul`**: `(M_N⁻¹)_{jj} · M_{N,jj} → (Γ⁻¹)_{jj}` (no decoupling assumed; the decoupled
  case `(Γ⁻¹)_{jj} = 1` is `tendsto_inv_apply_mul_of_decoupled`);
* `inv_apply_self_of_posDef_col`: if `Γ` is positive definite, `Γ_{jj} = 1` and `Γ_{bj} = 0` for `b ≠ j`, then
  `(Γ⁻¹)_{jj} = 1`;
* `inv_diag_pos`: a positive definite matrix has a positive inverse diagonal.

General. No `sorry`, no `axiom`.
-/

open Filter Topology Matrix

namespace GaussianLean.DecoupledInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Inverse diagonal entry, general**: `(M_N⁻¹)_{jj} M_{N,jj} → (Γ⁻¹)_{jj}`. -/
theorem tendsto_inv_apply_mul {α : Type*} {l : Filter α} {M : α → Matrix ι ι ℝ}
    {Γ : Matrix ι ι ℝ} (hpos : ∀ᶠ n in l, ∀ i, 0 < M n i i) (hA : Tendsto (fun n => normalize (M n)) l (𝓝 Γ))
    (hΓ : Γ.det ≠ 0) (j : ι) :
    Tendsto (fun n => (M n)⁻¹ j j * M n j j) l (𝓝 (Γ⁻¹ j j)) :=
  (tendsto_inv_apply hA hΓ j j).congr' (hpos.mono fun n hn => by
    rw [normalized_inv_apply_self _ hn, mul_comm])

/-- A positive definite matrix has a positive inverse diagonal. -/
theorem inv_diag_pos {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (j : ι) : 0 < Γ⁻¹ j j :=
  hΓ.inv.diag_pos

/-- Unit column of a positive definite matrix gives a unit inverse diagonal entry. -/
theorem inv_apply_self_of_posDef_col {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (j : ι) (hjj : Γ j j = 1)
    (hoff : ∀ b, b ≠ j → Γ b j = 0) : Γ⁻¹ j j = 1 :=
  inv_apply_self_of_col Γ (isUnit_iff_ne_zero.2 hΓ.det_pos.ne') j fun b => by
    by_cases hb : b = j
    · subst hb; simp [hjj]
    · simp [hb, hoff b hb]

end GaussianLean.DecoupledInverse
