import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Model coordinates: completing an orthonormal family to coordinates for finitely many vectors

Let `H` be a complex inner product space, `φ : Fin n → H` orthonormal and `Q : κ → H` finitely many vectors.
Then there are `M'` and coordinates `ũ_k ∈ ℂ^{n} ⊕ ℂ^{M'}` with
* `⟨ũ_k, ũ_l⟩ = ⟪Q_k, Q_l⟫` (`star ũ_k ⬝ ũ_l`), and
* for all coefficient vectors `u_k ∈ ℂ^n` and `c`, `‖∑_k c_k((u_k, 0) − ũ_k)‖² = ‖∑_k c_k(∑_i u_k(i)φ_i − Q_k)‖²`.

The extra coordinates are those of an orthonormal basis of the span of the components of the `Q_k` orthogonal
to `φ`. This is the step "the model vectors `ũ_k` live in `ℂ^{T'} ⊕ ℂ^{M'}` with Gram `G̃`" of Construction 2
(`sec:tv-lpr`): with `φ` the whitened exponentials of `T'` in `L²(f₀)` and `Q_k = q_k/‖q_k‖`.
-/

namespace GaussianLean.ModelCoords

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Orthonormality of `Sum.elim φ ψ` for orthonormal, mutually orthogonal `φ`, `ψ`. -/
lemma orthonormal_sumElim {ι ι' : Type*} {φ : ι → H} {ψ : ι' → H} (hφ : Orthonormal ℂ φ)
    (hψ : Orthonormal ℂ ψ) (hφψ : ∀ i j, ⟪φ i, ψ j⟫_ℂ = 0) : Orthonormal ℂ (Sum.elim φ ψ) := by
  classical
  rw [orthonormal_iff_ite] at hφ hψ ⊢
  rintro (i | j) (i' | j')
  · simp only [Sum.elim_inl, Sum.inl.injEq]; exact hφ i i'
  · simp [hφψ i j']
  · simp only [Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ite_false]
    rw [← inner_conj_symm, hφψ i' j, map_zero]
  · simp only [Sum.elim_inr, Sum.inr.injEq]; exact hψ j j'

/-- **Model coordinates.** -/
theorem exists_model_coords {n : ℕ} {κ : Type*} [Fintype κ] {φ : Fin n → H} (hφ : Orthonormal ℂ φ)
    (Q : κ → H) :
    ∃ (M' : ℕ) (ut : κ → (Fin n ⊕ Fin M') → ℂ),
      (∀ k l, star (ut k) ⬝ᵥ ut l = ⟪Q k, Q l⟫_ℂ) ∧
      ∀ (u : κ → Fin n → ℂ) (c : κ → ℂ),
        (star (∑ k, c k • ((Sum.elim (u k) 0 : Fin n ⊕ Fin M' → ℂ) - ut k)) ⬝ᵥ
          (∑ k, c k • ((Sum.elim (u k) 0 : Fin n ⊕ Fin M' → ℂ) - ut k))).re =
          ‖∑ k, c k • ((∑ i, u k i • φ i) - Q k)‖ ^ 2 := by
  classical
  -- the components orthogonal to `φ`
  set z : κ → H := fun k => Q k - ∑ i, ⟪φ i, Q k⟫_ℂ • φ i with hz
  have hzφ : ∀ k i, ⟪φ i, z k⟫_ℂ = 0 := by
    intro k i
    simp only [hz, inner_sub_right, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single i]
    · rw [orthonormal_iff_ite.mp hφ i i]; simp
    · intro j _ hji; rw [orthonormal_iff_ite.mp hφ i j]; simp [Ne.symm hji]
    · simp
  set Z : Submodule ℂ H := Submodule.span ℂ (Set.range z)
  have : FiniteDimensional ℂ Z := FiniteDimensional.span_of_finite ℂ (Set.finite_range z)
  let b := stdOrthonormalBasis ℂ Z
  set M' := Module.finrank ℂ Z
  let ψ : Fin M' → H := fun j => (b j : H)
  have hψ : Orthonormal ℂ ψ := b.orthonormal.comp_linearIsometry Z.subtypeₗᵢ
  have hφZ : ∀ i, ∀ w ∈ Z, ⟪φ i, w⟫_ℂ = 0 := by
    intro i w hw
    refine Submodule.span_induction (p := fun w _ => ⟪φ i, w⟫_ℂ = 0) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨k, rfl⟩; exact hzφ k i
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro a x _ hx; rw [inner_smul_right, hx, mul_zero]
  have hφψ : ∀ i j, ⟪φ i, ψ j⟫_ℂ = 0 := fun i j => hφZ i _ (b j).2
  let Φ : Fin n ⊕ Fin M' → H := Sum.elim φ ψ
  have hΦ : Orthonormal ℂ Φ := orthonormal_sumElim hφ hψ hφψ
  let ut : κ → (Fin n ⊕ Fin M') → ℂ := fun k p => ⟪Φ p, Q k⟫_ℂ
  -- expansion of `Q_k`
  have hzexp : ∀ k, ∑ j, ⟪ψ j, z k⟫_ℂ • ψ j = z k := by
    intro k
    have hmem : z k ∈ Z := Submodule.subset_span ⟨k, rfl⟩
    have := b.sum_repr' ⟨z k, hmem⟩
    have h2 := congrArg (fun w : Z => (w : H)) this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h2
    simp only [ψ]
    rw [Submodule.coe_inner]
  have hψz : ∀ k j, ⟪ψ j, z k⟫_ℂ = ⟪ψ j, Q k⟫_ℂ := by
    intro k j
    have hψφ : ∀ i, ⟪ψ j, φ i⟫_ℂ = 0 := fun i => by rw [← inner_conj_symm, hφψ i j, map_zero]
    simp [hz, inner_sub_right, inner_sum, inner_smul_right, hψφ]
  have hQexp : ∀ k, ∑ p, ut k p • Φ p = Q k := by
    intro k
    rw [Fintype.sum_sum_type]
    simp only [ut, Φ, Sum.elim_inl, Sum.elim_inr]
    have : ∑ j, ⟪ψ j, Q k⟫_ℂ • ψ j = z k := by
      rw [← hzexp k]; exact Finset.sum_congr rfl fun j _ => by rw [hψz]
    rw [this, hz]; simp only; abel
  -- inner products of syntheses
  have hsyn : ∀ a a' : (Fin n ⊕ Fin M') → ℂ,
      ⟪∑ p, a p • Φ p, ∑ p, a' p • Φ p⟫_ℂ = star a ⬝ᵥ a' := by
    intro a a'
    rw [hΦ.inner_sum a a' Finset.univ]
    simp [dotProduct]
  refine ⟨M', ut, fun k l => ?_, fun u c => ?_⟩
  · rw [← hQexp k, ← hQexp l, hsyn]
  · set w : (Fin n ⊕ Fin M') → ℂ := ∑ k, c k • ((Sum.elim (u k) 0 : Fin n ⊕ Fin M' → ℂ) - ut k)
    have hv : ∑ k, c k • ((∑ i, u k i • φ i) - Q k) = ∑ p, w p • Φ p := by
      have hPk : ∀ k, ∑ i, u k i • φ i = ∑ p, (Sum.elim (u k) 0 : Fin n ⊕ Fin M' → ℂ) p • Φ p := by
        intro k; rw [Fintype.sum_sum_type]; simp [Φ]
      simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_smul,
        mul_smul, sub_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hPk k, ← hQexp k, ← Finset.smul_sum, ← Finset.sum_sub_distrib]
    rw [hv, ← hsyn, inner_self_eq_norm_sq_to_K]
    norm_cast

end GaussianLean.ModelCoords
