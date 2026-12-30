import Mathlib

/-!
# lower bound of the trace by quadratic forms (`lem:lower` in the form used for `prop:density`(b))

* **`dual_lower_56f`**: `Σ ≻ 0`, `M` symmetric (real), complex vectors `a_α` with `a_α^*Σa_α ≤ 1` and Gram form
  `(∑c_αa_α)^*Σ(∑c_αa_α) ≤ Γ∑|c_α|²`: `∑_α (a_α^*Ma_α)² ≤ Γ tr(Σ⁻¹MΣ⁻¹M)`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false

open Matrix
open scoped ComplexConjugate MatrixOrder

namespace MLEJets.DensityR56f

variable {N : ℕ}

/-- The complexification of a real matrix. -/
abbrev cmap_56f {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map (fun r : ℝ => (r : ℂ))

lemma cmap_mul_56f {l m n : Type*} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    cmap_56f (A * B) = cmap_56f A * cmap_56f B := by
  ext i j; simp [Matrix.mul_apply]

lemma cmap_ct_56f {m n : Type*} (A : Matrix m n ℝ) : (cmap_56f A)ᴴ = cmap_56f Aᵀ := by
  ext i j; simp

lemma cs_56f {ι : Type*} (s : Finset ι) (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * y i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖ ^ 2) * ∑ i ∈ s, ‖y i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, x i * y i‖ ≤ ∑ i ∈ s, ‖x i‖ * ‖y i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _))
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq s _ _)

lemma star_dot_self_56f (y : Fin N → ℂ) : (star y ⬝ᵥ y).re = ∑ i, ‖y i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']; norm_cast

/-- **Trace against quadratic forms.** -/
theorem dual_lower_56f {A : Type*} [Fintype A] {Sig M : Matrix (Fin N) (Fin N) ℝ} (hS : Sig.PosDef) (hM : Mᵀ = M)
    (a : A → Fin N → ℂ) {Γ : ℝ} (hΓ : 0 ≤ Γ) (h1 : ∀ α, (star (a α) ⬝ᵥ (cmap_56f Sig *ᵥ a α)).re ≤ 1)
    (hG : ∀ c : A → ℂ, (star (∑ α, c α • a α) ⬝ᵥ (cmap_56f Sig *ᵥ (∑ α, c α • a α))).re ≤ Γ * ∑ α, ‖c α‖ ^ 2) :
    ∑ α, ((star (a α) ⬝ᵥ (cmap_56f M *ᵥ a α)).re) ^ 2 ≤ Γ * (Sig⁻¹ * M * Sig⁻¹ * M).trace := by
  classical
  obtain ⟨B, hBu, hB⟩ : ∃ B : Matrix (Fin N) (Fin N) ℝ, IsUnit B ∧ Sig = Bᵀ * B := by
    set B := CFC.sqrt Sig with hBd
    have hBs : Bᵀ = B := by
      have := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Sig)).isHermitian.eq
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    have hB3 : Sig = Bᵀ * B := by rw [hBs]; exact (CFC.sqrt_mul_sqrt_self Sig hS.posSemidef.nonneg).symm
    refine ⟨B, ?_, hB3⟩
    have h := hS.det_pos
    rw [hB3, det_mul, det_transpose] at h
    refine (isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 fun h0 => ?_)
    rw [h0] at h; simp at h
  have hdet : IsUnit B.det := (isUnit_iff_isUnit_det B).1 hBu
  have hBi : B * B⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hBi' : B⁻¹ * B = 1 := nonsing_inv_mul _ hdet
  have hBt : Bᵀ * B⁻¹ᵀ = 1 := by rw [← transpose_mul, hBi', transpose_one]
  have hSi : Sig⁻¹ = B⁻¹ * B⁻¹ᵀ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hB, Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹ᵀ, ← transpose_mul, hBi, transpose_one, Matrix.one_mul, hBi']
  set T : Matrix (Fin N) (Fin N) ℝ := B⁻¹ᵀ * M * B⁻¹ with hT
  have hTs : Tᵀ = T := by simp only [T, transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]
  have hMT : M = Bᵀ * T * B := by
    simp only [T]
    calc M = (Bᵀ * B⁻¹ᵀ) * M * (B⁻¹ * B) := by rw [hBt, hBi', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have htr : (Sig⁻¹ * M * Sig⁻¹ * M).trace = ∑ i, ∑ j, T i j ^ 2 := by
    have : (Sig⁻¹ * M * Sig⁻¹ * M).trace = (T * T).trace := by
      rw [hSi]
      calc (B⁻¹ * B⁻¹ᵀ * M * (B⁻¹ * B⁻¹ᵀ) * M).trace = (B⁻¹ * (B⁻¹ᵀ * M * B⁻¹ * B⁻¹ᵀ * M)).trace := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [trace_mul_comm]; simp only [T, Matrix.mul_assoc]
    rw [this]
    simp only [trace, diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : T j i = T i j := congrFun (congrFun hTs i) j
    rw [this, sq]
  set y : (Fin N → ℂ) → Fin N → ℂ := fun z => cmap_56f B *ᵥ z with hy
  have hform : ∀ (X : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℂ),
      star z ⬝ᵥ (cmap_56f (Bᵀ * X * B) *ᵥ z) = star (y z) ⬝ᵥ (cmap_56f X *ᵥ y z) := by
    intro X z
    simp only [y]
    rw [star_mulVec, cmap_ct_56f, ← dotProduct_mulVec, cmap_mul_56f, cmap_mul_56f, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hformS : ∀ z, (star z ⬝ᵥ (cmap_56f Sig *ᵥ z)).re = ∑ i, ‖y z i‖ ^ 2 := by
    intro z
    have := hform 1 z
    rw [Matrix.mul_one, ← hB] at this
    rw [this, ← star_dot_self_56f]
    congr 2
    have : cmap_56f (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [this, one_mulVec]
  have hysum : ∀ (c : A → ℂ) i, y (∑ α, c α • a α) i = ∑ α, c α * y (a α) i := by
    intro c i
    simp only [y]
    rw [← mulVecLin_apply, map_sum]
    simp
  -- Bessel for the dual system
  have hbes : ∀ ξ : Fin N → ℝ, ∑ α, ‖∑ j, (ξ j : ℂ) * y (a α) j‖ ^ 2 ≤ Γ * ∑ j, ξ j ^ 2 := by
    intro ξ
    set b : A → ℂ := fun α => ∑ j, (ξ j : ℂ) * y (a α) j with hb
    set X := ∑ α, ‖b α‖ ^ 2 with hX
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => by positivity
    have e : ((X : ℝ) : ℂ) = ∑ j, (ξ j : ℂ) * y (∑ α, conj (b α) • a α) j := by
      simp only [hysum, Finset.mul_sum]
      rw [Finset.sum_comm, hX]
      push_cast
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Complex.conj_mul']
      conv_lhs => rw [show b α = ∑ j, (ξ j : ℂ) * y (a α) j from rfl]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 := cs_56f Finset.univ (fun j => (ξ j : ℂ)) (y (∑ α, conj (b α) • a α))
    rw [← e, ← hformS] at h2
    have h3 := hG fun α => conj (b α)
    simp only [RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2 h3
    have hξ : 0 ≤ ∑ j, ξ j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 : X ^ 2 ≤ (∑ j, ξ j ^ 2) * (Γ * X) := h2.trans (mul_le_mul_of_nonneg_left h3 hξ)
    rcases hX0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : X * X ≤ (Γ * ∑ j, ξ j ^ 2) * X := by nlinarith
      exact le_of_mul_le_mul_right this h0
  rw [htr, Finset.mul_sum]
  calc ∑ α, ((star (a α) ⬝ᵥ (cmap_56f M *ᵥ a α)).re) ^ 2 ≤ ∑ α, ∑ i, ‖∑ j, (T i j : ℂ) * y (a α) j‖ ^ 2 := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [hMT, hform]
        have h2 : ((star (y (a α)) ⬝ᵥ (cmap_56f T *ᵥ y (a α))).re) ^ 2 ≤ ‖star (y (a α)) ⬝ᵥ (cmap_56f T *ᵥ y (a α))‖ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
        refine h2.trans ((cs_56f Finset.univ _ _).trans ?_)
        have h3 : ∑ i, ‖star (y (a α)) i‖ ^ 2 ≤ 1 := by
          simp only [Pi.star_apply, norm_star]; rw [← hformS]; exact h1 α
        refine (mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => by positivity)).trans (le_of_eq ?_)
        rw [one_mul]; rfl
    _ = ∑ i, ∑ α, ‖∑ j, (T i j : ℂ) * y (a α) j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ i, Γ * ∑ j, T i j ^ 2 := Finset.sum_le_sum fun i _ => hbes (T i)

end MLEJets.DensityR56f
