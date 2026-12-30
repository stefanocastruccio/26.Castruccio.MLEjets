import MLEJets.Bridge.P1CorVerifyPeriodicTaperDiag

/-!
# `cor:verify`(b), periodic designs, part 49: `tr(𝔅²𝒢)` through the diagonal blocks

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound*: for the block-diagonal symbol
`𝔅 = ⊕_m𝔅_m` and a Hermitian `𝒢`, `Re tr(𝔅²𝒢) = Σ_m Re tr(𝔅_m²𝒢_mm)`, and each term is at most
`g_m Re tr𝔅_m²` once the quadratic form of `𝒢` on the vectors supported on block `m` is at most `g_m|y|²`.

* `blkEmb` (the vector supported on block `m`), `blkSym_mul_self` (`𝔅² = ⊕_m𝔅_m²`);
* **`re_trace_blkSym_mul_le`**: `Re tr((⊕_mP_m)X) ≤ Σ_m g_m Re trP_m` for `P_m ⪰ 0`, `X` Hermitian with
  `Re(c_{m,y}^*Xc_{m,y}) ≤ g_m|y|²`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open Matrix
open scoped MatrixOrder ComplexOrder

variable {d p : ℕ}

/-- The coefficient vector supported on block `m`: `c_i = y_r` if `e i = (m, r)`, else `0`. -/
def blkEmb (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p) (m : Fin d → ℤ) (y : Fin p → ℂ) :
    Fin M → ℂ :=
  fun i => if ((e i).1 : Fin d → ℤ) = m then y (e i).2 else 0

/-- The block `m` of `X`: `X_m(s, r) = X_{e⁻¹(m,s), e⁻¹(m,r)}`. -/
def blkOf (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p) (X : Matrix (Fin M) (Fin M) ℂ)
    (m : K) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun s r => X (e.symm (m, s)) (e.symm (m, r))

lemma quad_blkOf (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p) (X : Matrix (Fin M) (Fin M) ℂ)
    (m : K) (y : Fin p → ℂ) :
    star y ⬝ᵥ (blkOf K e X m *ᵥ y) = star (blkEmb K e m y) ⬝ᵥ (X *ᵥ blkEmb K e m y) := by
  classical
  have hE : ∀ (m' : K) (s : Fin p), blkEmb K e m y (e.symm (m', s)) = if m' = m then y s else 0 := by
    intro m' s
    simp only [blkEmb, Equiv.apply_symm_apply, Subtype.coe_inj]
  have hsum : ∀ F : Fin M → ℂ, ∑ i, F i * blkEmb K e m y i = ∑ r, F (e.symm (m, r)) * y r := by
    intro F
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single m]
    · exact Finset.sum_congr rfl fun r _ => by rw [hE, ite_eq_left rfl]
    · intro b _ hb
      exact Finset.sum_eq_zero fun r _ => by rw [hE, ite_eq_right hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ m) h
  have hsum' : ∀ F : Fin M → ℂ, ∑ i, star (blkEmb K e m y i) * F i = ∑ r, star (y r) * F (e.symm (m, r)) := by
    intro F
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single m]
    · exact Finset.sum_congr rfl fun r _ => by rw [hE, ite_eq_left rfl]
    · intro b _ hb
      exact Finset.sum_eq_zero fun r _ => by rw [hE, ite_eq_right hb, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ m) h
  simp only [dotProduct, mulVec, Pi.star_apply]
  rw [hsum']
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [hsum]
  rfl

lemma blkOf_isHermitian (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p) {X : Matrix (Fin M) (Fin M) ℂ}
    (hX : X.IsHermitian) (m : K) : (blkOf K e X m).IsHermitian := by
  ext s r
  simp only [blkOf, conjTranspose_apply, Matrix.of_apply]
  exact congrFun (congrFun hX _) _

lemma trace_blkSym_mul_eq (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p)
    (Pm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (X : Matrix (Fin M) (Fin M) ℂ) :
    (blkSym K e Pm * X).trace = ∑ m : K, (Pm m * blkOf K e X m).trace := by
  rw [trace_blkSym_mul, ← Finset.sum_coe_sort K]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [m.2, dite_true, Subtype.coe_eta, Matrix.trace, Matrix.diag, Matrix.mul_apply, blkOf,
    Matrix.of_apply]

/-- **`Re tr((⊕_mP_m)X) ≤ Σ_m g_m Re trP_m`** for `P_m ⪰ 0` and Hermitian `X` whose quadratic form on the vectors
supported on block `m` is at most `g_m|y|²`. -/
theorem re_trace_blkSym_mul_le (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p)
    (Pm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (hP : ∀ m ∈ K, (Pm m).PosSemidef)
    {X : Matrix (Fin M) (Fin M) ℂ} (hX : X.IsHermitian) (g : (Fin d → ℤ) → ℝ)
    (hXm : ∀ m ∈ K, ∀ y : Fin p → ℂ,
      (star (blkEmb K e m y) ⬝ᵥ (X *ᵥ blkEmb K e m y)).re ≤ g m * (star y ⬝ᵥ y).re) :
    (blkSym K e Pm * X).trace.re ≤ ∑ m ∈ K, g m * (Pm m).trace.re := by
  rw [trace_blkSym_mul_eq, Complex.re_sum, ← Finset.sum_coe_sort K]
  refine Finset.sum_le_sum fun m _ => ?_
  set Xm := blkOf K e X m
  have hXmH := blkOf_isHermitian K e hX m
  have hgX : (((g m : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)) - Xm).PosSemidef := by
    have hH : (((g m : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)) - Xm).IsHermitian := by
      refine IsHermitian.sub ?_ hXmH
      simp only [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
    rw [Complex.nonneg_iff]
    constructor
    · simp only [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.sub_re, Complex.re_ofReal_mul]
      have := hXm m m.2 x
      rw [← quad_blkOf] at this
      linarith
    · have := hH.star_dotProduct_mulVec_comm x x
      rw [Complex.star_def] at this
      exact (Complex.conj_eq_iff_im.1 this).symm
  have h1 := MLEJets.Periodic.Lower.re_trace_mul_nonneg_of_posSemidef (hP m m.2) hgX
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul,
    Complex.sub_re, Complex.re_ofReal_mul] at h1
  linarith

end MLEJets.Periodic.PerPattern
