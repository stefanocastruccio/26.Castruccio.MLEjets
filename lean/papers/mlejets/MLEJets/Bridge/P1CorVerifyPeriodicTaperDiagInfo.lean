import MLEJets.Bridge.P1CorVerifyPeriodicTaperDiagTr

/-!
# `cor:verify`(b), periodic designs, part 50: the taper information bound with the diagonal-block constant

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-478):
`tr(ΠSΠS) ≥ ⟨ΠSΠ,B⟩²/‖B‖²_HS`, `‖B‖²_HS = tr(𝔅𝒢𝔅𝒢) ≤ ‖𝒢‖_op tr(𝔅²𝒢) ≤ ‖𝒢‖_op Σ_m g_m tr𝔅_m²`, with `g_m` the
bound of the Gram form on block `m` alone.

General (`MLEJets.Periodic.Lower`):
* **`trace_info_ge_test_complex_gram_le`**: `(Re tr(𝔅U^*Σ̇U))²/(g·D) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` for `U^*ΣU ⪯ gI` and
  `Re tr(𝔅²U^*ΣU) ≤ D` (no positivity of `tr(𝔅²𝒢)` needed).

Pattern-level:
* `blkSym_mul_self` (`(⊕𝔅_m)² = ⊕𝔅_m²`), `taperVecY_zero`, `zOf_blkEmb`, `taperCols_mulVec_blkEmb`;
* **`taperCols_info_ge_diag`**: `(Re tr(𝔅U^*Σ̇U))²/(g·Σ_m g_m Re tr𝔅_m²) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` under the global block
  Gram bound `g` and the one-block bounds `g_m`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.Lower

open Matrix
open scoped MatrixOrder ComplexOrder

variable {k m : ℕ}

/-- **HS test with `tr(𝔅²𝒢) ≤ D`**: `(Re tr(𝔅U^*Σ̇U))²/(g·D) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` when `U^*ΣU ⪯ gI` (`g ≥ 0`),
`Re tr(𝔅²U^*ΣU) ≤ D` and `g·D > 0`. -/
theorem trace_info_ge_test_complex_gram_le {S Sd : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hSd : Sdᵀ = Sd)
    (U : Matrix (Fin k) (Fin m) ℂ) {Bc : Matrix (Fin m) (Fin m) ℂ} (hB : Bc.IsHermitian) {g : ℝ} (hg0 : 0 ≤ g)
    (h1 : ∀ c : Fin m → ℂ, (star (U *ᵥ c) ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ (U *ᵥ c))).re ≤
      g * ∑ j, ‖c j‖ ^ 2)
    {Dd : ℝ} (hD : (Bc * Bc * (Uᴴ * S.map (fun x : ℝ => (x : ℂ)) * U)).trace.re ≤ Dd) (hpos : 0 < g * Dd) :
    (Bc * (Uᴴ * Sd.map (fun x : ℝ => (x : ℂ)) * U)).trace.re ^ 2 / (g * Dd) ≤
      (S⁻¹ * Sd * S⁻¹ * Sd).trace := by
  set Sc := S.map (fun x : ℝ => (x : ℂ))
  have hSc := posDef_map_ofReal hS
  set G := Uᴴ * Sc * U
  have hG : G.PosSemidef := hSc.posSemidef.conjTranspose_mul_mul_same U
  have hq : ∀ x, star x ⬝ᵥ (G *ᵥ x) = star (U *ᵥ x) ⬝ᵥ (Sc *ᵥ (U *ᵥ x)) := fun x => by
    simp only [G]
    rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  have hgG : (((g : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) - G).PosSemidef := by
    have hH : (((g : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) - G).IsHermitian := by
      refine IsHermitian.sub ?_ hG.isHermitian
      simp only [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
    rw [Complex.nonneg_iff]
    constructor
    · simp only [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.sub_re, Complex.re_ofReal_mul, MLEJets.Periodic.re_star_dot_self, hq]
      linarith [h1 x]
    · have := hH.star_dotProduct_mulVec_comm x x
      rw [Complex.star_def] at this
      exact (Complex.conj_eq_iff_im.1 this).symm
  have hCS := trace_info_ge_test_complex_hs hS hSd U hB
  have hmono := re_trace_sq_le_op_mul hB hG hgG
  have ha := GaussianLean.trace_inv_mul_self_nonneg hS hSd
  rw [div_le_iff₀ hpos]
  calc _ ≤ _ := hCS
    _ ≤ (S⁻¹ * Sd * S⁻¹ * Sd).trace * (g * (Bc * Bc * G).trace.re) := mul_le_mul_of_nonneg_left hmono ha
    _ ≤ (S⁻¹ * Sd * S⁻¹ * Sd).trace * (g * Dd) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hg0) ha

end MLEJets.Periodic.Lower

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace MatrixOrder ComplexOrder

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

omit P in
lemma blkSym_mul_self (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p)
    (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) :
    blkSym K e Bm * blkSym K e Bm = blkSym K e (fun m => Bm m * Bm m) := by
  classical
  ext i i'
  simp only [Matrix.mul_apply, blkSym, Matrix.of_apply]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  by_cases hii : (e i).1 = (e i').1
  · rw [ite_eq_left hii, Finset.sum_eq_single (e i).1]
    · simp only [ite_true, hii]
    · intro b _ hb
      exact Finset.sum_eq_zero fun s _ => by rw [ite_eq_right (Ne.symm hb), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hii]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun s _ => ?_
    by_cases h2 : b = (e i').1
    · by_cases h1 : (e i).1 = b
      · exact absurd (h1.trans h2) hii
      · simp [h1]
    · simp [h2]

lemma taperVecY_zero (h : ℝ) (χ : E → ℂ) (k : Fin d → ℝ) {n : ℕ} (rr : Fin n → Fin p)
    (lam : Fin n → Fin d → ℤ) : P.taperVecY h χ k rr lam 0 = 0 := by
  funext j; simp [taperVecY]

omit P in
lemma zOf_blkEmb (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p) {m : Fin d → ℤ} (hm : m ∈ K)
    (y : Fin p → ℂ) (m' : Fin d → ℤ) : zOf K e (blkEmb K e m y) m' = if m' = m then y else 0 := by
  funext r
  by_cases hm' : m' ∈ K
  · simp only [zOf, hm', dite_true, blkEmb, Equiv.apply_symm_apply]
    by_cases h : m' = m <;> simp [h]
  · have : m' ≠ m := fun h => hm' (h ▸ hm)
    simp [zOf, hm', this]

theorem taperCols_mulVec_blkEmb (h : ℝ) (χ : E → ℂ) (L : ℝ) {n : ℕ} (rr : Fin n → Fin p)
    (lam : Fin n → Fin d → ℤ) (K : Finset (Fin d → ℤ)) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) {M : ℕ}
    (e : Fin M ≃ K × Fin p) {m : Fin d → ℤ} (hm : m ∈ K) (y : Fin p → ℂ) :
    P.taperCols h χ L rr lam K S e *ᵥ blkEmb K e m y =
      P.taperVecY h χ (WithLp.ofLp (lat L m)) rr lam (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ y)) := by
  classical
  rw [P.taperCols_mulVec]
  funext j
  rw [Finset.sum_eq_single m]
  · rw [zOf_blkEmb K e hm, ite_eq_left rfl]
  · intro b _ hb
    rw [zOf_blkEmb K e hm, ite_eq_right hb, mulVec_zero, mulVec_zero, P.taperVecY_zero]; rfl
  · intro h'; exact absurd hm h'

/-- **The taper information bound with the diagonal-block constant**: with the global block Gram bound `g` (as in
`taperCols_op_le`) and one-block bounds `Re(v^*Σv) ≤ g_m|y|²` for `v = v^{k_m}_{D(k_m)S_my}`,
`(Re tr(𝔅U^*Σ̇U))²/(g·Σ_mg_mRe tr𝔅_m²) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`, `𝔅 = ⊕_m𝔅_m`. -/
theorem taperCols_info_ge_diag (h : ℝ) (χ : E → ℂ) (L : ℝ) {n : ℕ} (rr : Fin n → Fin p)
    (lam : Fin n → Fin d → ℤ) (K : Finset (Fin d → ℤ)) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ)
    {Sg Sd : Matrix (Fin n) (Fin n) ℝ} (hSg : Sg.PosDef) (hSd : Sdᵀ = Sd) {g : ℝ} (hg0 : 0 ≤ g)
    (hG : ∀ z : (Fin d → ℤ) → Fin p → ℂ,
      (∑ j, ∑ j', (starRingEnd ℂ) (∑ m ∈ K, P.taperVecY h χ (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j) *
        (∑ m ∈ K, P.taperVecY h χ (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j') * (Sg j j' : ℂ)).re ≤
        g * ∑ m ∈ K, (star (z m) ⬝ᵥ z m).re)
    (gm : (Fin d → ℤ) → ℝ)
    (hGm : ∀ m ∈ K, ∀ y : Fin p → ℂ,
      (∑ j, ∑ j', (starRingEnd ℂ) (P.taperVecY h χ (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ y)) j) *
        P.taperVecY h χ (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ y)) j' * (Sg j j' : ℂ)).re ≤
        gm m * (star y ⬝ᵥ y).re)
    {M : ℕ} (e : Fin M ≃ K × Fin p) (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ)
    (hBm : ∀ m, (Bm m).IsHermitian)
    (hpos : 0 < g * ∑ m ∈ K, gm m * (Bm m * Bm m).trace.re) :
    (blkSym K e Bm * ((P.taperCols h χ L rr lam K S e)ᴴ * Sd.map (fun x : ℝ => (x : ℂ)) *
        P.taperCols h χ L rr lam K S e)).trace.re ^ 2 /
        (g * ∑ m ∈ K, gm m * (Bm m * Bm m).trace.re) ≤
      (Sg⁻¹ * Sd * Sg⁻¹ * Sd).trace := by
  set U := P.taperCols h χ L rr lam K S e
  have h1 := P.taperCols_op_le h χ L rr lam K S Sg hG e
  have hSc := MLEJets.Periodic.Lower.posDef_map_ofReal hSg
  have hX : (Uᴴ * Sg.map (fun x : ℝ => (x : ℂ)) * U).IsHermitian :=
    (hSc.posSemidef.conjTranspose_mul_mul_same U).isHermitian
  have hD : (blkSym K e Bm * blkSym K e Bm * (Uᴴ * Sg.map (fun x : ℝ => (x : ℂ)) * U)).trace.re ≤
      ∑ m ∈ K, gm m * (Bm m * Bm m).trace.re := by
    rw [blkSym_mul_self]
    refine re_trace_blkSym_mul_le K e _ (fun m _ => ?_) hX gm (fun m hm y => ?_)
    · simpa [(hBm m).eq] using Matrix.posSemidef_conjTranspose_mul_self (Bm m)
    · have e1 : star (blkEmb K e m y) ⬝ᵥ ((Uᴴ * Sg.map (fun x : ℝ => (x : ℂ)) * U) *ᵥ blkEmb K e m y) =
          star (U *ᵥ blkEmb K e m y) ⬝ᵥ (Sg.map (fun x : ℝ => (x : ℂ)) *ᵥ (U *ᵥ blkEmb K e m y)) := by
        rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      rw [e1, quad_specCov_eq, P.taperCols_mulVec_blkEmb h χ L rr lam K S e hm y]
      exact hGm m hm y
  exact MLEJets.Periodic.Lower.trace_info_ge_test_complex_gram_le hSg hSd U (blkSym_isHermitian K e hBm) hg0 h1
    hD hpos

end MLEJets.Periodic.PerPattern
