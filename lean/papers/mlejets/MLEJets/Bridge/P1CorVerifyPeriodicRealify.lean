import MLEJets.Bridge.P1CorVerifyPeriodicLower

/-!
# `cor:verify`(b), periodic designs, part 24: complex tapered test matrices through the real HS test

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-477): the test matrix
`B = Σ_kΣ_{jj'}𝓑'(k)_{jj'}ũ_{k,j}ũ_{k,j'}^* = Ũ𝔅Ũ^*` has complex tapered vectors. For real `Σ̇` only `Re B` enters
`⟨ΠSΠ, B⟩`, and `Re(U𝔅U^*) = A_R𝔅_RA_Rᵀ` with the real test vectors `A_R = [Re U, Im U]` and the real symmetric
`𝔅_R = [[Re𝔅, Im𝔅], [-Im𝔅, Re𝔅]]` (for Hermitian `𝔅`), so the real tests of `P1CorVerifyPeriodicLower`
(`trace_test_sq_le`, `trace_info_ge_test_rowsum`) apply to the complex tapers.

General (namespace `MLEJets.Periodic.Lower`):
* `realCols U = [Re U, Im U]`, `realBlk 𝔅 = [[Re𝔅, Im𝔅], [-Im𝔅, Re𝔅]]`;
* **`realCols_mul_realBlk`**: `A_R𝔅_RA_Rᵀ = Re(U𝔅U^*)` entrywise;
* `realBlk_transpose`: `𝔅_Rᵀ = 𝔅_R` for Hermitian `𝔅`;
* **`trace_realify`**: `tr(𝔅_RA_RᵀṠA_R) = Re tr(𝔅U^*ṠU)` for real `Ṡ`;
* `trace_realBlk_sq`: `tr(𝔅_R²) = 2Re tr(𝔅²)`;
* **`trace_info_ge_test_complex`**: `(Re tr(𝔅U^*Σ̇U))²/(2g²Re tr(𝔅²)) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` when the absolute row sums of
  `A_RᵀΣA_R` are at most `g` (the HS test of the lower half, with complex tapers);
* `cgram_decomp`, `abs_realGram_le`, `gram_entry`, `cgram_entry`, **`rowsum_realGram_le`**: the absolute row sums of
  `A_RᵀSA_R` are at most those of `|U^*SU| + |UᵀSU|` (the Schur input for `trace_info_ge_test_complex`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.Lower

open Matrix

variable {k m : ℕ}

/-- The real test vectors `[Re U, Im U]`. -/
def realCols (U : Matrix (Fin k) (Fin m) ℂ) : Matrix (Fin k) (Fin m ⊕ Fin m) ℝ :=
  fromCols (U.map Complex.re) (U.map Complex.im)

/-- The real block `[[Re𝔅, Im𝔅], [-Im𝔅, Re𝔅]]`. -/
def realBlk (Bc : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  fromBlocks (Bc.map Complex.re) (Bc.map Complex.im) (-Bc.map Complex.im) (Bc.map Complex.re)

/-- **`A_R𝔅_RA_Rᵀ = Re(U𝔅U^*)`**. -/
theorem realCols_mul_realBlk (U : Matrix (Fin k) (Fin m) ℂ) (Bc : Matrix (Fin m) (Fin m) ℂ) :
    realCols U * realBlk Bc * (realCols U)ᵀ = (U * Bc * Uᴴ).map Complex.re := by
  ext i j
  simp only [realCols, realBlk, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, RCLike.star_def, Matrix.neg_mul, Matrix.mul_neg]
  rw [Complex.re_sum]
  simp only [Finset.sum_mul, Complex.mul_re, Complex.re_sum, Complex.im_sum, Complex.conj_re,
    Complex.conj_im, Complex.mul_im, add_mul, neg_mul, mul_neg]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- `𝔅_Rᵀ = 𝔅_R` for Hermitian `𝔅`. -/
theorem realBlk_transpose {Bc : Matrix (Fin m) (Fin m) ℂ} (hB : Bc.IsHermitian) : (realBlk Bc)ᵀ = realBlk Bc := by
  have hre : (Bc.map Complex.re)ᵀ = Bc.map Complex.re := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    rw [← hB.apply i j, RCLike.star_def, Complex.conj_re]
  have him : (Bc.map Complex.im)ᵀ = -Bc.map Complex.im := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply]
    rw [← hB.apply i j, RCLike.star_def, Complex.conj_im, neg_neg]
  rw [realBlk, fromBlocks_transpose, hre, him, transpose_neg, him, neg_neg]

/-- **The realified trace**: `tr(𝔅_RA_RᵀṠA_R) = Re tr(𝔅U^*ṠU)` for real `Ṡ`. -/
theorem trace_realify (U : Matrix (Fin k) (Fin m) ℂ) (Bc : Matrix (Fin m) (Fin m) ℂ)
    (Sd : Matrix (Fin k) (Fin k) ℝ) :
    (realBlk Bc * ((realCols U)ᵀ * Sd * realCols U)).trace =
      (Bc * (Uᴴ * Sd.map (fun x : ℝ => (x : ℂ)) * U)).trace.re := by
  have e1 : (realBlk Bc * ((realCols U)ᵀ * Sd * realCols U)).trace =
      ((realCols U * realBlk Bc * (realCols U)ᵀ) * Sd).trace := by
    calc (realBlk Bc * ((realCols U)ᵀ * Sd * realCols U)).trace
        = (realBlk Bc * (realCols U)ᵀ * Sd * realCols U).trace := by simp only [Matrix.mul_assoc]
      _ = (realCols U * (realBlk Bc * (realCols U)ᵀ * Sd)).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have e2 : (Bc * (Uᴴ * Sd.map (fun x : ℝ => (x : ℂ)) * U)).trace =
      ((U * Bc * Uᴴ) * Sd.map (fun x : ℝ => (x : ℂ))).trace := by
    calc (Bc * (Uᴴ * Sd.map (fun x : ℝ => (x : ℂ)) * U)).trace
        = (Bc * Uᴴ * Sd.map (fun x : ℝ => (x : ℂ)) * U).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (Bc * Uᴴ * Sd.map (fun x : ℝ => (x : ℂ)))).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e1, e2, realCols_mul_realBlk]
  simp only [trace, diag, Matrix.mul_apply, Matrix.map_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

/-- `tr(𝔅_R²) = 2Re tr(𝔅²)`. -/
theorem trace_realBlk_sq (Bc : Matrix (Fin m) (Fin m) ℂ) :
    (realBlk Bc * realBlk Bc).trace = 2 * (Bc * Bc).trace.re := by
  simp only [realBlk, fromBlocks_multiply, trace_fromBlocks, Matrix.trace, Matrix.diag, Matrix.add_apply,
    Matrix.mul_apply, Matrix.map_apply, Matrix.neg_apply, Complex.re_sum, Complex.mul_re, neg_mul, mul_neg,
    Matrix.neg_mul, Matrix.mul_neg]
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.map_apply]
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum (s := Finset.univ) (a := (2 : ℝ))]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The HS test with complex test vectors** (the realified `trace_info_ge_test_rowsum`): for `Σ ≻ 0`, real
symmetric `Σ̇`, complex `U` (`k × m`) and Hermitian `𝔅`, if the absolute row sums of `A_RᵀΣA_R` are at most `g`
(`A_R = [Re U, Im U]`) and `Re tr(𝔅²) > 0`, then
`(Re tr(𝔅U^*Σ̇U))²/(2g²Re tr(𝔅²)) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`. -/
theorem trace_info_ge_test_complex {S Sd : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hSd : Sdᵀ = Sd)
    (U : Matrix (Fin k) (Fin m) ℂ) {Bc : Matrix (Fin m) (Fin m) ℂ} (hB : Bc.IsHermitian) {g : ℝ} (hg0 : 0 < g)
    (hrow : ∀ j, ∑ l, |((realCols U)ᵀ * S * realCols U) j l| ≤ g) (hBt : 0 < (Bc * Bc).trace.re) :
    (Bc * (Uᴴ * Sd.map (fun x : ℝ => (x : ℂ)) * U)).trace.re ^ 2 / (g ^ 2 * (2 * (Bc * Bc).trace.re)) ≤
      (S⁻¹ * Sd * S⁻¹ * Sd).trace := by
  have h := trace_info_ge_test_rowsum hS hSd (realCols U) (realBlk_transpose hB) hg0 hrow
    (by rw [trace_realBlk_sq]; linarith)
  rwa [trace_realify, trace_realBlk_sq] at h

/-- The two complex Gram forms `a^*Sb` and `aᵀSb` of a real `S`, from the real and imaginary parts. -/
lemma cgram_decomp (S : Matrix (Fin k) (Fin k) ℝ) (a b : Fin k → ℂ) :
    star a ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ b) =
      (((fun i => (a i).re) ⬝ᵥ (S *ᵥ fun i => (b i).re)) + ((fun i => (a i).im) ⬝ᵥ (S *ᵥ fun i => (b i).im)) : ℝ) +
      (((fun i => (a i).re) ⬝ᵥ (S *ᵥ fun i => (b i).im)) - ((fun i => (a i).im) ⬝ᵥ (S *ᵥ fun i => (b i).re)) : ℝ) *
        Complex.I ∧
    a ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ b) =
      (((fun i => (a i).re) ⬝ᵥ (S *ᵥ fun i => (b i).re)) - ((fun i => (a i).im) ⬝ᵥ (S *ᵥ fun i => (b i).im)) : ℝ) +
      (((fun i => (a i).re) ⬝ᵥ (S *ᵥ fun i => (b i).im)) + ((fun i => (a i).im) ⬝ᵥ (S *ᵥ fun i => (b i).re)) : ℝ) *
        Complex.I := by
  constructor
  all_goals
    apply Complex.ext
    all_goals
      simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply, Complex.re_sum,
        Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
        Complex.I_im, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring

/-- **The real Gram entries are bounded by the complex ones**: each of `Re a·S Re b`, `Im a·S Im b`, `Re a·S Im b`,
`Im a·S Re b` is at most `(|a^*Sb| + |aᵀSb|)/2` in absolute value. -/
lemma abs_realGram_le (S : Matrix (Fin k) (Fin k) ℝ) (a b : Fin k → ℂ) (fa fb : ℂ → ℝ)
    (hfa : fa = Complex.re ∨ fa = Complex.im) (hfb : fb = Complex.re ∨ fb = Complex.im) :
    |(fun i => fa (a i)) ⬝ᵥ (S *ᵥ fun i => fb (b i))| ≤
      (‖star a ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ b)‖ + ‖a ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ b)‖) / 2 := by
  obtain ⟨h1, h2⟩ := cgram_decomp S a b
  set rr := (fun i => (a i).re) ⬝ᵥ (S *ᵥ fun i => (b i).re)
  set ii := (fun i => (a i).im) ⬝ᵥ (S *ᵥ fun i => (b i).im)
  set ri := (fun i => (a i).re) ⬝ᵥ (S *ᵥ fun i => (b i).im)
  set ir := (fun i => (a i).im) ⬝ᵥ (S *ᵥ fun i => (b i).re)
  have n1 : |rr + ii| ≤ ‖star a ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ b)‖ := by
    rw [h1]; refine (le_of_eq ?_).trans (Complex.abs_re_le_norm _); simp
  have n2 : |ri - ir| ≤ ‖star a ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ b)‖ := by
    rw [h1]; refine (le_of_eq ?_).trans (Complex.abs_im_le_norm _); simp
  have n3 : |rr - ii| ≤ ‖a ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ b)‖ := by
    rw [h2]; refine (le_of_eq ?_).trans (Complex.abs_re_le_norm _); simp
  have n4 : |ri + ir| ≤ ‖a ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ b)‖ := by
    rw [h2]; refine (le_of_eq ?_).trans (Complex.abs_im_le_norm _); simp
  rcases hfa with rfl | rfl <;> rcases hfb with rfl | rfl
  · rw [abs_le] at n1 n3 ⊢; constructor <;> linarith [n1.1, n1.2, n3.1, n3.2]
  · rw [abs_le] at n2 n4 ⊢; constructor <;> linarith [n2.1, n2.2, n4.1, n4.2]
  · rw [abs_le] at n2 n4 ⊢; constructor <;> linarith [n2.1, n2.2, n4.1, n4.2]
  · rw [abs_le] at n1 n3 ⊢; constructor <;> linarith [n1.1, n1.2, n3.1, n3.2]

lemma gram_entry {R : Type*} [CommRing R] {n : Type*} [Fintype n] (A : Matrix (Fin k) n R)
    (S : Matrix (Fin k) (Fin k) R) (j l : n) :
    (Aᵀ * S * A) j l = (fun i => A i j) ⬝ᵥ (S *ᵥ fun i => A i l) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma cgram_entry (U : Matrix (Fin k) (Fin m) ℂ) (S : Matrix (Fin k) (Fin k) ℝ) (j l : Fin m) :
    (Uᴴ * S.map (fun x : ℝ => (x : ℂ)) * U) j l =
      star (fun i => U i j) ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ fun i => U i l) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, mulVec, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Row sums of the realified Gram matrix** `A_RᵀSA_R` (`A_R = [Re U, Im U]`) are at most the row sums of
`|U^*SU| + |UᵀSU|` (for the tapers, `UᵀSU` is the Gram matrix against the conjugate tapers, at frequencies `-k`). -/
theorem rowsum_realGram_le (S : Matrix (Fin k) (Fin k) ℝ) (U : Matrix (Fin k) (Fin m) ℂ) (j : Fin m ⊕ Fin m) :
    ∑ l, |((realCols U)ᵀ * S * realCols U) j l| ≤
      ∑ l' : Fin m, (‖(Uᴴ * S.map (fun x : ℝ => (x : ℂ)) * U) (Sum.elim id id j) l'‖ +
        ‖(Uᵀ * S.map (fun x : ℝ => (x : ℂ)) * U) (Sum.elim id id j) l'‖) := by
  have hT : ∀ j' l' : Fin m, (Uᵀ * S.map (fun x : ℝ => (x : ℂ)) * U) j' l' =
      (fun i => U i j') ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ fun i => U i l') := fun j' l' => gram_entry U _ j' l'
  have key : ∀ (fa fb : ℂ → ℝ), (fa = Complex.re ∨ fa = Complex.im) → (fb = Complex.re ∨ fb = Complex.im) →
      ∀ j' l' : Fin m, |(fun i => fa (U i j')) ⬝ᵥ (S *ᵥ fun i => fb (U i l'))| ≤
        (‖(Uᴴ * S.map (fun x : ℝ => (x : ℂ)) * U) j' l'‖ + ‖(Uᵀ * S.map (fun x : ℝ => (x : ℂ)) * U) j' l'‖) / 2 := by
    intro fa fb hfa hfb j' l'
    rw [cgram_entry, hT]
    exact abs_realGram_le S (fun i => U i j') (fun i => U i l') fa fb hfa hfb
  rw [Fintype.sum_sum_type]
  rcases j with j' | j'
  all_goals
    simp only [gram_entry, realCols, fromCols_apply_inl, fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr, id]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l' _ => ?_
  · have h1 := key Complex.re Complex.re (Or.inl rfl) (Or.inl rfl) j' l'
    have h2 := key Complex.re Complex.im (Or.inl rfl) (Or.inr rfl) j' l'
    simp only [Matrix.map_apply, hT] at h1 h2 ⊢
    linarith
  · have h1 := key Complex.im Complex.re (Or.inr rfl) (Or.inl rfl) j' l'
    have h2 := key Complex.im Complex.im (Or.inr rfl) (Or.inr rfl) j' l'
    simp only [Matrix.map_apply, hT] at h1 h2 ⊢
    linarith

end MLEJets.Periodic.Lower
