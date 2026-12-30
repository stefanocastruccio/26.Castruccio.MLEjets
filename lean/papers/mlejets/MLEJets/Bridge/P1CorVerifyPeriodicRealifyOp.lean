import MLEJets.Bridge.P1CorVerifyPeriodicRealify

/-!
# `cor:verify`(b), periodic designs, part 31: the realified HS test with an operator (Loewner) bound

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-478). The sharp constant of the lower
bound needs an operator bound `0 ⪯ 𝒢 ⪯ gI` on the Gram matrix of the real test vectors `A_R = [Re U, Im U]`, not a
row-sum bound. For `x = (x₁, x₂)` and `c = x₁ - ix₂` one has `A_Rx = Re(Uc)` and, for real symmetric `S`,
`Re(v)ᵀS Re(v) = ½(Re(v^*Sv) + Re(vᵀSv))`. So if `Re((Uc)^*S(Uc)) ≤ g₁|c|²` and `Re((Uc)ᵀS(Uc)) ≤ g₂|c|²` (the Gram
form of the tapers and their cross form with the conjugate tapers at `-k`), then `A_RᵀSA_R ⪯ ½(g₁+g₂)I`.

General (namespace `MLEJets.Periodic.Lower`):
* `cvec x = x₁ - ix₂`; **`realCols_mulVec`**: `A_Rx = Re(U·cvec x)`; `normSq_cvec`: `Σ|cvec x|² = x·x`;
* **`re_quad_real`**: `Re(v)ᵀS Re(v) = ½(Re(v^*Sv) + Re(vᵀSv))` for real `S`;
* **`realGram_op_le`**: `½(g₁+g₂)I - A_RᵀSA_R ⪰ 0` under the two complex form bounds;
* **`trace_info_ge_test_complex_op`**: `(Re tr(𝔅U^*Σ̇U))²/(g²·2Re tr(𝔅²)) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` with `g = ½(g₁+g₂)`
  (the operator form of `trace_info_ge_test_complex`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.Lower

open Matrix

variable {k m : ℕ}

/-- `c = x₁ - ix₂` for `x = (x₁, x₂)`. -/
def cvec (x : Fin m ⊕ Fin m → ℝ) : Fin m → ℂ := fun j => (x (Sum.inl j) : ℂ) - (x (Sum.inr j) : ℂ) * Complex.I

/-- **`A_Rx = Re(Uc)`**, `c = x₁ - ix₂`. -/
lemma realCols_mulVec (U : Matrix (Fin k) (Fin m) ℂ) (x : Fin m ⊕ Fin m → ℝ) :
    realCols U *ᵥ x = fun i => ((U *ᵥ cvec x) i).re := by
  funext i
  simp only [realCols, mulVec, dotProduct, fromCols_apply_inl, fromCols_apply_inr, Fintype.sum_sum_type,
    Matrix.map_apply, cvec, Complex.re_sum, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma normSq_cvec (x : Fin m ⊕ Fin m → ℝ) : ∑ j, ‖cvec x j‖ ^ 2 = x ⬝ᵥ x := by
  simp only [dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Complex.normSq_eq_norm_sq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [cvec, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- **`Re(v)ᵀS Re(v) = ½(Re(v^*Sv) + Re(vᵀSv))`** for real `S`. -/
lemma re_quad_real (S : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℂ) :
    (fun i => (v i).re) ⬝ᵥ (S *ᵥ fun i => (v i).re) =
      ((star v ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ v)).re + (v ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ v)).re) / 2 := by
  obtain ⟨h1, h2⟩ := cgram_decomp S v v
  rw [h1, h2]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- **The operator bound on the realified Gram matrix**: for real symmetric `S`, if `Re((Uc)^*S(Uc)) ≤ g₁|c|²` and
`Re((Uc)ᵀS(Uc)) ≤ g₂|c|²` for all `c`, then `A_RᵀSA_R ⪯ ½(g₁+g₂)I`. -/
theorem realGram_op_le {S : Matrix (Fin k) (Fin k) ℝ} (hST : Sᵀ = S) (U : Matrix (Fin k) (Fin m) ℂ)
    {g₁ g₂ : ℝ}
    (h1 : ∀ c : Fin m → ℂ, (star (U *ᵥ c) ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ (U *ᵥ c))).re ≤
      g₁ * ∑ j, ‖c j‖ ^ 2)
    (h2 : ∀ c : Fin m → ℂ, ((U *ᵥ c) ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ (U *ᵥ c))).re ≤
      g₂ * ∑ j, ‖c j‖ ^ 2) :
    (((g₁ + g₂) / 2) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) -
      (realCols U)ᵀ * S * realCols U).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.sub ?_ ?_
    · simp [IsHermitian]
    · simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, hST, Matrix.mul_assoc]
  · simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    have e : x ⬝ᵥ (((realCols U)ᵀ * S * realCols U) *ᵥ x) =
        (realCols U *ᵥ x) ⬝ᵥ (S *ᵥ (realCols U *ᵥ x)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [e, realCols_mulVec, re_quad_real, ← normSq_cvec]
    have := h1 (cvec x)
    have := h2 (cvec x)
    linarith

/-- **The HS test with complex test vectors and an operator bound** (the operator form of
`trace_info_ge_test_complex`): for `Σ ≻ 0`, real symmetric `Σ̇`, complex `U` and Hermitian `𝔅`, if
`Re((Uc)^*Σ(Uc)) ≤ g₁|c|²` and `Re((Uc)ᵀΣ(Uc)) ≤ g₂|c|²`, `g = ½(g₁+g₂) > 0` and `Re tr(𝔅²) > 0`, then
`(Re tr(𝔅U^*Σ̇U))²/(g²·2Re tr(𝔅²)) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`. -/
theorem trace_info_ge_test_complex_op {S Sd : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hSd : Sdᵀ = Sd)
    (U : Matrix (Fin k) (Fin m) ℂ) {Bc : Matrix (Fin m) (Fin m) ℂ} (hB : Bc.IsHermitian) {g₁ g₂ : ℝ}
    (hg0 : 0 < (g₁ + g₂) / 2)
    (h1 : ∀ c : Fin m → ℂ, (star (U *ᵥ c) ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ (U *ᵥ c))).re ≤
      g₁ * ∑ j, ‖c j‖ ^ 2)
    (h2 : ∀ c : Fin m → ℂ, ((U *ᵥ c) ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ (U *ᵥ c))).re ≤
      g₂ * ∑ j, ‖c j‖ ^ 2)
    (hBt : 0 < (Bc * Bc).trace.re) :
    (Bc * (Uᴴ * Sd.map (fun x : ℝ => (x : ℂ)) * U)).trace.re ^ 2 /
        (((g₁ + g₂) / 2) ^ 2 * (2 * (Bc * Bc).trace.re)) ≤
      (S⁻¹ * Sd * S⁻¹ * Sd).trace := by
  have hST : Sᵀ = S := by
    have := hS.1
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have h := trace_info_ge_test hS hSd (realCols U) (realBlk_transpose hB) hg0
    (realGram_op_le hST U h1 h2) (by rw [trace_realBlk_sq]; linarith)
  rwa [trace_realify, trace_realBlk_sq] at h

/-- **The transpose form is dominated by the Hermitian form** for real positive semidefinite `S`:
`Re(vᵀSv) = Re v·S Re v - Im v·S Im v ≤ Re(v^*Sv)`. -/
lemma re_transpose_quad_le {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (v : Fin k → ℂ) :
    (v ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ v)).re ≤ (star v ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ v)).re := by
  obtain ⟨h1, h2⟩ := cgram_decomp S v v
  rw [h1, h2]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have := hS.dotProduct_mulVec_nonneg (fun i => (v i).im)
  simp only [star_trivial] at this
  linarith

/-- **The HS test with complex test vectors and one operator bound**: for `Σ ≻ 0`, real symmetric `Σ̇`, complex
`U` and Hermitian `𝔅`, if `Re((Uc)^*Σ(Uc)) ≤ g|c|²` for all `c` (`g > 0`) and `Re tr(𝔅²) > 0`, then
`(Re tr(𝔅U^*Σ̇U))²/(g²·2Re tr(𝔅²)) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` (the transpose form is bounded by `re_transpose_quad_le`). -/
theorem trace_info_ge_test_complex_op' {S Sd : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hSd : Sdᵀ = Sd)
    (U : Matrix (Fin k) (Fin m) ℂ) {Bc : Matrix (Fin m) (Fin m) ℂ} (hB : Bc.IsHermitian) {g : ℝ} (hg0 : 0 < g)
    (h1 : ∀ c : Fin m → ℂ, (star (U *ᵥ c) ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ (U *ᵥ c))).re ≤
      g * ∑ j, ‖c j‖ ^ 2)
    (hBt : 0 < (Bc * Bc).trace.re) :
    (Bc * (Uᴴ * Sd.map (fun x : ℝ => (x : ℂ)) * U)).trace.re ^ 2 / (g ^ 2 * (2 * (Bc * Bc).trace.re)) ≤
      (S⁻¹ * Sd * S⁻¹ * Sd).trace := by
  have h := trace_info_ge_test_complex_op hS hSd U hB (g₁ := g) (g₂ := g) (by linarith) h1
    (fun c => (re_transpose_quad_le hS.posSemidef (U *ᵥ c)).trans (h1 c)) hBt
  rwa [show (g + g) / 2 = g by ring] at h

end MLEJets.Periodic.Lower
