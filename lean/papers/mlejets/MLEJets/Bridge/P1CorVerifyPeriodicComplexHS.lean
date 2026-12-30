import MLEJets.Bridge.P1CorVerifyPeriodicRealifyOp
import MLEJets.Bridge.P1CorVerifyPeriodicTaperBand

/-!
# `cor:verify`(b), periodic designs, part 36: the complex Hilbert--Schmidt test without realification

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound*: the Cauchy--Schwarz inequality in the (complex)
Hilbert--Schmidt inner product, `tr(ΠSΠS) ≥ (Re⟨ΠSΠ, B⟩_HS)²/‖B‖²_HS`, `B = Ũ𝔅Ũ^*`, `‖B‖²_HS = tr(𝔅𝒢𝔅𝒢)`.

The realified route (`trace_info_ge_test_complex_op'`, part 31) with the Hermitian bound alone gives
`(Re tr)²/(g²·2tr𝔅²)`, a factor `2` below the paper's constant when the frequency set covers the whole cell. Here the
complex test is used directly:

* **`posDef_map_ofReal`**: a real positive definite matrix is positive definite over `ℂ`;
* **`trace_info_ge_test_complex_hs`**: for real `Σ ≻ 0`, real symmetric `Σ̇`, complex `U` and Hermitian `𝔅`,
  `(Re tr(𝔅U^*Σ̇U))² ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)·Re tr(𝔅𝒢𝔅𝒢)`, `𝒢 = U^*ΣU` (no factor `2`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.Lower

open Matrix
open scoped ComplexOrder

variable {k m : ℕ}

lemma map_ofReal_mul (A B : Matrix (Fin k) (Fin k) ℝ) :
    (A * B).map (fun x : ℝ => (x : ℂ)) = A.map (fun x : ℝ => (x : ℂ)) * B.map (fun x : ℝ => (x : ℂ)) := by
  ext i j; simp [Matrix.mul_apply]

lemma trace_map_ofReal (A : Matrix (Fin k) (Fin k) ℝ) :
    (A.map (fun x : ℝ => (x : ℂ))).trace = (A.trace : ℂ) := by
  simp [Matrix.trace]

/-- A real positive definite matrix is positive definite over `ℂ`. -/
lemma posDef_map_ofReal {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    (S.map (fun x : ℝ => (x : ℂ))).PosDef := by
  have hST : Sᵀ = S := by
    have := hS.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    have := congrFun (congrFun hST j) i
    simp only [transpose_apply] at this
    simp [conjTranspose_apply, this]
  · obtain ⟨h1, -⟩ := cgram_decomp S x x
    rw [h1]
    set r : Fin k → ℝ := fun i => (x i).re
    set s : Fin k → ℝ := fun i => (x i).im
    have hsym : r ⬝ᵥ (S *ᵥ s) = s ⬝ᵥ (S *ᵥ r) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hST, dotProduct_comm]
    have hr0 := hS.posSemidef.dotProduct_mulVec_nonneg r
    have hs0 := hS.posSemidef.dotProduct_mulVec_nonneg s
    simp only [star_trivial] at hr0 hs0
    have hpos : 0 < r ⬝ᵥ (S *ᵥ r) + s ⬝ᵥ (S *ᵥ s) := by
      by_cases hr : r = 0
      · have hs : s ≠ 0 := by
          intro hs; apply hx; funext i; apply Complex.ext
          · exact congrFun hr i
          · exact congrFun hs i
        have := hS.dotProduct_mulVec_pos hs
        simp only [star_trivial] at this
        linarith
      · have := hS.dotProduct_mulVec_pos hr
        simp only [star_trivial] at this
        linarith
    rw [hsym, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
    exact_mod_cast hpos

/-- `Re tr(ZΣZΣ) ≥ 0` for Hermitian `Z` and real `Σ ≻ 0`. -/
lemma re_trace_sandwich_nonneg {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {Z : Matrix (Fin k) (Fin k) ℂ}
    (hZ : Z.IsHermitian) :
    0 ≤ (Z * S.map (fun x : ℝ => (x : ℂ)) * Z * S.map (fun x : ℝ => (x : ℂ))).trace.re := by
  set Sc := S.map (fun x : ℝ => (x : ℂ))
  have hSc := posDef_map_ofReal hS
  have hdet : IsUnit Sc.det := (Matrix.isUnit_iff_isUnit_det _).mp hSc.isUnit
  have h := MLEJets.Periodic.trace_GinvM_sq_nonneg hSc.inv hZ
  rw [Matrix.nonsing_inv_nonsing_inv _ hdet] at h
  have e : (Sc * Z * Sc * Z).trace = (Z * Sc * Z * Sc).trace := by
    rw [show Sc * Z * Sc * Z = Sc * (Z * Sc * Z) by simp only [Matrix.mul_assoc], trace_mul_comm]
  rwa [e] at h

/-- **The complex HS test** (`thm:gdperiodic`, lower bound, Cauchy--Schwarz in the HS inner product): for real
`Σ ≻ 0`, real symmetric `Σ̇`, complex `U` and Hermitian `𝔅`,
`(Re tr(𝔅U^*Σ̇U))² ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)·Re tr(𝔅𝒢𝔅𝒢)`, `𝒢 = U^*ΣU`. -/
theorem trace_info_ge_test_complex_hs {S Sd : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hSd : Sdᵀ = Sd)
    (U : Matrix (Fin k) (Fin m) ℂ) {Bc : Matrix (Fin m) (Fin m) ℂ} (hB : Bc.IsHermitian) :
    (Bc * (Uᴴ * Sd.map (fun x : ℝ => (x : ℂ)) * U)).trace.re ^ 2 ≤
      (S⁻¹ * Sd * S⁻¹ * Sd).trace *
        (Bc * (Uᴴ * S.map (fun x : ℝ => (x : ℂ)) * U) * Bc * (Uᴴ * S.map (fun x : ℝ => (x : ℂ)) * U)).trace.re := by
  have hST : Sᵀ = S := by
    have := hS.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hdetR : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have hSi : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdetR
  have hSi' : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdetR
  set Sc := S.map (fun x : ℝ => (x : ℂ))
  set Sdc := Sd.map (fun x : ℝ => (x : ℂ))
  set X : Matrix (Fin k) (Fin k) ℂ := (S⁻¹ * Sd * S⁻¹).map (fun x : ℝ => (x : ℂ))
  set T : Matrix (Fin k) (Fin k) ℂ := U * Bc * Uᴴ
  set Q : Matrix (Fin k) (Fin k) ℂ → Matrix (Fin k) (Fin k) ℂ → ℝ := fun Z W => (Z * Sc * W * Sc).trace.re
  -- `X` is Hermitian (real symmetric)
  have hXt : (S⁻¹ * Sd * S⁻¹)ᵀ = S⁻¹ * Sd * S⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hST, hSd, Matrix.mul_assoc]
  have hXh : X.IsHermitian := by
    ext i j
    have := congrFun (congrFun hXt j) i
    simp only [transpose_apply] at this
    simp [X, conjTranspose_apply, this]
  have hTh : T.IsHermitian := by
    simp only [T, IsHermitian, Matrix.conjTranspose_mul, conjTranspose_conjTranspose, hB.eq, Matrix.mul_assoc]
  -- the three entries of the Gram form
  have hQX : Q X X = (S⁻¹ * Sd * S⁻¹ * Sd).trace := by
    have e : X * Sc * X * Sc = (S⁻¹ * Sd * S⁻¹ * Sd).map (fun x : ℝ => (x : ℂ)) := by
      have e0 : S⁻¹ * Sd * S⁻¹ * S * (S⁻¹ * Sd * S⁻¹) * S = S⁻¹ * Sd * S⁻¹ * Sd := by
        simp only [Matrix.mul_assoc, hSi, Matrix.mul_one]
      rw [← e0]
      simp only [X, Sc, map_ofReal_mul]
    simp only [Q, e, trace_map_ofReal, Complex.ofReal_re]
  have hQXT : Q X T = (Bc * (Uᴴ * Sdc * U)).trace.re := by
    have e1 : Sc * X * Sc = Sdc := by
      have e0 : S * (S⁻¹ * Sd * S⁻¹) * S = Sd := by
        simp only [Matrix.mul_assoc, hSi, Matrix.mul_nonsing_inv_cancel_left _ _ hdetR, Matrix.mul_one]
      rw [show Sdc = (S * (S⁻¹ * Sd * S⁻¹) * S).map (fun x : ℝ => (x : ℂ)) by rw [e0]]
      simp only [X, Sc, map_ofReal_mul]
    have e : (X * Sc * T * Sc).trace = (Bc * (Uᴴ * Sdc * U)).trace := by
      calc (X * Sc * T * Sc).trace = (Sc * (X * Sc * T)).trace := by
            rw [show X * Sc * T * Sc = (X * Sc * T) * Sc from rfl, trace_mul_comm]
        _ = (Sc * X * Sc * T).trace := by simp only [Matrix.mul_assoc]
        _ = (Sdc * U * Bc * Uᴴ).trace := by rw [e1]; simp only [T, Matrix.mul_assoc]
        _ = (Uᴴ * (Sdc * U * Bc)).trace := by rw [trace_mul_comm]
        _ = ((Uᴴ * Sdc * U) * Bc).trace := by simp only [Matrix.mul_assoc]
        _ = (Bc * (Uᴴ * Sdc * U)).trace := by rw [trace_mul_comm]
    simp only [Q, e]
  have hQTX : Q T X = Q X T := by
    simp only [Q]
    rw [show T * Sc * X * Sc = (T * Sc) * (X * Sc) by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hQT : Q T T = (Bc * (Uᴴ * Sc * U) * Bc * (Uᴴ * Sc * U)).trace.re := by
    simp only [Q]
    congr 1
    calc (T * Sc * T * Sc).trace = (U * (Bc * Uᴴ * Sc * U * Bc * Uᴴ * Sc)).trace := by
          simp only [T, Matrix.mul_assoc]
      _ = (Bc * Uᴴ * Sc * U * Bc * Uᴴ * Sc * U).trace := by
          rw [trace_mul_comm]
      _ = _ := by simp only [Matrix.mul_assoc]
  -- expansion of `Q(X - tT, X - tT)`
  have hexp : ∀ t : ℝ, Q (X - (t : ℂ) • T) (X - (t : ℂ) • T) = Q X X - 2 * t * Q X T + t ^ 2 * Q T T := by
    intro t
    have hc : (T * Sc * X * Sc).trace = (X * Sc * T * Sc).trace := by
      rw [show T * Sc * X * Sc = (T * Sc) * (X * Sc) by simp only [Matrix.mul_assoc], trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul, hc,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
    ring
  have hnn : ∀ t : ℝ, 0 ≤ Q X X - 2 * t * Q X T + t ^ 2 * Q T T := fun t => by
    rw [← hexp t]
    refine re_trace_sandwich_nonneg hS (hXh.sub ?_)
    simp only [IsHermitian, conjTranspose_smul, hTh.eq, Complex.star_def, Complex.conj_ofReal]
  have hT0 : 0 ≤ Q T T := re_trace_sandwich_nonneg hS hTh
  rw [← hQX, ← hQT, ← hQXT]
  rcases hT0.lt_or_eq with hpos | hzero
  · have h := hnn (Q X T / Q T T)
    have e : Q X X - 2 * (Q X T / Q T T) * Q X T + (Q X T / Q T T) ^ 2 * Q T T =
        Q X X - Q X T ^ 2 / Q T T := by field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hpos] at h
    linarith
  · rw [← hzero, mul_zero]
    by_contra hne
    have hb : Q X T ≠ 0 := fun h0 => hne (by rw [h0]; norm_num)
    have h := hnn ((Q X X + 1) / (2 * Q X T))
    rw [← hzero] at h
    have e : 2 * ((Q X X + 1) / (2 * Q X T)) * Q X T = Q X X + 1 := by field_simp
    rw [e] at h
    linarith

section Op

open scoped MatrixOrder

/-- **`Re tr(XY) ≥ 0` for positive semidefinite complex `X`, `Y`** (`Y = √Y√Y`). -/
lemma re_trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace.re := by
  have hR : CFC.sqrt Y * CFC.sqrt Y = Y := CFC.sqrt_mul_sqrt_self Y hY.nonneg
  have hT : (CFC.sqrt Y)ᴴ = CFC.sqrt Y := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Y)).isHermitian.eq
  have h := (hX.mul_mul_conjTranspose_same (CFC.sqrt Y)).trace_nonneg
  rw [hT, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hR] at h
  exact (Complex.nonneg_iff.1 h).1

/-- **Complex trace monotonicity**: `0 ⪯ G ⪯ H`, `D` Hermitian ⇒ `Re tr(DGDG) ≤ Re tr(DHDH)`. -/
lemma re_trace_sq_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {D G H : Matrix ι ι ℂ} (hD : D.IsHermitian)
    (hG : G.PosSemidef) (hGH : (H - G).PosSemidef) : (D * G * D * G).trace.re ≤ (D * H * D * H).trace.re := by
  have hH : H.PosSemidef := by simpa using hGH.add hG
  have c1 : (D * G * D).PosSemidef := by simpa [hD.eq] using hG.mul_mul_conjTranspose_same D
  have c2 : (D * H * D).PosSemidef := by simpa [hD.eq] using hH.mul_mul_conjTranspose_same D
  have h1 := re_trace_mul_nonneg_of_posSemidef c1 hGH
  have h2 := re_trace_mul_nonneg_of_posSemidef c2 hGH
  have e : (D * G * D * H).trace = (D * H * D * G).trace := by
    calc (D * G * D * H).trace = (H * (D * G * D)).trace := trace_mul_comm _ _
      _ = (H * D * G * D).trace := by simp only [Matrix.mul_assoc]
      _ = (D * H * D * G).trace := by
        rw [show H * D * G * D = (H * D * G) * D by rfl, trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_sub, trace_sub, Complex.sub_re] at h1 h2
  rw [e] at h1
  linarith

end Op

section Op2

open scoped MatrixOrder ComplexOrder

/-- **The complex HS test with one operator bound, sharp constant**: for real `Σ ≻ 0`, real symmetric `Σ̇`, complex
`U` and Hermitian `𝔅`, if `Re((Uc)^*Σ(Uc)) ≤ g|c|²` for all `c` (`g > 0`) and `Re tr(𝔅²) > 0`, then
`(Re tr(𝔅U^*Σ̇U))²/(g²·Re tr(𝔅²)) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`: the factor `2` of `trace_info_ge_test_complex_op'` is gone. -/
theorem trace_info_ge_test_complex_op_sharp {S Sd : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hSd : Sdᵀ = Sd)
    (U : Matrix (Fin k) (Fin m) ℂ) {Bc : Matrix (Fin m) (Fin m) ℂ} (hB : Bc.IsHermitian) {g : ℝ} (hg0 : 0 < g)
    (h1 : ∀ c : Fin m → ℂ, (star (U *ᵥ c) ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ (U *ᵥ c))).re ≤
      g * ∑ j, ‖c j‖ ^ 2)
    (hBt : 0 < (Bc * Bc).trace.re) :
    (Bc * (Uᴴ * Sd.map (fun x : ℝ => (x : ℂ)) * U)).trace.re ^ 2 / (g ^ 2 * (Bc * Bc).trace.re) ≤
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
  have hmono := re_trace_sq_mono hB hG hgG
  have e : (Bc * ((g : ℂ) • 1) * Bc * ((g : ℂ) • 1)).trace.re = g ^ 2 * (Bc * Bc).trace.re := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
  rw [e] at hmono
  have ha := GaussianLean.trace_inv_mul_self_nonneg hS hSd
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := hCS
    _ ≤ (S⁻¹ * Sd * S⁻¹ * Sd).trace * (g ^ 2 * (Bc * Bc).trace.re) := mul_le_mul_of_nonneg_left hmono ha

end Op2

end MLEJets.Periodic.Lower
