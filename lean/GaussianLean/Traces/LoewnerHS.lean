import GaussianLean.Traces.Projections
import GaussianLean.Matrices.Whitening

/-!
# Hilbert–Schmidt and Loewner trace bounds for real matrices

Trace tools (used in the MLE-jets paper for the residual moments of the likelihood theorem). All matrices are real
`Fin k × Fin k`; operator-norm bounds are written in Loewner form `(c • 1 - AᵀA).PosSemidef` (`‖A‖_op² ≤ c`).

## Main results

* `trace_mul_nonneg_of_posSemidef`: `tr(XY) ≥ 0` for `X, Y ⪰ 0` (any index type).
* `trace_mul_self_nonneg`: `tr(A²) ≥ 0` for symmetric `A` (`= ‖A‖²_HS`), `trace_mul_self_eq_sum_sq`.
* `trace_hs_mul_le`: `‖AB‖²_HS ≤ c ‖B‖²_HS` if `AᵀA ⪯ c I` (i.e. `‖AB‖_HS ≤ ‖A‖_op‖B‖_HS`).
* `trace_sq_congr_le`: `tr((BABᵀ)²) ≤ c² tr(A²)` if `BᵀB ⪯ c I`, `A` symmetric.
* `trace_sq_mono`: `tr(DGDG) ≤ tr(DHDH)` if `0 ⪯ G ⪯ H`, `D` symmetric.
* `trace_sq_reweight_le`: `tr((Σ₀^{1/2}Σ⁻¹DΣ⁻¹Σ₀^{1/2})²) ≤ λ² tr(Σ⁻¹DΣ⁻¹D)` if `Σ₀ ⪯ λΣ`.
* `inv_le_of_le`: `cI ⪯ Σ ⇒ Σ⁻¹ ⪯ c⁻¹I`; `invSqrt_opBound`: `cI ⪯ Σ ⇒ ‖Σ^{-1/2}‖²_op ≤ c⁻¹` (Loewner form).
* `trace_sq_sum_le`: `tr((∑ᵢ Aᵢ)²) ≤ n ∑ᵢ tr(Aᵢ²)` for symmetric `Aᵢ`; `trace_sq_add_le` (`n = 2`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace GaussianLean

open Matrix
open scoped MatrixOrder

variable {k : ℕ}

lemma conjT (A : Matrix (Fin k) (Fin k) ℝ) : Aᴴ = Aᵀ := conjTranspose_eq_transpose_of_trivial A

/-- Congruence of a positive semidefinite matrix by a real matrix: `B X Bᵀ ⪰ 0`. -/
lemma posSemidef_congr {X : Matrix (Fin k) (Fin k) ℝ} (hX : X.PosSemidef) (B : Matrix (Fin k) (Fin k) ℝ) :
    (B * X * Bᵀ).PosSemidef := by
  simpa [conjT] using hX.mul_mul_conjTranspose_same B

/-- Congruence by a transpose: `Bᵀ X B ⪰ 0`. -/
lemma posSemidef_congr' {X : Matrix (Fin k) (Fin k) ℝ} (hX : X.PosSemidef) (B : Matrix (Fin k) (Fin k) ℝ) :
    (Bᵀ * X * B).PosSemidef := by
  simpa [conjT] using hX.conjTranspose_mul_mul_same B

/-- **`tr(XY) ≥ 0` for positive semidefinite `X`, `Y`** (`Y = √Y √Y`; any index type). -/
lemma trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  have hR : CFC.sqrt Y * CFC.sqrt Y = Y := CFC.sqrt_mul_sqrt_self Y hY.nonneg
  have hT : (CFC.sqrt Y)ᵀ = CFC.sqrt Y := by
    have := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Y)).isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have h := (hX.mul_mul_conjTranspose_same (CFC.sqrt Y)).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial, hT, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hR] at h
  exact h

/-- `tr(A²) = ∑ A_{ab}²` for symmetric `A`. -/
lemma trace_mul_self_eq_sum_sq {A : Matrix (Fin k) (Fin k) ℝ} (hA : Aᵀ = A) :
    (A * A).trace = ∑ a, ∑ b, A a b ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M a b) hA
  simp only [transpose_apply] at this
  rw [this]

/-- `tr(A²) ≥ 0` for symmetric `A`. -/
lemma trace_mul_self_nonneg {A : Matrix (Fin k) (Fin k) ℝ} (hA : Aᵀ = A) : 0 ≤ (A * A).trace := by
  rw [trace_mul_self_eq_sum_sq hA]; positivity

/-- **`‖AB‖_HS ≤ ‖A‖_op ‖B‖_HS`** in squared Loewner form: if `AᵀA ⪯ c I` then `tr((AB)ᵀ(AB)) ≤ c tr(BᵀB)`. -/
lemma trace_hs_mul_le {A : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (h : (c • 1 - Aᵀ * A).PosSemidef)
    (B : Matrix (Fin k) (Fin k) ℝ) : ((A * B)ᵀ * (A * B)).trace ≤ c * (Bᵀ * B).trace := by
  have h0 := (posSemidef_congr' h B).trace_nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    trace_smul, smul_eq_mul] at h0
  rw [Matrix.transpose_mul]
  have e : (Bᵀ * Aᵀ * (A * B)).trace = (Bᵀ * (Aᵀ * A) * B).trace := by simp only [Matrix.mul_assoc]
  linarith

/-- Positive semidefinite real matrices are symmetric. -/
lemma posSemidef_transpose_eq {G : Matrix (Fin k) (Fin k) ℝ} (hG : G.PosSemidef) : Gᵀ = G := by
  simpa [conjT] using hG.isHermitian.eq

/-- **Congruence bound**: if `BᵀB ⪯ c I`, `c ≥ 0` and `A` is symmetric, `tr((BABᵀ)²) ≤ c² tr(A²)`. -/
lemma trace_sq_congr_le {A B : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hc : 0 ≤ c) (h : (c • 1 - Bᵀ * B).PosSemidef)
    (hA : Aᵀ = A) : ((B * A * Bᵀ) * (B * A * Bᵀ)).trace ≤ c ^ 2 * (A * A).trace := by
  have hs : (B * A * Bᵀ)ᵀ = B * A * Bᵀ := by simp [Matrix.transpose_mul, hA, Matrix.mul_assoc]
  have h1 := trace_hs_mul_le h (A * Bᵀ)
  have e1 : ((A * Bᵀ)ᵀ * (A * Bᵀ)).trace = ((B * A)ᵀ * (B * A)).trace := by
    simp only [Matrix.transpose_mul, transpose_transpose, hA]
    rw [trace_mul_comm]
  have h2 := trace_hs_mul_le h A
  rw [hA] at h2
  rw [e1] at h1
  have e0 : ((B * A * Bᵀ) * (B * A * Bᵀ)).trace = ((B * (A * Bᵀ))ᵀ * (B * (A * Bᵀ))).trace := by
    rw [show B * (A * Bᵀ) = B * A * Bᵀ from (Matrix.mul_assoc _ _ _).symm, hs]
  rw [e0]
  calc _ ≤ c * ((B * A)ᵀ * (B * A)).trace := h1
    _ ≤ c * (c * (A * A).trace) := by gcongr
    _ = c ^ 2 * (A * A).trace := by ring

/-- **Loewner monotonicity of `tr(DGDG)`**: if `0 ⪯ G ⪯ H` and `D` is symmetric, `tr(DGDG) ≤ tr(DHDH)`. -/
lemma trace_sq_mono {D G H : Matrix (Fin k) (Fin k) ℝ} (hD : Dᵀ = D) (hG : G.PosSemidef)
    (hGH : (H - G).PosSemidef) : (D * G * D * G).trace ≤ (D * H * D * H).trace := by
  have hH : H.PosSemidef := by simpa using hGH.add hG
  have h1 := trace_mul_nonneg_of_posSemidef (by simpa [hD] using posSemidef_congr hG D) hGH
  have h2 := trace_mul_nonneg_of_posSemidef (by simpa [hD] using posSemidef_congr hH D) hGH
  have e : (D * G * D * H).trace = (D * H * D * G).trace := by
    calc (D * G * D * H).trace = (D * G * D * H)ᵀ.trace := (trace_transpose _).symm
      _ = (H * D * G * D).trace := by
        simp only [Matrix.transpose_mul, hD, posSemidef_transpose_eq hG, posSemidef_transpose_eq hH, Matrix.mul_assoc]
      _ = (D * H * D * G).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_sub, trace_sub] at h1 h2
  linarith

/-- **Reweighting bound**: if `Σ ≻ 0`, `Σ₀ ⪰ 0`, `Σ₀ ⪯ λΣ` and `D` is symmetric,
`tr((Σ₀^{1/2}Σ⁻¹DΣ⁻¹Σ₀^{1/2})²) ≤ λ² tr(Σ⁻¹DΣ⁻¹D)`. -/
lemma trace_sq_reweight_le {S S₀ D : Matrix (Fin k) (Fin k) ℝ} {lam : ℝ} (hS : S.PosDef) (hS₀ : S₀.PosSemidef)
    (hle : (lam • S - S₀).PosSemidef) (hD : Dᵀ = D) :
    ((CFC.sqrt S₀ * S⁻¹ * D * S⁻¹ * CFC.sqrt S₀) * (CFC.sqrt S₀ * S⁻¹ * D * S⁻¹ * CFC.sqrt S₀)).trace ≤
      lam ^ 2 * (S⁻¹ * D * S⁻¹ * D).trace := by
  have hR : CFC.sqrt S₀ * CFC.sqrt S₀ = S₀ := CFC.sqrt_mul_sqrt_self S₀ hS₀.nonneg
  have hR' : ∀ X, CFC.sqrt S₀ * (CFC.sqrt S₀ * X) = S₀ * X := fun X => by rw [← Matrix.mul_assoc, hR]
  have hSt : Sᵀ = S := posSemidef_transpose_eq hS.posSemidef
  have hSi : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hSt]
  have hu : IsUnit S.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  have hSiS : S⁻¹ * S * S⁻¹ = S⁻¹ := by rw [nonsing_inv_mul _ hu, Matrix.one_mul]
  have hG : (S⁻¹ * S₀ * S⁻¹).PosSemidef := by simpa [hSi] using posSemidef_congr hS₀ S⁻¹
  have hGH : (lam • S⁻¹ - S⁻¹ * S₀ * S⁻¹).PosSemidef := by
    have := posSemidef_congr hle S⁻¹
    rwa [hSi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hSiS] at this
  have hmono := trace_sq_mono hD hG hGH
  have eL : ((CFC.sqrt S₀ * S⁻¹ * D * S⁻¹ * CFC.sqrt S₀) * (CFC.sqrt S₀ * S⁻¹ * D * S⁻¹ * CFC.sqrt S₀)).trace =
      (D * (S⁻¹ * S₀ * S⁻¹) * D * (S⁻¹ * S₀ * S⁻¹)).trace := by
    have eR : D * (S⁻¹ * S₀ * S⁻¹) * D * (S⁻¹ * S₀ * S⁻¹) = (D * S⁻¹ * S₀ * S⁻¹ * D * S⁻¹ * S₀) * S⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [eR, trace_mul_comm (D * S⁻¹ * S₀ * S⁻¹ * D * S⁻¹ * S₀) S⁻¹]
    simp only [Matrix.mul_assoc, hR']
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc, hR]
  have eR : (D * (lam • S⁻¹) * D * (lam • S⁻¹)).trace = lam ^ 2 * (S⁻¹ * D * S⁻¹ * D).trace := by
    have : D * (lam • S⁻¹) * D * (lam • S⁻¹) = (lam * lam) • (D * (S⁻¹ * D * S⁻¹)) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rw [this, trace_smul, smul_eq_mul, trace_mul_comm, sq]
  rw [eL]; rw [eR] at hmono; exact hmono

/-- **Inverse is Loewner antitone against scalars**: `cI ⪯ Σ`, `c > 0`, `Σ ≻ 0` ⇒ `Σ⁻¹ ⪯ c⁻¹I`. -/
lemma inv_le_of_le {S : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hle : (S - c • 1).PosSemidef) : (c⁻¹ • 1 - S⁻¹).PosSemidef := by
  have hW := invSqrt_whiten hS
  have hinv : S⁻¹ = invSqrt S * (invSqrt S)ᵀ := by
    rw [inv_eq_of_whiten hW, transpose_invSqrt]
  have h1 := posSemidef_congr hle (invSqrt S)
  rw [Matrix.mul_sub, Matrix.sub_mul, hW, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← hinv] at h1
  have h2 := h1.smul (inv_nonneg.2 hc.le)
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h2
  exact h2

/-- **`‖Σ^{-1/2}‖²_op ≤ c⁻¹`** from `cI ⪯ Σ` (Loewner form, for `trace_hs_mul_le`/`trace_sq_congr_le`). -/
lemma invSqrt_opBound {S : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hle : (S - c • 1).PosSemidef) : (c⁻¹ • 1 - (invSqrt S)ᵀ * invSqrt S).PosSemidef := by
  rw [← inv_eq_of_whiten (invSqrt_whiten hS)]
  exact inv_le_of_le hc hS hle

/-- **`tr((∑ᵢ Aᵢ)²) ≤ n ∑ᵢ tr(Aᵢ²)`** for symmetric `Aᵢ` (`n = |s|`). -/
lemma trace_sq_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin k) (Fin k) ℝ) (hA : ∀ i, (A i)ᵀ = A i) :
    ((∑ i ∈ s, A i) * (∑ i ∈ s, A i)).trace ≤ s.card * ∑ i ∈ s, (A i * A i).trace := by
  have hsum : (∑ i ∈ s, A i)ᵀ = ∑ i ∈ s, A i := by rw [transpose_sum]; exact Finset.sum_congr rfl fun i _ => hA i
  rw [trace_mul_self_eq_sum_sq hsum]
  simp only [trace_mul_self_eq_sum_sq (hA _)]
  have hab : ∀ a b, (∑ i ∈ s, A i) a b ^ 2 ≤ s.card * ∑ i ∈ s, A i a b ^ 2 := fun a b => by
    simpa [Matrix.sum_apply] using sq_sum_le_card_mul_sum_sq (α := ℝ) (s := s) (f := fun i => A i a b)
  calc _ ≤ ∑ a, ∑ b, (s.card : ℝ) * ∑ i ∈ s, A i a b ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hab a b
    _ = _ := by
      simp only [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- `tr((A+B)²) ≤ 2(tr A² + tr B²)` for symmetric `A`, `B`. -/
lemma trace_sq_add_le {A B : Matrix (Fin k) (Fin k) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    ((A + B) * (A + B)).trace ≤ 2 * ((A * A).trace + (B * B).trace) := by
  have := trace_sq_sum_le Finset.univ ![A, B] (fun i => by fin_cases i <;> simp [hA, hB])
  simpa [Fin.sum_univ_two] using this

end GaussianLean
