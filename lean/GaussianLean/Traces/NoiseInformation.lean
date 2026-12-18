import GaussianLean.Traces.LoewnerHS
import GaussianLean.Matrices.SimultaneousDiag
import GaussianLean.Elementary.ScalarOrders

/-!
# Information about a noise variance: trace bounds

For a covariance `Σ = F + sI` with `F ⪰ 0` and `s > 0` (a signal covariance plus white noise of variance `s`):

* `noise_trace_gap`: `0 ≤ n/s² - tr(Σ⁻²) ≤ (2/s²)·tr(FΣ⁻¹)` (eigenvalue computation: with the eigenvalues `λ_k ≥ 0` of `F`,
  the gap is `∑ λ_k(λ_k+2s)/{s²(λ_k+s)²}` and each term is at most `2λ_k/{s²(λ_k+s)}`; scalar core `noise_eigen_gap`, `Elementary/ScalarOrders`).
* `trace_inv_mul_inv_le`: for `Σ ≻ 0` with `Σ ⪰ sI` and `A ⪰ 0`, `0 ≤ tr(Σ⁻¹AΣ⁻¹) ≤ s⁻¹·tr(Σ⁻¹A)` (i.e.
  `tr(ΠSΠS_ε) ≤ ‖S_ε‖_op tr(ΠSΠ)` in matrix form).
* `abs_trace_inv_mul_inv_sub_le`: for `A = A⁺ - A⁻` with `A^± ⪰ 0`,
  `|tr(Σ⁻¹AΣ⁻¹)| ≤ s⁻¹(tr(Σ⁻¹A⁺) + tr(Σ⁻¹A⁻))`.

Used for `prop:nlnoise` of the MLE-jets paper. All class 1.
-/

namespace GaussianLean

open Matrix
open scoped MatrixOrder

variable {n : ℕ}

/-- **Noise-variance information gap.** For `F ⪰ 0`, `s > 0`, `Σ = F + sI`:
`0 ≤ n/s² - tr(Σ⁻¹Σ⁻¹) ≤ (2/s²) tr(FΣ⁻¹)`. -/
theorem noise_trace_gap {F : Matrix (Fin n) (Fin n) ℝ} (hF : F.PosSemidef) {s : ℝ} (hs : 0 < s) :
    0 ≤ (n : ℝ) / s ^ 2 - ((F + s • 1)⁻¹ * (F + s • 1)⁻¹).trace ∧
    (n : ℝ) / s ^ 2 - ((F + s • 1)⁻¹ * (F + s • 1)⁻¹).trace ≤ 2 / s ^ 2 * (F * (F + s • 1)⁻¹).trace := by
  have hH := hF.isHermitian
  obtain ⟨hFeq, hV⟩ := real_spectral F hH
  set V : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set lam := hH.eigenvalues
  have hVt : V * Vᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    simpa [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hl : ∀ i, 0 ≤ lam i := hF.eigenvalues_nonneg
  have hpos : ∀ i, 0 < lam i + s := fun i => by linarith [hl i]
  have hS : F + s • 1 = V * diagonal (fun i => lam i + s) * Vᵀ := by
    rw [show diagonal (fun i => lam i + s) = diagonal (fun i => lam i) + s • 1 by
      rw [smul_one_eq_diagonal, diagonal_add], Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hVt, ← hFeq]
  have hinv : (F + s • 1)⁻¹ = V * diagonal (fun i => (lam i + s)⁻¹) * Vᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [hS, show V * diagonal (fun i => (lam i + s)⁻¹) * Vᵀ * (V * diagonal (fun i => lam i + s) * Vᵀ) =
      V * (diagonal (fun i => (lam i + s)⁻¹) * (Vᵀ * V) * diagonal (fun i => lam i + s)) * Vᵀ by
        simp only [Matrix.mul_assoc], hV, Matrix.mul_one, diagonal_mul_diagonal]
    rw [show (fun i => (lam i + s)⁻¹ * (lam i + s)) = fun _ => (1 : ℝ) from
      funext fun i => inv_mul_cancel₀ (hpos i).ne', diagonal_one, Matrix.mul_one, hVt]
  have htr2 : ((F + s • 1)⁻¹ * (F + s • 1)⁻¹).trace = ∑ i, 1 / (lam i + s) ^ 2 := by
    rw [hinv, show V * diagonal (fun i => (lam i + s)⁻¹) * Vᵀ * (V * diagonal (fun i => (lam i + s)⁻¹) * Vᵀ) =
      V * (diagonal (fun i => (lam i + s)⁻¹) * (Vᵀ * V) * diagonal (fun i => (lam i + s)⁻¹) * Vᵀ) by
        simp only [Matrix.mul_assoc], hV, Matrix.mul_one, diagonal_mul_diagonal, Matrix.trace_mul_comm,
      Matrix.mul_assoc, hV, Matrix.mul_one, trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => by rw [one_div, sq, mul_inv]
  have htr1 : (F * (F + s • 1)⁻¹).trace = ∑ i, lam i / (lam i + s) := by
    rw [hinv]
    conv_lhs => rw [hFeq]
    rw [show V * diagonal (fun i => lam i) * Vᵀ * (V * diagonal (fun i => (lam i + s)⁻¹) * Vᵀ) =
      V * (diagonal (fun i => lam i) * (Vᵀ * V) * diagonal (fun i => (lam i + s)⁻¹) * Vᵀ) by
        simp only [Matrix.mul_assoc], hV, Matrix.mul_one, diagonal_mul_diagonal, Matrix.trace_mul_comm,
      Matrix.mul_assoc, hV, Matrix.mul_one, trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]
  rw [htr2, htr1]
  exact (noise_eigen_gap lam s hs hl).2

/-- **Cross information with the noise direction.** For `Σ ≻ 0` with `Σ ⪰ sI` (`s > 0`) and `A ⪰ 0`:
`0 ≤ tr(Σ⁻¹AΣ⁻¹) ≤ s⁻¹ tr(Σ⁻¹A)`. -/
theorem trace_inv_mul_inv_le {S A : Matrix (Fin n) (Fin n) ℝ} {s : ℝ} (hs : 0 < s) (hS : S.PosDef)
    (hle : (S - s • 1).PosSemidef) (hA : A.PosSemidef) :
    0 ≤ (S⁻¹ * A * S⁻¹).trace ∧ (S⁻¹ * A * S⁻¹).trace ≤ s⁻¹ * (S⁻¹ * A).trace := by
  set B := invSqrt S
  have hBt : Bᵀ = B := transpose_invSqrt S
  have hinv : S⁻¹ = B * B := by rw [inv_eq_of_whiten (invSqrt_whiten hS), hBt]
  have hX : (B * A * Bᵀ).PosSemidef := posSemidef_congr hA B
  rw [hBt] at hX
  have hY := inv_le_of_le hs hS hle
  have hSi : (S⁻¹).PosSemidef := hS.inv.posSemidef
  have e1 : (S⁻¹ * A * S⁻¹).trace = (B * A * B * S⁻¹).trace := by
    rw [hinv, show B * B * A * (B * B) = B * (B * A * B * B) by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : (S⁻¹ * A).trace = (B * A * B).trace := by
    rw [hinv, Matrix.mul_assoc, trace_mul_comm]
  have h0 := trace_mul_nonneg_of_posSemidef hX hSi
  have h1 := trace_mul_nonneg_of_posSemidef hX hY
  rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul] at h1
  refine ⟨e1 ▸ h0, ?_⟩
  rw [e1, e2]; linarith

/-- **`|tr(Σ⁻¹(A⁺-A⁻)Σ⁻¹)| ≤ s⁻¹(tr(Σ⁻¹A⁺) + tr(Σ⁻¹A⁻))`** for `A^± ⪰ 0`, `Σ ⪰ sI`. -/
theorem abs_trace_inv_mul_inv_sub_le {S Ap Am : Matrix (Fin n) (Fin n) ℝ} {s : ℝ} (hs : 0 < s) (hS : S.PosDef)
    (hle : (S - s • 1).PosSemidef) (hAp : Ap.PosSemidef) (hAm : Am.PosSemidef) :
    |(S⁻¹ * (Ap - Am) * S⁻¹).trace| ≤ s⁻¹ * ((S⁻¹ * Ap).trace + (S⁻¹ * Am).trace) := by
  obtain ⟨p0, p1⟩ := trace_inv_mul_inv_le hs hS hle hAp
  obtain ⟨m0, m1⟩ := trace_inv_mul_inv_le hs hS hle hAm
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, abs_le]
  constructor <;> nlinarith

/-! ## Scalar and quadratic-form steps -/

/-- **Normalized entry from bounds**: `|x| ≤ a`, `0 < b ≤ yz` give `|x/√(yz)| ≤ √(a²/b)`. -/
theorem abs_div_sqrt_le_of_le {x a b y z : ℝ} (hxa : |x| ≤ a) (hb : 0 < b) (hbyz : b ≤ y * z) :
    |x / Real.sqrt (y * z)| ≤ Real.sqrt (a ^ 2 / b) := by
  have hyz : 0 < y * z := lt_of_lt_of_le hb hbyz
  have ha : 0 ≤ a := le_trans (abs_nonneg _) hxa
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hyz), div_le_iff₀ (Real.sqrt_pos.mpr hyz)]
  calc |x| ≤ a := hxa
    _ = Real.sqrt (a ^ 2 / b) * Real.sqrt b := by
        rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hb.ne', Real.sqrt_sq ha]
    _ ≤ Real.sqrt (a ^ 2 / b) * Real.sqrt (y * z) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbyz) (Real.sqrt_nonneg _)

/-- **Splitting a quadratic form along one coordinate.** For symmetric `A`, `w = v + t e_e` with
`v = w` with its `e`-coordinate set to `0` and `t = w_e`:
`wᵀAw = vᵀAv + 2t·vᵀAe_e + t²A_ee`. -/
theorem quad_split_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : Aᵀ = A)
    (w : ι → ℝ) (e : ι) :
    w ⬝ᵥ (A *ᵥ w) = Function.update w e 0 ⬝ᵥ (A *ᵥ Function.update w e 0) +
      2 * w e * (Function.update w e 0 ⬝ᵥ (A *ᵥ Pi.single e 1)) + w e ^ 2 * A e e := by
  set v := Function.update w e 0
  set E : ι → ℝ := Pi.single e 1
  have hw : w = v + w e • E := by
    ext i
    by_cases h : i = e
    · subst h; simp [v, E]
    · simp [v, E, h]
  have hsym : E ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ E) := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA]
  have hEE : E ⬝ᵥ (A *ᵥ E) = A e e := by simp [E, mulVec_single_one, single_one_dotProduct]
  conv_lhs => rw [hw]
  rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, hsym, hEE]
  simp only [smul_eq_mul]
  ring
