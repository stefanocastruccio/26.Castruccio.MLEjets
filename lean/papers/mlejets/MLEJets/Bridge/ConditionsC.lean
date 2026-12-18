import MLEJets.Bridge.ConditionsA
import MLEJets.LkBounds
import GaussianLean.GaussianMeasures.KLComparison
import GaussianLean.Matrices.QuadFormBounds

/-!
# Bridge 1, part (c): the conditions of `likThm_c1/c2/c4_of_gaussian` from the hypotheses of `sec:lk-hyp`

Base point `(ϑ₀, η)`. In the whitened coordinates of `η₀` (representation `R : FinRep q N m`, `ConditionsA`), the
covariance at `(0, η)` is `S = I + E`, `E = E_{0,η} = Φᵀdiag(r_{0,η})Φ`, and its derivative in the direction `u_a` is
`B_a = Φᵀdiag(∂_{u_a}r_{0,η})Φ`; at `η₀`, `B_a = Dₐ = B₀ₐ`. The experiment at `η` is Gaussian with a whitening `Wₙ`
(`WWᵀ = S`) and derivative matrices `D'ₐ` in the `η`-whitened coordinates (`W D'ₐ Wᵀ = B_a`: the same covariance
derivative in the two coordinate systems). The proof of `thm:lk-main`(c) (`sec:lk-proofc`) uses:
1. the eigenvalues of `I + E` lie in `[c₁, C₁]` (hypothesis of (c));
2. `‖E‖_HS ≤ ‖R^η‖_μ ≤ C` ((F3), `lem:lk-bounds`(iv));
3. `‖B₀‖_op → 0` ((F2)), `‖B₀‖²_HS ≤ C` ((F3), (F4));
4. `‖B - B₀‖_HS → 0` (`lem:lk-bounds`(iv));
5. `tr(B₀E) → 0` (low/high-frequency split, (F3), (F5), (N)).
From these, with `Ŵ = S⁻¹BS⁻¹` (the paper's `W`): `‖Ŵ - B₀‖_HS → 0`, `tr(S⁻¹B) - tr Ŵ = tr(ŴE) → 0`,
`½tr(ŴₐB_b) - ½tr(B₀ₐB₀_b) → 0`, which are exactly the conditions `htrM`, `hshift` of `likThm_c2_of_gaussianAt`
and the conclusion of (c1); (c3) is proved here under the paper's spectral condition (the library's
`IsGaussianExperAt.mutContig` assumes `‖WWᵀ - I‖ ≤ ½`, which the paper's hypotheses do **not** give: `E_{0,η}` is
bounded in Hilbert–Schmidt norm but need not be small in operator norm).

## Main results

* `trace_core`: the deterministic matrix step (items 1–5 ⇒ the three limits above) — class 1;
* `mutContig_one_add_of_eigen`: `N(0,I)` and `N(0,I+Eₙ)` are mutually contiguous if the eigenvalues of `I + Eₙ` lie in
  `[c, C]` and `tr(Eₙ²) ≤ C'` (KL criterion; paper's (c3)) — class 1;
* `FinRep.trace_Eeta_le`, `FinRep.tendsto_trace_Beta_sub`, `FinRep.tendsto_trace_D_mul_Eeta`: items 2, 4, 5 from the
  matrix forms of (F3), (F4), (F5), (N) (`lem:lk-bounds`(iv), finite form) — class 1;
* `FinRep.conditions_c_of_hyps`: `htrM`, `hshift`, the (c1) limit, the (c3) contiguity inputs;
* `FinRep.likThm_c1_of_hyps`, `likThm_c2_of_hyps`, `likThm_c3_of_hyps`, `likThm_c4_of_hyps`: the conclusions of the
  fields `c1`–`c4` of `LikThm` for the Gaussian experiment, from the paper's hypotheses of (c) in matrix form
  (for (c4), (B) at `η` is the matrix form `LocalM` of the base-point representation `R'`).

All results here are class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean.Skeleton.LK ProbabilityTheory
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

/-! ## Hilbert–Schmidt bounds -/

section HS

variable {k : ℕ}

/-- The squared Hilbert–Schmidt norm `‖X‖²_HS = tr(XᵀX)`. -/
noncomputable def hs2 (X : Matrix (Fin k) (Fin k) ℝ) : ℝ := (Xᵀ * X).trace

lemma hs2_nonneg (X : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ hs2 X := trace_transpose_mul_self_nonneg' X

lemma hs2_transpose (X : Matrix (Fin k) (Fin k) ℝ) : hs2 Xᵀ = hs2 X := by
  simp [hs2, Matrix.trace_mul_comm X Xᵀ]

lemma hs2_of_symm {X : Matrix (Fin k) (Fin k) ℝ} (h : Xᵀ = X) : hs2 X = (X * X).trace := by rw [hs2, h]

lemma hs2_neg (X : Matrix (Fin k) (Fin k) ℝ) : hs2 (-X) = hs2 X := by simp [hs2]

lemma hs2_add_le (X Y : Matrix (Fin k) (Fin k) ℝ) : hs2 (X + Y) ≤ 2 * hs2 X + 2 * hs2 Y := by
  have h := hs2_nonneg (X - Y)
  have e : hs2 (X + Y) + hs2 (X - Y) = 2 * hs2 X + 2 * hs2 Y := by
    simp only [hs2, Matrix.transpose_add, Matrix.transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, trace_add, trace_sub]
    ring
  linarith

lemma hs2_sub_le (X Y : Matrix (Fin k) (Fin k) ℝ) : hs2 (X - Y) ≤ 2 * hs2 X + 2 * hs2 Y := by
  simpa [sub_eq_add_neg, hs2_neg] using hs2_add_le X (-Y)

lemma hs2_mul_left (A X : Matrix (Fin k) (Fin k) ℝ) : hs2 (A * X) ≤ ‖A‖ ^ 2 * hs2 X :=
  trace_transpose_mul_le_opNorm A X

lemma norm_transpose' (A : Matrix (Fin k) (Fin k) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  have e : Aᵀ = Aᴴ := by ext i j; simp
  rw [e, l2_opNorm_conjTranspose]

lemma hs2_mul_right (X A : Matrix (Fin k) (Fin k) ℝ) : hs2 (X * A) ≤ hs2 X * ‖A‖ ^ 2 := by
  rw [← hs2_transpose, Matrix.transpose_mul, mul_comm, ← norm_transpose' A, ← hs2_transpose X]
  exact hs2_mul_left _ _

/-- Cauchy–Schwarz for symmetric matrices in `hs2` form. -/
lemma abs_trace_mul_le_hs2 {X Y : Matrix (Fin k) (Fin k) ℝ} (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    |(X * Y).trace| ≤ √(hs2 X) * √(hs2 Y) := by
  rw [hs2_of_symm hX, hs2_of_symm hY]
  exact abs_trace_mul_le (isHermitian_of_transpose_eq hX) (isHermitian_of_transpose_eq hY)

/-- **Trace against a compression** (`|tr(XY)| ≤ ‖X‖_op ‖Y‖₁`, `‖ΠGΠ‖₁ ≤ tr(Π|G|Π)`):
`|tr(A Φᵀdiag(g)Φ)| ≤ ‖A‖ ∑ₖ |gₖ| μ⁰ₖ`. -/
lemma abs_trace_mul_symMat_le {K : ℕ} (Φ : Matrix (Fin K) (Fin k) ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (g : Fin K → ℝ) : |(A * symMat Φ g).trace| ≤ ‖A‖ * ∑ j, |g j| * specW Φ j := by
  have e : (A * symMat Φ g).trace = ∑ j, g j * (Φ j ⬝ᵥ (A *ᵥ Φ j)) := by
    rw [symMat, Matrix.mul_assoc, ← Matrix.mul_assoc A, Matrix.trace_mul_comm]
    simp only [trace, diag, Matrix.mul_apply, transpose_apply, dotProduct, mulVec,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show (∑ x, diagonal g j x * Φ x l) = g j * Φ j l by simp [diagonal_apply]]
    ring
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  calc |g j| * |Φ j ⬝ᵥ (A *ᵥ Φ j)| ≤ |g j| * (‖A‖ * specW Φ j) :=
        mul_le_mul_of_nonneg_left ((GaussianLean.abs_dotProduct_mulVec_le_opNorm A (Φ j)).trans_eq
          (by simp [specW, dotProduct, sq])) (abs_nonneg _)
    _ = _ := by ring

/-- `‖(I + E)⁻¹‖ ≤ c⁻¹` when the eigenvalues of `I + E` are at least `c > 0`. -/
lemma norm_inv_one_add_le {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ 1 + hE.eigenvalues i) : ‖(1 + E)⁻¹‖ ≤ c⁻¹ := by
  rw [inv_one_add_eq_specFun hE (fun i => (lt_of_lt_of_le hc (h i)).ne'), norm_specFun]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hp : 0 < 1 + hE.eigenvalues i := lt_of_lt_of_le hc (h i)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp)]
  exact inv_anti₀ hc (h i)

lemma isUnit_det_one_add {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ 1 + hE.eigenvalues i) : IsUnit (1 + E).det := by
  rw [det_one_add_eq_prod hE, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ => (lt_of_lt_of_le hc (h i)).ne'

/-- **The algebraic identity of `sec:lk-proofc`**: with `S = I + E` invertible,
`S⁻¹BS⁻¹ - B₀ = S⁻¹(B - B₀)S⁻¹ - S⁻¹(EB₀)S⁻¹ - B₀ES⁻¹`. -/
lemma W_sub_eq {E B B₀ : Matrix (Fin k) (Fin k) ℝ} (hS : IsUnit (1 + E).det) :
    (1 + E)⁻¹ * B * (1 + E)⁻¹ - B₀ =
      (1 + E)⁻¹ * (B - B₀) * (1 + E)⁻¹ - (1 + E)⁻¹ * (E * B₀) * (1 + E)⁻¹ - B₀ * E * (1 + E)⁻¹ := by
  set Si := (1 + E)⁻¹
  have h1 : Si * E = 1 - Si := by
    have := nonsing_inv_mul (1 + E) hS; rw [Matrix.mul_add, Matrix.mul_one] at this
    calc Si * E = (Si + Si * E) - Si := by abel
      _ = 1 - Si := by rw [this]
  have h2 : E * Si = 1 - Si := by
    have := mul_nonsing_inv (1 + E) hS; rw [Matrix.add_mul, Matrix.one_mul] at this
    calc E * Si = (Si + E * Si) - Si := by abel
      _ = 1 - Si := by rw [this]
  have e1 : Si * (E * B₀) * Si = (1 - Si) * B₀ * Si := by rw [← Matrix.mul_assoc, h1]
  have e2 : B₀ * E * Si = B₀ * (1 - Si) := by rw [Matrix.mul_assoc, h2]
  rw [e1, e2]; noncomm_ring

/-- **The shift identity**: `tr(S⁻¹B) - tr(S⁻¹BS⁻¹) = tr(S⁻¹BS⁻¹E)` (`tr((I+E)⁻¹B_a) = tr W_a + tr(W_aE)`,
proof of `lem:lk-quad`). -/
lemma trace_shift_eq {E B : Matrix (Fin k) (Fin k) ℝ} (hS : IsUnit (1 + E).det) :
    ((1 + E)⁻¹ * B).trace - ((1 + E)⁻¹ * B * (1 + E)⁻¹).trace = ((1 + E)⁻¹ * B * (1 + E)⁻¹ * E).trace := by
  have h1 : (1 + E)⁻¹ * E = 1 - (1 + E)⁻¹ := by
    have := nonsing_inv_mul (1 + E) hS; rw [Matrix.mul_add, Matrix.mul_one] at this
    calc (1 + E)⁻¹ * E = ((1 + E)⁻¹ + (1 + E)⁻¹ * E) - (1 + E)⁻¹ := by abel
      _ = 1 - (1 + E)⁻¹ := by rw [this]
  have e : (1 + E)⁻¹ * B * (1 + E)⁻¹ * E = (1 + E)⁻¹ * B * ((1 + E)⁻¹ * E) := Matrix.mul_assoc _ _ _
  rw [e, h1, Matrix.mul_sub, Matrix.mul_one, trace_sub]

lemma inv_one_add_transpose {E : Matrix (Fin k) (Fin k) ℝ} (hE : Eᵀ = E) : ((1 + E)⁻¹)ᵀ = (1 + E)⁻¹ := by
  rw [transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one, hE]

lemma sandwich_transpose {S B : Matrix (Fin k) (Fin k) ℝ} (hS : Sᵀ = S) (hB : Bᵀ = B) :
    (S * B * S)ᵀ = S * B * S := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hS, hB, Matrix.mul_assoc]

end HS

/-! ## The deterministic core of `sec:lk-proofc` -/

section Core

variable {m : ℕ → ℕ} {q : ℕ}

private lemma tendsto_of_abs_le {x b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ᶠ n in atTop, |x n| ≤ b n) :
    Tendsto x atTop (𝓝 0) :=
  squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using h) hb

/-- **Deterministic core of the proof of (c)** (`sec:lk-proofc`, items (1)–(4) and the bound on `tr(B₀E)`). Let
`Eₙ`, `Bₙₐ`, `B₀ₙₐ` be symmetric with, for large `n`, the eigenvalues of `I + Eₙ` at least `c > 0`, `tr(Eₙ²) ≤ C_E`,
`tr(B₀ₙₐ²) ≤ C_B`; and `‖B₀ₙₐ‖_op → 0`, `tr((Bₙₐ - B₀ₙₐ)²) → 0`, `tr(B₀ₙₐEₙ) → 0`. Then, with `Sₙ = I + Eₙ`,
`Ŵₙₐ = S⁻¹BₙₐS⁻¹`:
(i) `tr((Ŵₙₐ - B₀ₙₐ)²) → 0`; (ii) `tr(S⁻¹Bₙₐ) - tr(Ŵₙₐ) → 0`; (iii) `½tr(ŴₙₐBₙ_b) - ½tr(B₀ₙₐB₀ₙ_b) → 0`. -/
theorem trace_core (E : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (B B₀ : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hEs : ∀ n, (E n)ᵀ = E n) (hBs : ∀ n a, (B n a)ᵀ = B n a) (hB₀s : ∀ n a, (B₀ n a)ᵀ = B₀ n a)
    {c : ℝ} (hc : 0 < c)
    (heig : ∀ᶠ n in atTop, ∀ i, c ≤ 1 + (isHermitian_of_transpose_eq (hEs n)).eigenvalues i)
    {CE CB : ℝ} (hE : ∀ᶠ n in atTop, (E n * E n).trace ≤ CE) (hB₀ : ∀ᶠ n in atTop, ∀ a, (B₀ n a * B₀ n a).trace ≤ CB)
    (hB₀n : ∀ a, Tendsto (fun n => ‖B₀ n a‖) atTop (𝓝 0))
    (hBB : ∀ a, Tendsto (fun n => ((B n a - B₀ n a) * (B n a - B₀ n a)).trace) atTop (𝓝 0))
    (hBE : ∀ a, Tendsto (fun n => (B₀ n a * E n).trace) atTop (𝓝 0)) :
    (∀ a, Tendsto (fun n => (((1 + E n)⁻¹ * B n a * (1 + E n)⁻¹ - B₀ n a) *
      ((1 + E n)⁻¹ * B n a * (1 + E n)⁻¹ - B₀ n a)).trace) atTop (𝓝 0)) ∧
    (∀ a, Tendsto (fun n => ((1 + E n)⁻¹ * B n a).trace - ((1 + E n)⁻¹ * B n a * (1 + E n)⁻¹).trace)
      atTop (𝓝 0)) ∧
    (∀ a b, Tendsto (fun n => ((1 + E n)⁻¹ * B n a * (1 + E n)⁻¹ * B n b).trace / 2 -
      (B₀ n a * B₀ n b).trace / 2) atTop (𝓝 0)) := by
  set Si : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => (1 + E n)⁻¹ with hSi
  have hSis : ∀ n, (Si n)ᵀ = Si n := fun n => inv_one_add_transpose (hEs n)
  have hWs : ∀ n a, (Si n * B n a * Si n - B₀ n a)ᵀ = Si n * B n a * Si n - B₀ n a := fun n a => by
    rw [Matrix.transpose_sub, sandwich_transpose (hSis n) (hBs n a), hB₀s]
  have hEv : ∀ᶠ n in atTop, ‖Si n‖ ≤ c⁻¹ ∧ IsUnit (1 + E n).det := heig.mono fun n h =>
    ⟨norm_inv_one_add_le _ hc h, isUnit_det_one_add _ hc h⟩
  have hc1 : 0 ≤ c⁻¹ := by positivity
  -- (i)
  have hi : ∀ a, Tendsto (fun n => ((Si n * B n a * Si n - B₀ n a) * (Si n * B n a * Si n - B₀ n a)).trace)
      atTop (𝓝 0) := by
    intro a
    have hb : Tendsto (fun n => 4 * c⁻¹ ^ 4 * ((B n a - B₀ n a) * (B n a - B₀ n a)).trace +
        (4 * c⁻¹ ^ 4 * CE + 2 * c⁻¹ ^ 2 * CE) * ‖B₀ n a‖ ^ 2) atTop (𝓝 0) := by
      have h := ((hBB a).const_mul (4 * c⁻¹ ^ 4)).add
        (((hB₀n a).pow 2).const_mul (4 * c⁻¹ ^ 4 * CE + 2 * c⁻¹ ^ 2 * CE))
      rw [show (0 : ℝ) = 4 * c⁻¹ ^ 4 * 0 + (4 * c⁻¹ ^ 4 * CE + 2 * c⁻¹ ^ 2 * CE) * 0 ^ 2 by ring]
      exact h
    refine tendsto_of_abs_le hb ?_
    filter_upwards [hEv, hE] with n ⟨hn, hu⟩ hEn
    have hEn' : hs2 (E n) ≤ CE := by rwa [hs2_of_symm (hEs n)]
    have hBB' : hs2 (B n a - B₀ n a) = ((B n a - B₀ n a) * (B n a - B₀ n a)).trace :=
      hs2_of_symm (by rw [Matrix.transpose_sub, hBs, hB₀s])
    have hSi2 : ‖Si n‖ ^ 2 ≤ c⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hSi4 : ‖Si n‖ ^ 2 * ‖Si n‖ ^ 2 ≤ c⁻¹ ^ 4 := by nlinarith [sq_nonneg ‖Si n‖]
    have hX1 : hs2 (Si n * (B n a - B₀ n a) * Si n) ≤ c⁻¹ ^ 4 * hs2 (B n a - B₀ n a) := by
      calc _ ≤ ‖Si n‖ ^ 2 * hs2 ((B n a - B₀ n a) * Si n) := by rw [Matrix.mul_assoc]; exact hs2_mul_left _ _
        _ ≤ ‖Si n‖ ^ 2 * (hs2 (B n a - B₀ n a) * ‖Si n‖ ^ 2) := by gcongr; exact hs2_mul_right _ _
        _ ≤ _ := by nlinarith [hs2_nonneg (B n a - B₀ n a)]
    have hEB : hs2 (E n * B₀ n a) ≤ CE * ‖B₀ n a‖ ^ 2 :=
      (hs2_mul_right _ _).trans (mul_le_mul_of_nonneg_right hEn' (sq_nonneg _))
    have hX2 : hs2 (Si n * (E n * B₀ n a) * Si n) ≤ c⁻¹ ^ 4 * (CE * ‖B₀ n a‖ ^ 2) := by
      calc _ ≤ ‖Si n‖ ^ 2 * hs2 ((E n * B₀ n a) * Si n) := by rw [Matrix.mul_assoc]; exact hs2_mul_left _ _
        _ ≤ ‖Si n‖ ^ 2 * (hs2 (E n * B₀ n a) * ‖Si n‖ ^ 2) := by gcongr; exact hs2_mul_right _ _
        _ ≤ c⁻¹ ^ 4 * hs2 (E n * B₀ n a) := by nlinarith [hs2_nonneg (E n * B₀ n a)]
        _ ≤ _ := by gcongr
    have hX3 : hs2 (B₀ n a * E n * Si n) ≤ c⁻¹ ^ 2 * (CE * ‖B₀ n a‖ ^ 2) := by
      calc _ ≤ hs2 (B₀ n a * E n) * ‖Si n‖ ^ 2 := hs2_mul_right _ _
        _ ≤ hs2 (B₀ n a * E n) * c⁻¹ ^ 2 := by gcongr; exact hs2_nonneg _
        _ ≤ (‖B₀ n a‖ ^ 2 * hs2 (E n)) * c⁻¹ ^ 2 := by gcongr; exact hs2_mul_left _ _
        _ ≤ (‖B₀ n a‖ ^ 2 * CE) * c⁻¹ ^ 2 := by gcongr
        _ = _ := by ring
    rw [← hs2_of_symm (hWs n a), abs_of_nonneg (hs2_nonneg _)]
    have hW := W_sub_eq (B := B n a) (B₀ := B₀ n a) hu
    rw [show Si n * B n a * Si n - B₀ n a = (1 + E n)⁻¹ * B n a * (1 + E n)⁻¹ - B₀ n a from rfl, hW]
    have hsum := (hs2_sub_le _ (B₀ n a * E n * Si n)).trans (add_le_add (mul_le_mul_of_nonneg_left (hs2_sub_le
      (Si n * (B n a - B₀ n a) * Si n) (Si n * (E n * B₀ n a) * Si n)) (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)
    refine hsum.trans ?_
    rw [hBB'] at hX1
    nlinarith [hX1, hX2, hX3]
  -- (ii)
  have hii : ∀ a, Tendsto (fun n => (Si n * B n a).trace - (Si n * B n a * Si n).trace) atTop (𝓝 0) := by
    intro a
    have hEs' : ∀ᶠ n in atTop, √(hs2 (E n)) ≤ √CE := by
      filter_upwards [hE] with n hn; rw [hs2_of_symm (hEs n)]; exact Real.sqrt_le_sqrt hn
    have hb : Tendsto (fun n => √(((Si n * B n a * Si n - B₀ n a) * (Si n * B n a * Si n - B₀ n a)).trace) * √CE
        + |(B₀ n a * E n).trace|) atTop (𝓝 0) := by
      simpa using (((hi a).sqrt).mul_const √CE).add (hBE a).abs
    refine tendsto_of_abs_le hb ?_
    filter_upwards [hEv, hEs'] with n ⟨_, hu⟩ hEn
    rw [hSi, trace_shift_eq hu, ← hSi]
    have e : (Si n * B n a * Si n * E n).trace =
        ((Si n * B n a * Si n - B₀ n a) * E n).trace + (B₀ n a * E n).trace := by
      rw [Matrix.sub_mul, trace_sub]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_trace_mul_le_hs2 (hWs n a) (hEs n)).trans ?_
    rw [hs2_of_symm (hWs n a)]
    exact mul_le_mul_of_nonneg_left hEn (Real.sqrt_nonneg _)
  -- (iii)
  have hiii : ∀ a b, Tendsto (fun n => (Si n * B n a * Si n * B n b).trace / 2 - (B₀ n a * B₀ n b).trace / 2)
      atTop (𝓝 0) := by
    intro a b
    have hb : Tendsto (fun n => (√(((Si n * B n a * Si n - B₀ n a) * (Si n * B n a * Si n - B₀ n a)).trace)
        * √(2 * CB + 2 * ((B n b - B₀ n b) * (B n b - B₀ n b)).trace) +
        √CB * √(((B n b - B₀ n b) * (B n b - B₀ n b)).trace)) / 2) atTop (𝓝 0) := by
      have h1 := ((hi a).sqrt).mul (((hBB b).const_mul 2).const_add (2 * CB)).sqrt
      have h2 := ((hBB b).sqrt).const_mul √CB
      simpa using (h1.add h2).div_const 2
    refine tendsto_of_abs_le hb ?_
    filter_upwards [hB₀] with n hB0n
    have hBBs : (B n b - B₀ n b)ᵀ = B n b - B₀ n b := by rw [Matrix.transpose_sub, hBs, hB₀s]
    have e : (Si n * B n a * Si n * B n b).trace - (B₀ n a * B₀ n b).trace =
        ((Si n * B n a * Si n - B₀ n a) * B n b).trace + (B₀ n a * (B n b - B₀ n b)).trace := by
      rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub]; ring
    have hBb : hs2 (B n b) ≤ 2 * CB + 2 * ((B n b - B₀ n b) * (B n b - B₀ n b)).trace := by
      have := hs2_add_le (B₀ n b) (B n b - B₀ n b)
      rw [add_sub_cancel, hs2_of_symm (hB₀s n b), hs2_of_symm hBBs] at this
      linarith [hB0n b]
    rw [← sub_div, abs_div, abs_two, e]
    gcongr
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_trace_mul_le_hs2 (hWs n a) (hBs n b)).trans ?_
      rw [hs2_of_symm (hWs n a)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBb) (Real.sqrt_nonneg _)
    · refine (abs_trace_mul_le_hs2 (hB₀s n a) hBBs).trans ?_
      rw [hs2_of_symm (hB₀s n a), hs2_of_symm hBBs]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hB0n a)) (Real.sqrt_nonneg _)
  exact ⟨hi, hii, hiii⟩

end Core

/-! ## Contiguity under the paper's spectral condition (c3) -/

section Contig

open InformationTheory

variable {k : ℕ}

lemma posDef_one_add_of_eigen {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ 1 + hE.eigenvalues i) : (1 + E).PosDef := by
  rw [one_add_eq_specFun hE]
  exact posDef_specFun hE fun i => lt_of_lt_of_le hc (h i)

/-- **KL bounds under a spectral condition**: if the eigenvalues of `I + E` lie in `[c, C]`, `c > 0`, then
`KL(N(0,I+E) ‖ N(0,I)) ≤ tr(E²)/(2c)` and `KL(N(0,I) ‖ N(0,I+E)) ≤ C tr(E²)/(2c²)` (`lem:lk-quad`, the two-sided
bounds; via `klDiv_multivariateGaussian_comparable`). -/
theorem toReal_klDiv_one_add_le_of_eigen {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian) {c C : ℝ}
    (hc : 0 < c) (h : ∀ i, c ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ C) :
    (klDiv (multivariateGaussian 0 (1 + E)) (multivariateGaussian 0 1)).toReal ≤ (E * E).trace / (2 * c) ∧
      (klDiv (multivariateGaussian 0 1) (multivariateGaussian 0 (1 + E))).toReal ≤
        C * (E * E).trace / (2 * c ^ 2) := by
  obtain ⟨hspec, hVV⟩ := GaussianLean.real_spectral E hE
  set V : Matrix (Fin k) (Fin k) ℝ := (hE.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  set lam : Fin k → ℝ := fun i => 1 + hE.eigenvalues i
  have hB0 : Vᵀ * 1 * Vᵀᵀ = 1 := by rw [transpose_transpose, Matrix.mul_one, hVV]
  have hB1 : Vᵀ * (1 + E) * Vᵀᵀ = diagonal lam := by
    rw [transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV]
    conv_lhs => rw [hspec]
    rw [show Vᵀ * (V * diagonal (fun i => hE.eigenvalues i) * Vᵀ) * V =
      (Vᵀ * V) * diagonal (fun i => hE.eigenvalues i) * (Vᵀ * V) by simp only [Matrix.mul_assoc], hVV,
      Matrix.one_mul, Matrix.mul_one, ← diagonal_one, diagonal_add]
  have hB : IsUnit Vᵀ := GaussianLean.isUnit_of_congr_one hB0
  have hcmp := GaussianLean.klDiv_multivariateGaussian_comparable 1 (1 + E) Vᵀ Matrix.PosDef.one
    (posDef_one_add_of_eigen hE hc fun i => (h i).1) hB lam hc (fun i => h i) hB0 hB1
  have hS : ∑ i, (lam i - 1) ^ 2 = (E * E).trace := by
    rw [trace_mul_self_eq_sum_sq hE]; simp [lam]
  rw [hS] at hcmp
  obtain ⟨-, h2, -, h4⟩ := hcmp
  refine ⟨h2.trans (le_of_eq (by ring)), h4.trans (le_of_eq ?_)⟩
  rcases eq_or_ne C 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- **(c3) under the paper's spectral condition**: if `Eₙ` is symmetric, the eigenvalues of `I + Eₙ` lie in `[c, C]`
(`c > 0`) and `tr(Eₙ²) ≤ C'` for large `n`, then `N(0, I)` and `N(0, I + Eₙ)` are mutually contiguous. -/
theorem mutContig_one_add_of_eigen {m : ℕ → ℕ} (E : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hE : ∀ n, (E n).IsHermitian) {c C : ℝ} (hc : 0 < c)
    (heig : ∀ᶠ n in atTop, ∀ i, c ≤ 1 + (hE n).eigenvalues i ∧ 1 + (hE n).eigenvalues i ≤ C) {C' : ℝ}
    (htr : ∀ᶠ n in atTop, (E n * E n).trace ≤ C') :
    AsymptoticStats.MutContig (Ω := fun n => EuclideanSpace ℝ (Fin (m n))) (fun _ => multivariateGaussian 0 1)
      (fun n => multivariateGaussian 0 (1 + E n)) := by
  refine mutContig_of_klDiv_le _ _ (K := ENNReal.ofReal (|C'| / (2 * c) + |C| * |C'| / (2 * c ^ 2)))
    ENNReal.ofReal_ne_top ?_ ?_
  · filter_upwards [heig, htr] with n hn ht
    have hpd := posDef_one_add_of_eigen (hE n) hc fun i => (hn i).1
    rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top 1 (1 + E n) Matrix.PosDef.one hpd)]
    refine ENNReal.ofReal_le_ofReal ((toReal_klDiv_one_add_le_of_eigen (hE n) hc hn).1.trans ?_)
    have h0 := trace_mul_self_nonneg (hE n)
    have : (E n * E n).trace / (2 * c) ≤ |C'| / (2 * c) := by
      gcongr; exact ht.trans (le_abs_self _)
    have : 0 ≤ |C| * |C'| / (2 * c ^ 2) := by positivity
    linarith
  · filter_upwards [heig, htr] with n hn ht
    have hpd := posDef_one_add_of_eigen (hE n) hc fun i => (hn i).1
    rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top (1 + E n) 1 hpd Matrix.PosDef.one)]
    refine ENNReal.ofReal_le_ofReal ((toReal_klDiv_one_add_le_of_eigen (hE n) hc hn).2.trans ?_)
    have h0 := trace_mul_self_nonneg (hE n)
    have : C * (E n * E n).trace / (2 * c ^ 2) ≤ |C| * |C'| / (2 * c ^ 2) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc C * (E n * E n).trace ≤ |C| * (E n * E n).trace := mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |C| * |C'| := mul_le_mul_of_nonneg_left (ht.trans (le_abs_self _)) (abs_nonneg _)
    have : 0 ≤ |C'| / (2 * c) := by positivity
    linarith

end Contig

/-! ## Items 2, 4, 5 from (F3)–(F5), (N): `lem:lk-bounds`(iv), finite form -/

/-- `x ≥ 0` eventually and `x ≤ ε` eventually for every `ε > 0` give `x → 0`. -/
lemma tendsto_zero_of_eventually_le {x : ℕ → ℝ} (h0 : ∀ᶠ n in atTop, 0 ≤ x n)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, x n ≤ ε) : Tendsto x atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => h0.mono fun n hn => lt_of_lt_of_le hb hn, fun b hb => ?_⟩
  filter_upwards [h (b / 2) (by linarith)] with n hn
  linarith

/-- Splitting a finite sum at radius `A`. -/
lemma sum_split {K : ℕ} (ρ : Fin K → ℝ) (A : ℝ) (f : Fin K → ℝ) :
    ∑ j, f j = ∑ j ∈ Finset.univ.filter (fun j => ρ j ≤ A), f j +
      ∑ j ∈ Finset.univ.filter (fun j => A < ρ j), f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => ρ j ≤ A) f]
  simp only [not_le]

namespace FinRep

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} (R : FinRep q N m)

/-- The perturbation at the base point, in the coordinates of `η₀`: `E_{0,η} = Φᵀdiag(r_{0,η})Φ`. -/
noncomputable def Eeta (n : ℕ) (η : N) : Matrix (Fin (m n)) (Fin (m n)) ℝ := symMat (R.Φ n) (R.r n 0 η)

/-- The covariance derivative at `(0,η)` in the coordinates of `η₀`: `B_a(η) = Φᵀdiag(∂_{u_a}r_{0,η})Φ`. -/
noncomputable def Beta (n : ℕ) (a : Fin q) (η : N) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  symMat (R.Φ n) (R.dr n a 0 η)

lemma Eeta_symm (n : ℕ) (η : N) : (R.Eeta n η)ᵀ = R.Eeta n η := symMat_transpose _ _
lemma Beta_symm (n : ℕ) (a : Fin q) (η : N) : (R.Beta n a η)ᵀ = R.Beta n a η := symMat_transpose _ _

/-- (F5) *Low frequencies* in finite form, with a reference weight `lam` (the finite form of `dω`): `C₀ ≥ 0` and, for
all large `n`, every `A ≥ 1`, every symbol `g` and every bound `B ≥ 0` of `|g|` on `{ρ≤A}`, `∑_{ρ≤A} |g| μ ≤ C₀ A^d B` and
`∑_{ρ>A} g² μ ≤ C₀ ∑_{ρ>A} g² lam`. -/
def HF5 (lam : ∀ n, Fin (R.K n) → ℝ) (C₀ : ℝ) (d : ℕ) : Prop :=
  0 ≤ C₀ ∧ ∀ᶠ n in atTop, (∀ j, 0 ≤ lam n j) ∧ ∀ A : ℝ, 1 ≤ A →
    (∀ (g : Fin (R.K n) → ℝ) (B : ℝ), 0 ≤ B → (∀ j, R.ρ n j ≤ A → |g j| ≤ B) →
      ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), |g j| * R.μ n j ≤ C₀ * A ^ d * B) ∧
    (∀ g : Fin (R.K n) → ℝ, ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), g j ^ 2 * R.μ n j ≤
      C₀ * ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), g j ^ 2 * lam n j)

/-- The nuisance envelope `w' = w(|ω|)` of (N) in finite form: `0 ≤ w ≤ 1`, `w(x) → 0` as `x → ∞`, and the tail
integrals `∫_{|ω|>A} w'² dω` (finite form `∑_{ρ>A} w(ρ)² lam`) are bounded by `τ(A) → 0` uniformly in large `n` (the
role of `2γ' > d` in `lem:lk-bounds`(iv); for `w' = (1+|ω|)^{-γ'}` and Riemann-sum weights this is the convergence of
`∫ w'² dω`). -/
def HW (w : ℝ → ℝ) (lam : ∀ n, Fin (R.K n) → ℝ) : Prop :=
  (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ Tendsto w atTop (𝓝 0) ∧
  ∃ τ : ℝ → ℝ, Tendsto τ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ A : ℝ, 1 ≤ A →
    ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), w (R.ρ n j) ^ 2 * lam n j ≤ τ A

/-- The **first-order bounds of (N) on `{0} × [η₀, η]`**: `r_{0,η'}` and `∂_{u_a}r_{0,η'}` are differentiable in `η'`
along the segment (derivatives within the segment) with `|∂_η r| ≤ C w'` and `|∂_{u_a}∂_η r| ≤ M_a w'`. -/
def HN1seg (w : ℝ → ℝ) (η : N) : Prop :=
  ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j,
    (∃ L : N → N →L[ℝ] ℝ, ∀ η' ∈ segment ℝ R.η₀ η,
      HasFDerivWithinAt (fun e => R.r n 0 e j) (L η') (segment ℝ R.η₀ η) η' ∧ ‖L η'‖ ≤ Cn * w (R.ρ n j)) ∧
    ∀ a, ∃ L : N → N →L[ℝ] ℝ, ∀ η' ∈ segment ℝ R.η₀ η,
      HasFDerivWithinAt (fun e => R.dr n a 0 e j) (L η') (segment ℝ R.η₀ η) η' ∧
        ‖L η'‖ ≤ R.M n a j * w (R.ρ n j)

/-- The spectrum of `I + E_{0,η}` lies in `[c₁, C₁]` for all large `n` (hypothesis of `thm:lk-main`(c), and (F1)). -/
def HSpec (η : N) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ i,
    c ≤ 1 + (symMat_isHermitian (R.Φ n) (R.r n 0 η)).eigenvalues i ∧
      1 + (symMat_isHermitian (R.Φ n) (R.r n 0 η)).eigenvalues i ≤ C

/-- **Integrating (N) along `[η₀, η]`** (`lem:lk-bounds`(iv), first step, via `mvt_nuis`):
`|r_{0,η}| ≤ K w'` and `|∂_{u_a}r_{0,η} - ∂_{u_a}r_{0,η₀}| ≤ ‖η - η₀‖ M_a w'`, with `K = |C|‖η - η₀‖`. -/
lemma nuis_integrated {w : ℝ → ℝ} (hw0 : ∀ x, 0 ≤ w x) {η : N} (hN : R.HN1seg w η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ j, |R.r n 0 η j| ≤ K * w (R.ρ n j) ∧
      ∀ a, |R.dr n a 0 η j - R.dr n a 0 R.η₀ j| ≤ ‖η - R.η₀‖ * (R.M n a j * w (R.ρ n j)) := by
  obtain ⟨Cn, hev⟩ := hN
  refine ⟨|Cn| * ‖η - R.η₀‖, by positivity, ?_⟩
  filter_upwards [hev] with n hn j
  have hconv := convex_segment (𝕜 := ℝ) R.η₀ η
  have h0 := left_mem_segment ℝ R.η₀ η
  have h1 := right_mem_segment ℝ R.η₀ η
  obtain ⟨⟨L, hL⟩, hLa⟩ := hn j
  refine ⟨?_, fun a => ?_⟩
  · have := GaussianLean.R1.mvt_nuis (fun e => R.r n 0 e j) L _ hconv (fun e he => (hL e he).1)
      (|Cn| * w (R.ρ n j)) (fun e he => (hL e he).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (hw0 _))) h0 h1
    simp only [R.r_zero, sub_zero] at this
    linarith
  · obtain ⟨L', hL'⟩ := hLa a
    have := GaussianLean.R1.mvt_nuis (fun e => R.dr n a 0 e j) L' _ hconv (fun e he => (hL' e he).1)
      (R.M n a j * w (R.ρ n j)) (fun e he => (hL' e he).2) h0 h1
    linarith

/-- **Item 2**: `‖E_{0,η}‖²_HS ≤ ‖R^η‖²_μ ≤ C` for large `n` (`lem:lk-bounds`(iv), first claim, with (F3), (F5)). -/
theorem trace_Eeta_le {lam : ∀ n, Fin (R.K n) → ℝ} {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} {η : N}
    (h3 : R.HF3) (h5 : R.HF5 lam C₀ d) (hw : R.HW w lam) (hN : R.HN1seg w η) :
    ∃ CE, ∀ᶠ n in atTop, (R.Eeta n η * R.Eeta n η).trace ≤ CE := by
  obtain ⟨K, hK, hKev⟩ := R.nuis_integrated (fun x => (hw.1 x).1) hN
  obtain ⟨τ, -, hτ⟩ := hw.2.2
  refine ⟨C₀ * K ^ 2 + C₀ * (K ^ 2 * τ 1), ?_⟩
  filter_upwards [h3, h5.2, hKev, hτ] with n h3n h5n hKn hτn
  have hr2 : ∀ j, R.r n 0 η j ^ 2 ≤ K ^ 2 * w (R.ρ n j) ^ 2 := fun j => by
    have h := (hKn j).1; rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hw1 : ∀ j, w (R.ρ n j) ^ 2 ≤ 1 := fun j => by
    have := hw.1 (R.ρ n j); nlinarith
  refine (trace_symMat_sq_le _ (R.Φ_iso n) _).trans (((h3n _).1).trans ?_)
  rw [sum_split (R.ρ n) 1]
  refine add_le_add ?_ ?_
  · have := (h5n.2 1 le_rfl).1 (fun j => R.r n 0 η j ^ 2) (K ^ 2) (sq_nonneg _) fun j _ => by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hr2 j, hw1 j, sq_nonneg K]
    have e : ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ 1), |R.r n 0 η j ^ 2| * R.μ n j =
        ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ 1), R.r n 0 η j ^ 2 * R.μ n j :=
      Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (sq_nonneg (R.r n 0 η j))]
    rw [e, one_pow, mul_one] at this; exact this
  · refine ((h5n.2 1 le_rfl).2 _).trans (mul_le_mul_of_nonneg_left ?_ h5.1)
    calc ∑ j ∈ Finset.univ.filter (fun j => 1 < R.ρ n j), R.r n 0 η j ^ 2 * lam n j
        ≤ ∑ j ∈ Finset.univ.filter (fun j => 1 < R.ρ n j), K ^ 2 * (w (R.ρ n j) ^ 2 * lam n j) :=
          Finset.sum_le_sum fun j _ => by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hr2 j) (h5n.1 j)
      _ = K ^ 2 * ∑ j ∈ Finset.univ.filter (fun j => 1 < R.ρ n j), w (R.ρ n j) ^ 2 * lam n j := by
          rw [Finset.mul_sum]
      _ ≤ K ^ 2 * τ 1 := mul_le_mul_of_nonneg_left (hτn 1 le_rfl) (sq_nonneg _)

lemma μ_nonneg_of_F3 {n : ℕ} (h : ∀ g : Fin (R.K n) → ℝ,
    ((diagonal g * R.Φ n)ᵀ * (diagonal g * R.Φ n)).trace ≤ ∑ j, g j ^ 2 * R.μ n j ∧
    (symMat (R.Φ n) (fun j => |g j|)).trace ≤ ∑ j, |g j| * R.μ n j) (j : Fin (R.K n)) : 0 ≤ R.μ n j :=
  (specW_nonneg _ j).trans (R.specW_le_μ_of_F3 (fun g => (h g).1) j)

/-- **Item 4** (`lem:lk-bounds`(iv), second claim): `‖B_a(η) - B_a(η₀)‖²_HS ≤ ‖∂_{u_a}R_{0,η} - ∂_{u_a}R_{0,η₀}‖²_μ → 0`,
splitting `∫ M_a² w'² dμ` at `|ω| = A` ((F5) below `A`, `sup_{|ω|≤A} M_a → 0` by (F4); `w' → 0` above `A`). -/
theorem tendsto_trace_Beta_sub {lam : ∀ n, Fin (R.K n) → ℝ} {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} {η : N}
    (h3 : R.HF3) (h4 : R.HF4) (h5 : R.HF5 lam C₀ d) (hw : R.HW w lam) (hN : R.HN1seg w η) (a : Fin q) :
    Tendsto (fun n => ((R.Beta n a η - R.D n a) * (R.Beta n a η - R.D n a)).trace) atTop (𝓝 0) := by
  obtain ⟨K, -, hKev⟩ := R.nuis_integrated (fun x => (hw.1 x).1) hN
  obtain ⟨C4, hC4⟩ := h4.2.1
  set Dd := ‖η - R.η₀‖
  have hsub : ∀ n, R.Beta n a η - R.D n a = symMat (R.Φ n) (R.dr n a 0 η - R.dr n a 0 R.η₀) := fun n =>
    (symMat_sub _ _ _).symm
  refine tendsto_zero_of_eventually_le (Eventually.of_forall fun n => ?_) fun ε hε => ?_
  · rw [hsub, ← hs2_of_symm (symMat_transpose _ _)]; exact hs2_nonneg _
  set δw := ε / (2 * (Dd ^ 2 * |C4| + 1)) with hδwdef
  have hδw : 0 < δw := by positivity
  have hw2 : Tendsto (fun x => w x ^ 2) atTop (𝓝 0) := by simpa using hw.2.1.pow 2
  obtain ⟨A0, hA0⟩ := eventually_atTop.1 (hw2.eventually (gt_mem_nhds hδw))
  set A := max A0 1
  have hA1 : 1 ≤ A := le_max_right _ _
  set X := C₀ * A ^ d * Dd ^ 2
  have hX : 0 ≤ X := by have := h5.1; positivity
  set εM := min 1 (ε / (2 * (X + 1)))
  have hεM : 0 < εM := lt_min one_pos (by positivity)
  filter_upwards [h3, h5.2, hKev, hC4, h4.2.2.2 a A εM hεM] with n h3n h5n hKn hC4n hMn
  have hμ := R.μ_nonneg_of_F3 h3n
  set δ : Fin (R.K n) → ℝ := R.dr n a 0 η - R.dr n a 0 R.η₀
  have hδ2 : ∀ j, δ j ^ 2 ≤ Dd ^ 2 * (R.M n a j ^ 2 * w (R.ρ n j) ^ 2) := fun j => by
    have h := (hKn j).2 a
    have h0 : 0 ≤ Dd * (R.M n a j * w (R.ρ n j)) :=
      mul_nonneg (norm_nonneg _) (mul_nonneg (h4.1 n a j) (hw.1 _).1)
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at this
    calc δ j ^ 2 ≤ _ := this
      _ = _ := by ring
  rw [hsub]
  refine (trace_symMat_sq_le _ (R.Φ_iso n) δ).trans (((h3n δ).1).trans ?_)
  rw [sum_split (R.ρ n) A]
  have p1 : ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), δ j ^ 2 * R.μ n j ≤ ε / 2 := by
    have hb := (h5n.2 A hA1).1 (fun j => δ j ^ 2) (Dd ^ 2 * εM ^ 2) (by positivity) fun j hj => by
      rw [abs_of_nonneg (sq_nonneg _)]
      refine (hδ2 j).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have hM := hMn j hj
      have hM0 := h4.1 n a j
      have hw1 := hw.1 (R.ρ n j)
      have : R.M n a j ^ 2 ≤ εM ^ 2 := pow_le_pow_left₀ hM0 hM 2
      have : w (R.ρ n j) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (R.M n a j), sq_nonneg (w (R.ρ n j))]
    have e : ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), |δ j ^ 2| * R.μ n j =
        ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), δ j ^ 2 * R.μ n j :=
      Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (sq_nonneg (δ j))]
    rw [e] at hb
    refine hb.trans ?_
    have h1 : εM ≤ 1 := min_le_left _ _
    have h2 : εM ≤ ε / (2 * (X + 1)) := min_le_right _ _
    have h3' : (X + 1) * (ε / (2 * (X + 1))) = ε / 2 := by field_simp
    calc C₀ * A ^ d * (Dd ^ 2 * εM ^ 2) = X * εM ^ 2 := by ring
      _ ≤ X * εM := by gcongr; nlinarith
      _ ≤ (X + 1) * (ε / (2 * (X + 1))) := by nlinarith
      _ = ε / 2 := h3'
  have p2 : ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), δ j ^ 2 * R.μ n j ≤ ε / 2 := by
    calc ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), δ j ^ 2 * R.μ n j
        ≤ ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), Dd ^ 2 * δw * (R.M n a j ^ 2 * R.μ n j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : A < R.ρ n j := (Finset.mem_filter.1 hj).2
          have hwj : w (R.ρ n j) ^ 2 < δw := hA0 _ ((le_max_left _ _).trans hj'.le)
          refine (mul_le_mul_of_nonneg_right (hδ2 j) (hμ j)).trans (le_of_eq_of_le rfl ?_)
          have : Dd ^ 2 * (R.M n a j ^ 2 * w (R.ρ n j) ^ 2) ≤ Dd ^ 2 * (R.M n a j ^ 2 * δw) := by
            gcongr
          nlinarith [hμ j]
      _ ≤ ∑ j, Dd ^ 2 * δw * (R.M n a j ^ 2 * R.μ n j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
            mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hμ j))
      _ = Dd ^ 2 * δw * ∑ j, R.M n a j ^ 2 * R.μ n j := by rw [Finset.mul_sum]
      _ ≤ Dd ^ 2 * δw * |C4| := by gcongr; exact (hC4n a).trans (le_abs_self _)
      _ ≤ δw * (Dd ^ 2 * |C4| + 1) := by nlinarith
      _ = ε / 2 := by rw [hδwdef]; field_simp
  linarith

lemma symMat_add {K k : ℕ} (Φ : Matrix (Fin K) (Fin k) ℝ) (g h : Fin K → ℝ) :
    symMat Φ (g + h) = symMat Φ g + symMat Φ h := by
  show Φᵀ * diagonal (fun i => g i + h i) * Φ = _
  rw [symMat, symMat, ← diagonal_add, Matrix.mul_add, Matrix.add_mul]

/-- **Item 5** (`sec:lk-proofc`, (c2)): `tr(B₀ₐE_{0,η}) → 0`. Split `R^η = R_{≤A} + R_{>A}`:
`|tr(B₀ΠR_{>A}Π)| ≤ ‖B₀‖_HS (C ∫_{|ω|>A} w'² dω)^{1/2}` (small for large `A`, uniformly in `n`) and
`|tr(B₀ΠR_{≤A}Π)| ≤ ‖B₀‖_op tr(Π|R_{≤A}|Π) ≤ ‖B₀‖_op C A^d` (→ 0 for fixed `A`, by (F2)). -/
theorem tendsto_trace_D_mul_Eeta {lam : ∀ n, Fin (R.K n) → ℝ} {C₀ : ℝ} {d : ℕ} {w : ℝ → ℝ} {η : N}
    (h2 : R.HF2 {R.η₀}) (h3 : R.HF3) (h4 : R.HF4) (h5 : R.HF5 lam C₀ d) (hw : R.HW w lam) (hN : R.HN1seg w η)
    (hE0 : R.HE (fun _ => Metric.closedBall 0 0) {R.η₀}) (a : Fin q) :
    Tendsto (fun n => (R.D n a * R.Eeta n η).trace) atTop (𝓝 0) := by
  obtain ⟨K, hK, hKev⟩ := R.nuis_integrated (fun x => (hw.1 x).1) hN
  obtain ⟨CD, hCD⟩ := R.trace_D_sq_le h3 h4 hE0
  obtain ⟨τ, hτ0, hτ⟩ := hw.2.2
  refine squeeze_zero_norm' (a := fun n => |(R.D n a * R.Eeta n η).trace|)
    (Eventually.of_forall fun n => le_of_eq (Real.norm_eq_abs _)) ?_
  refine tendsto_zero_of_eventually_le (Eventually.of_forall fun n => abs_nonneg _) fun ε hε => ?_
  set Y := |CD| * C₀ * K ^ 2
  have hY : 0 ≤ Y := by have := h5.1; positivity
  set δ := ε ^ 2 / (4 * (Y + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨A0, hA0⟩ := eventually_atTop.1 (hτ0.eventually (gt_mem_nhds hδ))
  set A := max A0 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hτA : τ A < δ := hA0 A (le_max_left _ _)
  have hDn : Tendsto (fun n => ‖R.D n a‖ * (C₀ * A ^ d * K)) atTop (𝓝 0) := by
    simpa using (R.tendsto_norm_D h2 a).mul_const (C₀ * A ^ d * K)
  filter_upwards [h3, h5.2, hKev, hCD, hτ, hDn.eventually (gt_mem_nhds (half_pos hε))]
    with n h3n h5n hKn hCDn hτn hDnn
  have hμ := R.μ_nonneg_of_F3 h3n
  set r := R.r n 0 η
  set rle : Fin (R.K n) → ℝ := fun j => if R.ρ n j ≤ A then r j else 0
  set rgt : Fin (R.K n) → ℝ := fun j => if R.ρ n j ≤ A then 0 else r j
  have hr : r = rle + rgt := by ext j; by_cases h : R.ρ n j ≤ A <;> simp [rle, rgt, h]
  have hrK : ∀ j, |r j| ≤ K := fun j => (hKn j).1.trans (by nlinarith [(hw.1 (R.ρ n j)).2, (hw.1 (R.ρ n j)).1])
  have e : (R.D n a * R.Eeta n η).trace = (R.D n a * symMat (R.Φ n) rle).trace +
      (R.D n a * symMat (R.Φ n) rgt).trace := by
    rw [Eeta, show R.r n 0 η = r from rfl, hr, symMat_add, Matrix.mul_add, trace_add]
  rw [e]
  have p1 : |(R.D n a * symMat (R.Φ n) rle).trace| ≤ ε / 2 := by
    refine (abs_trace_mul_symMat_le _ _ _).trans ?_
    have hs : ∑ j, |rle j| * specW (R.Φ n) j ≤
        ∑ j ∈ Finset.univ.filter (fun j => R.ρ n j ≤ A), |r j| * R.μ n j := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : R.ρ n j ≤ A
      · simp only [rle, h, ite_true]
        exact mul_le_mul_of_nonneg_left (R.specW_le_μ_of_F3 (fun g => (h3n g).1) j) (abs_nonneg _)
      · simp [rle, h]
    have hb := (h5n.2 A hA1).1 r K (by first | exact hK | exact hK.le) fun j _ => hrK j
    calc ‖R.D n a‖ * ∑ j, |rle j| * specW (R.Φ n) j ≤ ‖R.D n a‖ * (C₀ * A ^ d * K) :=
          mul_le_mul_of_nonneg_left (hs.trans hb) (norm_nonneg _)
      _ ≤ ε / 2 := hDnn.le
  have p2 : |(R.D n a * symMat (R.Φ n) rgt).trace| ≤ ε / 2 := by
    refine (abs_trace_mul_le_hs2 (R.D_symm n a) (symMat_transpose _ _)).trans ?_
    have hD : hs2 (R.D n a) ≤ |CD| := by
      rw [hs2_of_symm (R.D_symm n a)]; exact (hCDn a).trans (le_abs_self _)
    have hgt : hs2 (symMat (R.Φ n) rgt) ≤ C₀ * K ^ 2 * δ := by
      rw [hs2_of_symm (symMat_transpose _ _)]
      refine (trace_symMat_sq_le _ (R.Φ_iso n) rgt).trans (((h3n rgt).1).trans ?_)
      have e2 : ∑ j, rgt j ^ 2 * R.μ n j = ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), r j ^ 2 * R.μ n j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : R.ρ n j ≤ A
        · simp [rgt, h, not_lt.2 h]
        · simp [rgt, h, lt_of_not_ge h]
      rw [e2]
      refine ((h5n.2 A hA1).2 r).trans ?_
      have : ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), r j ^ 2 * lam n j ≤ K ^ 2 * δ := by
        calc ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), r j ^ 2 * lam n j
            ≤ ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), K ^ 2 * (w (R.ρ n j) ^ 2 * lam n j) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have h := (hKn j).1
              have : r j ^ 2 ≤ K ^ 2 * w (R.ρ n j) ^ 2 := by
                rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right this (h5n.1 j)
          _ = K ^ 2 * ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), w (R.ρ n j) ^ 2 * lam n j := by
              rw [Finset.mul_sum]
          _ ≤ K ^ 2 * δ := mul_le_mul_of_nonneg_left ((hτn A hA1).trans hτA.le) (sq_nonneg _)
      calc C₀ * ∑ j ∈ Finset.univ.filter (fun j => A < R.ρ n j), r j ^ 2 * lam n j ≤ C₀ * (K ^ 2 * δ) :=
            mul_le_mul_of_nonneg_left this h5.1
        _ = C₀ * K ^ 2 * δ := by ring
    calc √(hs2 (R.D n a)) * √(hs2 (symMat (R.Φ n) rgt)) ≤ √|CD| * √(C₀ * K ^ 2 * δ) := by
          gcongr
      _ = √(Y * δ) := by rw [← Real.sqrt_mul (abs_nonneg _)]; congr 1; ring
      _ ≤ √((ε / 2) ^ 2) := by
          gcongr
          rw [hδdef]
          have : Y * (ε ^ 2 / (4 * (Y + 1))) ≤ (Y + 1) * (ε ^ 2 / (4 * (Y + 1))) := by
            gcongr; linarith
          calc Y * (ε ^ 2 / (4 * (Y + 1))) ≤ (Y + 1) * (ε ^ 2 / (4 * (Y + 1))) := this
            _ = (ε / 2) ^ 2 := by field_simp; ring
      _ = ε / 2 := Real.sqrt_sq (by linarith)
  linarith [abs_add_le (R.D n a * symMat (R.Φ n) rle).trace (R.D n a * symMat (R.Φ n) rgt).trace]

/-! ## Assembly: the conditions of (c) and the conclusions of `LikThm.c1`–`c4` -/

/-- **The hypotheses of `thm:lk-main`(c) at `η`, matrix form, without (B)**: the local hypotheses, (F5), the nuisance
envelope (`HW`), the spectrum of `I + E_{0,η}` in `[c₁, C₁]`, and the first-order bounds of (N) on `{0} × [η₀, η]`.
((B) at `η` is `LocalM` of the representation at the base point `(ϑ₀, η)`, used only in (c4).) -/
def HypCM (lam : ∀ n, Fin (R.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d : ℕ) (η : N) : Prop :=
  R.LocalM ∧ R.HF5 lam C₀ d ∧ R.HW w lam ∧ R.HSpec η ∧ R.HN1seg w η

/-- **`conditions_c_of_hyps`**: from the hypotheses of (c) in matrix form, with `S = I + E_{0,η}`, `B = B_a(η)`,
`B₀ = Dₐ`: (i) `tr((S⁻¹BS⁻¹ - B₀)²) → 0`; (ii) `tr(S⁻¹B) - tr(S⁻¹BS⁻¹) → 0`;
(iii) `½tr(S⁻¹BₐS⁻¹B_b) - ½tr(DₐD_b) → 0`; and the inputs of (c3): the spectral bounds and `tr(E²) ≤ C`. -/
theorem conditions_c_of_hyps {lam : ∀ n, Fin (R.K n) → ℝ} {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ} {η : N}
    (h : R.HypCM lam w C₀ d η) :
    (∀ a, Tendsto (fun n => (((1 + R.Eeta n η)⁻¹ * R.Beta n a η * (1 + R.Eeta n η)⁻¹ - R.D n a) *
      ((1 + R.Eeta n η)⁻¹ * R.Beta n a η * (1 + R.Eeta n η)⁻¹ - R.D n a)).trace) atTop (𝓝 0)) ∧
    (∀ a, Tendsto (fun n => ((1 + R.Eeta n η)⁻¹ * R.Beta n a η).trace -
      ((1 + R.Eeta n η)⁻¹ * R.Beta n a η * (1 + R.Eeta n η)⁻¹).trace) atTop (𝓝 0)) ∧
    (∀ a b, Tendsto (fun n => ((1 + R.Eeta n η)⁻¹ * R.Beta n a η * (1 + R.Eeta n η)⁻¹ * R.Beta n b η).trace / 2 -
      (R.D n a * R.D n b).trace / 2) atTop (𝓝 0)) ∧
    R.HSpec η ∧ (∃ CE, ∀ᶠ n in atTop, (R.Eeta n η * R.Eeta n η).trace ≤ CE) := by
  obtain ⟨hL, h5, hw, hS, hN⟩ := h
  obtain ⟨h2, h3, h4, hE⟩ := hL
  obtain ⟨c, C, hc, hev⟩ := hS
  obtain ⟨CE, hCE⟩ := R.trace_Eeta_le h3 h5 hw hN
  obtain ⟨CB, hCB⟩ := R.trace_D_sq_le h3 h4 (hE 0)
  have core := trace_core (fun n => R.Eeta n η) (fun n a => R.Beta n a η) R.D (fun n => R.Eeta_symm n η)
    (fun n a => R.Beta_symm n a η) R.D_symm hc (hev.mono fun n hn i => (hn i).1) hCE hCB
    (R.tendsto_norm_D h2) (R.tendsto_trace_Beta_sub h3 h4 h5 hw hN)
    (R.tendsto_trace_D_mul_Eeta h2 h3 h4 h5 hw hN (hE 0))
  exact ⟨core.1, core.2.1, core.2.2, ⟨c, C, hc, hev⟩, ⟨CE, hCE⟩⟩

section Gaussian

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {η : N}
  {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- `(Wₙ⁻¹)ᵀWₙ⁻¹ = (WₙWₙᵀ)⁻¹`. -/
lemma inv_transpose_mul_inv (W : Matrix (Fin k) (Fin k) ℝ) : (W⁻¹)ᵀ * W⁻¹ = (W * Wᵀ)⁻¹ := by
  rw [Matrix.mul_inv_rev, transpose_nonsing_inv]

/-- `D' = W⁻¹BW⁻ᵀ` from `WD'Wᵀ = B`. -/
lemma D'_eq {k : ℕ} {W D B : Matrix (Fin k) (Fin k) ℝ} (hW : IsUnit W.det) (h : W * D * Wᵀ = B) :
    D = W⁻¹ * B * (W⁻¹)ᵀ := by
  have h1 : W⁻¹ * W = 1 := nonsing_inv_mul W hW
  have h2 : Wᵀ * (W⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  rw [← h]
  calc D = (W⁻¹ * W) * D * (Wᵀ * (W⁻¹)ᵀ) := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The three identities linking `D'` (coordinates of `η`) to `S`, `B` (coordinates of `η₀`). -/
lemma D'_identities {k : ℕ} {W D Bm S : Matrix (Fin k) (Fin k) ℝ} (hW : IsUnit W.det) (hS : W * Wᵀ = S)
    (h : W * D * Wᵀ = Bm) :
    (W⁻¹)ᵀ * D * W⁻¹ = S⁻¹ * Bm * S⁻¹ ∧ D.trace = (S⁻¹ * Bm).trace := by
  have hD := D'_eq hW h
  have hSi : (W⁻¹)ᵀ * W⁻¹ = S⁻¹ := by rw [inv_transpose_mul_inv, hS]
  constructor
  · rw [hD, ← hSi]; simp only [Matrix.mul_assoc]
  · rw [hD, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hSi, Matrix.trace_mul_comm]

lemma trace_D'_mul {k : ℕ} {W Da Db Ba Bb S : Matrix (Fin k) (Fin k) ℝ} (hW : IsUnit W.det) (hS : W * Wᵀ = S)
    (ha : W * Da * Wᵀ = Ba) (hb : W * Db * Wᵀ = Bb) :
    (Da * Db).trace = (S⁻¹ * Ba * S⁻¹ * Bb).trace := by
  have hSi : (W⁻¹)ᵀ * W⁻¹ = S⁻¹ := by rw [inv_transpose_mul_inv, hS]
  rw [D'_eq hW ha, D'_eq hW hb]
  calc (W⁻¹ * Ba * (W⁻¹)ᵀ * (W⁻¹ * Bb * (W⁻¹)ᵀ)).trace
      = (W⁻¹ * (Ba * ((W⁻¹)ᵀ * W⁻¹) * Bb * (W⁻¹)ᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = (Ba * ((W⁻¹)ᵀ * W⁻¹) * Bb * ((W⁻¹)ᵀ * W⁻¹)).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (S⁻¹ * (Ba * S⁻¹ * Bb)).trace := by rw [hSi, Matrix.trace_mul_comm]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **`LikThm.c1` from the paper's hypotheses**: if `X` is whitened Gaussian at `η₀` with `E`, `D` from `R`
(`IsGaussianExper X R.E R.D`) and Gaussian at `η` with whitening `Wₙ` (`WₙWₙᵀ = I + E_{0,η}`) and derivative matrices
`D'` related to `B_a(η)` by `WD'Wᵀ = B_a(η)`, then under the hypotheses of (c) in matrix form,
`Γₙ(η) - Γₙ → 0` entrywise. -/
theorem likThm_c1_of_hyps {lam : ∀ n, Fin (R.K n) → ℝ} {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ}
    (hX : IsGaussianExper X R.E R.D) (hY : IsGaussianExperAt X η W E' D')
    (hW : ∀ n, W n * (W n)ᵀ = 1 + R.Eeta n η) (hWD : ∀ n a, W n * D' n a * (W n)ᵀ = R.Beta n a η)
    (h : R.HypCM lam w C₀ d η) :
    ∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0) := by
  intro i j
  have h3 := (R.conditions_c_of_hyps h).2.2.1 i j
  refine h3.congr fun n => ?_
  rw [hY.Γ_eq, hX.Γ_eq, gInfo_apply, gInfo_apply,
    trace_D'_mul (hY.W_det n) (hW n) (hWD n i) (hWD n j)]

/-- **`LikThm.c2` from the paper's hypotheses**: `‖Zₙ(η) - Zₙ‖ = o_P(1)` under `P₀`. -/
theorem likThm_c2_of_hyps {lam : ∀ n, Fin (R.K n) → ℝ} {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ}
    (hX : IsGaussianExper X R.E R.D) (hY : IsGaussianExperAt X η W E' D')
    (hW : ∀ n, W n * (W n)ᵀ = 1 + R.Eeta n η) (hWD : ∀ n a, W n * D' n a * (W n)ᵀ = R.Beta n a η)
    (h : R.HypCM lam w C₀ d η) :
    GaussianLean.Skeleton.LK.ConvP (Pb X X.η₀) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) := by
  obtain ⟨hi, hii, -⟩ := R.conditions_c_of_hyps h
  have hid := fun n a => D'_identities (hY.W_det n) (hW n) (hWD n a)
  set M : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n a => ((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - R.D n a
  have hMe : ∀ n a, M n a = (1 + R.Eeta n η)⁻¹ * R.Beta n a η * (1 + R.Eeta n η)⁻¹ - R.D n a := fun n a => by
    simp only [M, (hid n a).1]
  have hMs : ∀ n a, (M n a)ᵀ = M n a := fun n a => by
    rw [hMe, Matrix.transpose_sub, sandwich_transpose (inv_one_add_transpose (R.Eeta_symm n η))
      (R.Beta_symm n a η), R.D_symm]
  have htr : ∀ a, Tendsto (fun n => (M n a * M n a).trace) atTop (𝓝 0) := fun a =>
    (hi a).congr fun n => by rw [hMe]
  have hc : ∀ a, Tendsto (fun n => ((D' n a).trace - (R.D n a).trace) - (M n a).trace) atTop (𝓝 0) := fun a =>
    (hii a).congr fun n => by rw [hMe, (hid n a).2, trace_sub]; ring
  rw [hX.pb_eq]
  have hq := convP_norm_half_quadForm_sub hMs htr hc
  refine AsymptoticStats.ConvP.of_abs_le hq fun n z => le_of_eq ?_
  congr 2
  funext a
  rw [Pi.sub_apply, hY.score_sub_eq hX]

/-- **`LikThm.c3` from the paper's hypotheses**: `P_{ϑ₀,η}` and `P₀` are mutually contiguous (under the spectral
condition of (c); the KL bound replaces the paper's exponential-moment argument). -/
theorem likThm_c3_of_hyps {lam : ∀ n, Fin (R.K n) → ℝ} {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ}
    (hX : IsGaussianExper X R.E R.D) (hY : IsGaussianExperAt X η W E' D')
    (hW : ∀ n, W n * (W n)ᵀ = 1 + R.Eeta n η) (h : R.HypCM lam w C₀ d η) :
    GaussianLean.Skeleton.LK.MutContig (Pb X X.η₀) (Pb X η) := by
  obtain ⟨-, -, -, ⟨c, C, hc, hev⟩, ⟨CE, hCE⟩⟩ := R.conditions_c_of_hyps h
  have hm := mutContig_one_add_of_eigen (fun n => R.Eeta n η) (fun n => symMat_isHermitian _ _) hc hev hCE
  rw [hX.pb_eq, hY.pb_eq]
  simp only [hW]
  exact hm

/-- **`LikThm.c4` from the paper's hypotheses**: with (B) at `η` in matrix form (`R'.LocalM` for the representation
`R'` at the base point `(ϑ₀,η)`, the experiment at `η` being `IsGaussianExperAt X η W R'.E R'.D`),
`LANAt X η ∧ ‖Zₙ(η) - Zₙ‖ = o_P(1)` under `P_{ϑ₀,η}`. -/
theorem likThm_c4_of_hyps {lam : ∀ n, Fin (R.K n) → ℝ} {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ} (R' : FinRep q N m)
    (hX : IsGaussianExper X R.E R.D) (hY : IsGaussianExperAt X η W R'.E R'.D)
    (hW : ∀ n, W n * (W n)ᵀ = 1 + R.Eeta n η) (hWD : ∀ n a, W n * R'.D n a * (W n)ᵀ = R.Beta n a η)
    (h : R.HypCM lam w C₀ d η) (hB : R'.LocalM) :
    LANAt X η ∧ GaussianLean.Skeleton.LK.ConvP (Pb X η) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) := by
  obtain ⟨h1, h2, hC, -⟩ := R'.conditions_a_of_hyps hB
  exact c4_of_gaussianAt_of_contig hY h1 h2 hC (R.likThm_c2_of_hyps hX hY hW hWD h)
    (R.likThm_c3_of_hyps hX hY hW h).1

end Gaussian

end FinRep

end MLEJets.Bridge
