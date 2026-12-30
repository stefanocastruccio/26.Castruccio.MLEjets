import AsymptoticStats.Profile
import AsymptoticStats.QuadFormCLT
import GaussianLean.Traces.TraceRepresentation
import GaussianLean.Matrices.Whitening
import GaussianLean.Matrices.QuadFormBounds

/-!
# Contrasts: traces of whitened derivatives under a finite-rank projection

Passing from data `y` (`m` coordinates) to `k = m - r₀` contrasts `Aᵀy` removes a rank-`r₀` piece of the projection,
so traces change by `O(r₀)` times products of operator norms of the whitened derivatives `Dₐ = Σ^{-1/2} Σ'ₐ Σ^{-1/2}`
(any factor: `Σ = BᵀB`, `Dₐ = B⁻ᵀ Σ'ₐ B⁻¹`). General part of `lem:remlfin` of the MLE-jets paper (split from
`MLEJets.RemlFin`, December 2026; the covariance-model statements stay there).

## Main results

* `posSemidef_of_opNorm_le`: **operator norm to Loewner order**, `‖Y‖_op ≤ c`, `Y` symmetric, gives `-cI ≤ Y ≤ cI`;
  `posSemidef_sym_of_opNorm_le`: the same for the symmetric part `½(X + Xᵀ)` of any `X`;
* `opNorm_proj_le_one`: an orthogonal projection has operator norm `≤ 1`;
* `abs_trace_sub_proj_le`: `|tr(DD') - tr(RDRD')| ≤ 2‖D‖‖D'‖ tr(1 - R)` for an orthogonal projection `R`;
* `abs_trace_sq_sub_proj_le`: `|tr(N²)| ≤ 4‖D‖² tr(1 - R)` for `N = D - RDR`;
* `trace_inv_whiten`, `trace_contrast_whiten`, `abs_trace_contrast_sub_le`, `abs_trace_scoreMat_le`: the full and
  contrast traces in whitened coordinates and their differences;
* `convP_quadForm_sub_cov`: Chebyshev for centred Gaussian quadratic forms under `N(0, Sₙ)`.
-/

namespace AsymptoticStats.Contrast

open Matrix MeasureTheory Filter Topology GaussianLean ProbabilityTheory
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Operator norm to Loewner order.** For a symmetric `Y` with `‖Y‖_op ≤ c`, `-cI ≤ Y ≤ cI`, i.e. `cI - Y` and
`cI + Y` are positive semidefinite. -/
theorem posSemidef_of_opNorm_le {Y : Matrix n n ℝ} (hY : Yᵀ = Y) {c : ℝ} (h : ‖Y‖ ≤ c) :
    (c • (1 : Matrix n n ℝ) - Y).PosSemidef ∧ (c • (1 : Matrix n n ℝ) + Y).PosSemidef := by
  have hH : Y.IsHermitian := by
    unfold Matrix.IsHermitian; rw [conjTranspose_eq_transpose_of_trivial, hY]
  have h1 : (c • (1 : Matrix n n ℝ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_one]
  have key : ∀ x : n → ℝ, |x ⬝ᵥ (Y *ᵥ x)| ≤ c * (x ⬝ᵥ x) := fun x => by
    have hxx : 0 ≤ x ⬝ᵥ x := by
      simpa [dotProduct] using Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (x i)
    exact (GaussianLean.abs_dotProduct_mulVec_le_opNorm Y x).trans (mul_le_mul_of_nonneg_right h hxx)
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg (h1.sub hH) fun x => ?_,
    PosSemidef.of_dotProduct_mulVec_nonneg (h1.add hH) fun x => ?_⟩
  · have := (abs_le.1 (key x)).2
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    linarith
  · have := (abs_le.1 (key x)).1
    simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    linarith

/-- `‖Xᵀ‖_op = ‖X‖_op` for real matrices. -/
lemma opNorm_transpose (X : Matrix n n ℝ) : ‖Xᵀ‖ = ‖X‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact l2_opNorm_conjTranspose X

/-- The symmetric part has operator norm at most that of the matrix. -/
lemma opNorm_sym_le (X : Matrix n n ℝ) : ‖(1 / 2 : ℝ) • (X + Xᵀ)‖ ≤ ‖X‖ := by
  rw [norm_smul]
  have := norm_add_le X Xᵀ
  rw [opNorm_transpose] at this
  have h2 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [h2]; linarith

/-- **Operator norm to Loewner order, symmetric part**: `‖X‖_op ≤ c` gives `-cI ≤ ½(X + Xᵀ) ≤ cI`. -/
theorem posSemidef_sym_of_opNorm_le {X : Matrix n n ℝ} {c : ℝ} (h : ‖X‖ ≤ c) :
    (c • (1 : Matrix n n ℝ) - (1 / 2 : ℝ) • (X + Xᵀ)).PosSemidef ∧
      (c • (1 : Matrix n n ℝ) + (1 / 2 : ℝ) • (X + Xᵀ)).PosSemidef :=
  posSemidef_of_opNorm_le (by rw [transpose_smul, transpose_add, transpose_transpose, add_comm])
    ((opNorm_sym_le X).trans h)

/-- An orthogonal projection has operator norm at most `1` (`‖P‖ = ‖PᵀP‖ = ‖P‖²`). -/
theorem opNorm_proj_le_one {P : Matrix n n ℝ} (hP : P * P = P) (hPt : Pᵀ = P) : ‖P‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self P
  rw [conjTranspose_eq_transpose_of_trivial, hPt, hP] at h
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg P]

/-- `|tr(P X)| ≤ ‖X‖_op tr(P)` for an orthogonal projection `P` (`GaussianLean.abs_trace_proj_mul_le'` with the
Loewner bounds of `posSemidef_sym_of_opNorm_le`). -/
theorem abs_trace_proj_mul_le_opNorm {P : Matrix n n ℝ} (hP : P * P = P) (hPt : Pᵀ = P) (X : Matrix n n ℝ) :
    |(P * X).trace| ≤ ‖X‖ * P.trace :=
  abs_trace_proj_mul_le' P X _ hP hPt (posSemidef_sym_of_opNorm_le le_rfl).1 (posSemidef_sym_of_opNorm_le le_rfl).2

/-- **Finite-rank change of a projection, operator-norm form** (`lem:remlfin`): for an orthogonal projection `R`
(the contrasts) and any `D`, `D'`, `|tr(DD') - tr(RDRD')| ≤ 2‖D‖‖D'‖ tr(1 - R)`, `tr(1 - R)` being the rank `r₀` of
the removed part. -/
theorem abs_trace_sub_proj_le {R D D' : Matrix n n ℝ} (hR : R * R = R) (hRt : Rᵀ = R) :
    |(D * D').trace - (R * D * R * D').trace| ≤ 2 * (‖D‖ * ‖D'‖) * (1 - R).trace := by
  have hP : (1 - R) * (1 - R) = 1 - R := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hR]; abel
  have hPt : (1 - R)ᵀ = 1 - R := by rw [transpose_sub, transpose_one, hRt]
  have hPQ : (1 - R) * R = 0 := by rw [sub_mul, one_mul, hR, sub_self]
  have hQP : R * (1 - R) = 0 := by rw [mul_sub, mul_one, hR, sub_self]
  have hsum : R + (1 - R) = 1 := add_sub_cancel R 1
  have hR1 := opNorm_proj_le_one hR hRt
  have n1 : ‖D * (R + (1 - R)) * D'‖ ≤ ‖D‖ * ‖D'‖ := by
    rw [hsum, Matrix.mul_one]; exact l2_opNorm_mul _ _
  have n2 : ‖D' * R * D‖ ≤ ‖D‖ * ‖D'‖ := by
    calc _ ≤ ‖D' * R‖ * ‖D‖ := l2_opNorm_mul _ _
      _ ≤ ‖D'‖ * ‖R‖ * ‖D‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ ‖D'‖ * 1 * ‖D‖ := by gcongr
      _ = _ := by ring
  have h1 := posSemidef_sym_of_opNorm_le n1
  have h2 := posSemidef_sym_of_opNorm_le n2
  have := abs_trace_finite_rank_change_le R (1 - R) D D' hP hPt hPQ hQP _ _ h1.1 h1.2 h2.1 h2.2
  rw [hsum, Matrix.mul_one, Matrix.one_mul] at this
  linarith

/-- **Hilbert–Schmidt norm of the finite-rank change**: for an orthogonal projection `R` and `N = D - RDR`,
`|tr(N²)| ≤ 4‖D‖² tr(1 - R)` (`N = PD + RDP`, `P = 1 - R`, of rank `≤ 2 tr P` and norm `≤ 2‖D‖`). -/
theorem abs_trace_sq_sub_proj_le {R D : Matrix n n ℝ} (hR : R * R = R) (hRt : Rᵀ = R) :
    |((D - R * D * R) * (D - R * D * R)).trace| ≤ 4 * ‖D‖ ^ 2 * (1 - R).trace := by
  set P : Matrix n n ℝ := 1 - R with hPdef
  have hP : P * P = P := by
    simp only [hPdef, sub_mul, mul_sub, one_mul, mul_one, hR]; abel
  have hPt : Pᵀ = P := by rw [hPdef, transpose_sub, transpose_one, hRt]
  have hR1 := opNorm_proj_le_one hR hRt
  have hP1 := opNorm_proj_le_one hP hPt
  set N := D - R * D * R with hN
  have hNe : N = P * D + R * D * P := by
    simp only [hN, hPdef, sub_mul, mul_sub, one_mul, mul_one]; abel
  have hNn : ‖N‖ ≤ 2 * ‖D‖ := by
    rw [hNe]
    calc _ ≤ ‖P * D‖ + ‖R * D * P‖ := norm_add_le _ _
      _ ≤ ‖P‖ * ‖D‖ + ‖R * D‖ * ‖P‖ := by gcongr <;> exact l2_opNorm_mul _ _
      _ ≤ 1 * ‖D‖ + (1 * ‖D‖) * 1 := by
          gcongr
          · exact (l2_opNorm_mul _ _).trans (by gcongr)
      _ = _ := by ring
  have hsplit : (N * N).trace = (P * (D * N)).trace + (P * (N * R * D)).trace := by
    conv_lhs => rw [show N * N = N * (P * D) + N * (R * D * P) by rw [← Matrix.mul_add, ← hNe]]
    rw [trace_add]
    congr 1
    · rw [trace_mul_comm, Matrix.mul_assoc]
    · rw [show N * (R * D * P) = (N * R * D) * P by simp only [Matrix.mul_assoc], trace_mul_comm]
  have a := abs_trace_proj_mul_le_opNorm hP hPt (D * N)
  have b := abs_trace_proj_mul_le_opNorm hP hPt (N * R * D)
  have hD0 := norm_nonneg D
  have na : ‖D * N‖ ≤ 2 * ‖D‖ ^ 2 :=
    (l2_opNorm_mul _ _).trans (by nlinarith)
  have nb : ‖N * R * D‖ ≤ 2 * ‖D‖ ^ 2 := by
    calc _ ≤ ‖N * R‖ * ‖D‖ := l2_opNorm_mul _ _
      _ ≤ ‖N‖ * ‖R‖ * ‖D‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (2 * ‖D‖) * 1 * ‖D‖ := by gcongr
      _ = _ := by ring
  have htr : 0 ≤ P.trace := by
    have h0 : (0 : ℝ) ≤ (Pᵀ * P).trace := trace_transpose_mul_self_nonneg P
    rwa [hPt, hP] at h0
  rw [hsplit]
  calc _ ≤ |(P * (D * N)).trace| + |(P * (N * R * D)).trace| := abs_add_le _ _
    _ ≤ ‖D * N‖ * P.trace + ‖N * R * D‖ * P.trace := add_le_add a b
    _ ≤ 2 * ‖D‖ ^ 2 * P.trace + 2 * ‖D‖ ^ 2 * P.trace := by gcongr
    _ = _ := by ring

end General

section Whiten

variable {m k : ℕ} {Sg B : Matrix (Fin m) (Fin m) ℝ} {A : Matrix (Fin m) (Fin k) ℝ}

/-- The whitened matrix `B⁻ᵀ S B⁻¹` (with `Σ = BᵀB`, this is `Σ^{-1/2} S Σ^{-1/2}` up to an orthogonal change). -/
noncomputable def whiten (B S : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ := (B⁻¹)ᵀ * S * B⁻¹

/-- The projection onto the span of the whitened contrasts, `Φ(ΦᵀΦ)⁻¹Φᵀ`, `Φ = BA`. -/
noncomputable def contrProj (B : Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin m) ℝ := (B * A) * ((B * A)ᵀ * (B * A))⁻¹ * (B * A)ᵀ

lemma inv_eq_of_factor (hS : Sg = Bᵀ * B) : Sg⁻¹ = B⁻¹ * (B⁻¹)ᵀ := by
  rw [hS, Matrix.mul_inv_rev, transpose_nonsing_inv]

lemma eq_of_whiten (hB : IsUnit B.det) (S : Matrix (Fin m) (Fin m) ℝ) : S = Bᵀ * whiten B S * B := by
  have h1 : Bᵀ * (B⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul _ hB, transpose_one]
  have h2 : B⁻¹ * B = 1 := nonsing_inv_mul _ hB
  rw [whiten, show Bᵀ * ((B⁻¹)ᵀ * S * B⁻¹) * B = (Bᵀ * (B⁻¹)ᵀ) * S * (B⁻¹ * B) by
    simp only [Matrix.mul_assoc], h1, h2, Matrix.one_mul, Matrix.mul_one]

lemma gram_eq (hS : Sg = Bᵀ * B) : Aᵀ * Sg * A = (B * A)ᵀ * (B * A) := by
  rw [hS, transpose_mul]; simp only [Matrix.mul_assoc]

lemma contr_eq (hB : IsUnit B.det) (S : Matrix (Fin m) (Fin m) ℝ) :
    Aᵀ * S * A = (B * A)ᵀ * whiten B S * (B * A) := by
  conv_lhs => rw [eq_of_whiten hB S]
  rw [transpose_mul]; simp only [Matrix.mul_assoc]

/-- The full trace in whitened coordinates: `tr(Σ⁻¹SΣ⁻¹S') = tr(D D')`. -/
theorem trace_inv_whiten (hS : Sg = Bᵀ * B) (S S' : Matrix (Fin m) (Fin m) ℝ) :
    (Sg⁻¹ * S * Sg⁻¹ * S').trace = (whiten B S * whiten B S').trace := by
  rw [inv_eq_of_factor hS, show B⁻¹ * (B⁻¹)ᵀ * S * (B⁻¹ * (B⁻¹)ᵀ) * S' =
    B⁻¹ * ((B⁻¹)ᵀ * S * B⁻¹ * (B⁻¹)ᵀ * S') by simp only [Matrix.mul_assoc], trace_mul_comm]
  simp only [whiten, Matrix.mul_assoc]

/-- The contrast trace in whitened coordinates: `tr(G AᵀSA G AᵀS'A) = tr(R D R D')`, `G = (AᵀΣA)⁻¹`,
`R = contrProj B A`. -/
theorem trace_contrast_whiten (hB : IsUnit B.det) (hS : Sg = Bᵀ * B) (S S' : Matrix (Fin m) (Fin m) ℝ) :
    ((Aᵀ * Sg * A)⁻¹ * (Aᵀ * S * A) * (Aᵀ * Sg * A)⁻¹ * (Aᵀ * S' * A)).trace =
      (contrProj B A * whiten B S * contrProj B A * whiten B S').trace := by
  rw [gram_eq hS, contr_eq hB S, contr_eq hB S', trace_rep, contrProj,
    show whiten B S * (B * A * ((B * A)ᵀ * (B * A))⁻¹ * (B * A)ᵀ) * whiten B S' *
      (B * A * ((B * A)ᵀ * (B * A))⁻¹ * (B * A)ᵀ) =
      (whiten B S * (B * A * ((B * A)ᵀ * (B * A))⁻¹ * (B * A)ᵀ) * whiten B S') *
      (B * A * ((B * A)ᵀ * (B * A))⁻¹ * (B * A)ᵀ) from rfl, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `contrProj` is an orthogonal projection of trace `k` (when `AᵀΣA` is invertible). -/
lemma contrProj_spec (hS : Sg = Bᵀ * B) (hG : IsUnit (Aᵀ * Sg * A).det) :
    contrProj B A * contrProj B A = contrProj B A ∧ (contrProj B A)ᵀ = contrProj B A ∧
      (contrProj B A).trace = k := by
  rw [gram_eq hS] at hG
  exact proj_of_gram (B * A) hG

/-- The centred contrast-minus-full score matrix in whitened coordinates:
`B (A G AᵀSA G Aᵀ - Σ⁻¹SΣ⁻¹) Bᵀ = R D R - D`. -/
theorem whiten_scoreMat (hB : IsUnit B.det) (hS : Sg = Bᵀ * B) (S : Matrix (Fin m) (Fin m) ℝ) :
    B * (A * (Aᵀ * Sg * A)⁻¹ * (Aᵀ * S * A) * (Aᵀ * Sg * A)⁻¹ * Aᵀ - Sg⁻¹ * S * Sg⁻¹) * Bᵀ =
      contrProj B A * whiten B S * contrProj B A - whiten B S := by
  have hBB : B * B⁻¹ = 1 := mul_nonsing_inv _ hB
  have hBt : (B⁻¹)ᵀ * Bᵀ = 1 := by rw [← transpose_mul, hBB, transpose_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, gram_eq hS, contr_eq hB S, inv_eq_of_factor hS]
  congr 1
  · simp only [contrProj, transpose_mul, Matrix.mul_assoc]
  · rw [show B * (B⁻¹ * (B⁻¹)ᵀ * S * (B⁻¹ * (B⁻¹)ᵀ)) * Bᵀ =
      (B * B⁻¹) * ((B⁻¹)ᵀ * S * B⁻¹) * ((B⁻¹)ᵀ * Bᵀ) by simp only [Matrix.mul_assoc], hBB, hBt,
      Matrix.one_mul, Matrix.mul_one, whiten]

/-- `tr(KΣKΣ) = tr((BKBᵀ)²)` for `Σ = BᵀB`. -/
lemma trace_KSKS (hS : Sg = Bᵀ * B) (K : Matrix (Fin m) (Fin m) ℝ) :
    (K * Sg * K * Sg).trace = ((B * K * Bᵀ) * (B * K * Bᵀ)).trace := by
  rw [hS, show K * (Bᵀ * B) * K * (Bᵀ * B) = (K * Bᵀ * B * K * Bᵀ) * B by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **`lem:remlfin` for contrasts** (matrix form): with `Σ = BᵀB`, `A` (`m × k`) of full column rank, and
`Dₐ = B⁻ᵀΣ'ₐB⁻¹`, `|tr(G AᵀSA G AᵀS'A) - tr(Σ⁻¹SΣ⁻¹S')| ≤ 2 (m - k) ‖D‖‖D'‖`, `G = (AᵀΣA)⁻¹`. -/
theorem abs_trace_contrast_sub_le (hB : IsUnit B.det) (hS : Sg = Bᵀ * B) (hG : IsUnit (Aᵀ * Sg * A).det)
    (S S' : Matrix (Fin m) (Fin m) ℝ) :
    |((Aᵀ * Sg * A)⁻¹ * (Aᵀ * S * A) * (Aᵀ * Sg * A)⁻¹ * (Aᵀ * S' * A)).trace -
      (Sg⁻¹ * S * Sg⁻¹ * S').trace| ≤ 2 * (‖whiten B S‖ * ‖whiten B S'‖) * ((m : ℝ) - k) := by
  obtain ⟨h1, h2, h3⟩ := contrProj_spec hS hG
  have := abs_trace_sub_proj_le (D := whiten B S) (D' := whiten B S') h1 h2
  rw [trace_sub, trace_one, Fintype.card_fin, h3] at this
  rw [trace_contrast_whiten hB hS, trace_inv_whiten hS, abs_sub_comm]
  exact this

/-- The variance term of the score difference: `|tr(KΣKΣ)| ≤ 4 (m - k) ‖D‖²` for
`K = A G AᵀSA G Aᵀ - Σ⁻¹SΣ⁻¹`. -/
theorem abs_trace_scoreMat_le (hB : IsUnit B.det) (hS : Sg = Bᵀ * B) (hG : IsUnit (Aᵀ * Sg * A).det)
    (S : Matrix (Fin m) (Fin m) ℝ) :
    |((A * (Aᵀ * Sg * A)⁻¹ * (Aᵀ * S * A) * (Aᵀ * Sg * A)⁻¹ * Aᵀ - Sg⁻¹ * S * Sg⁻¹) * Sg *
      (A * (Aᵀ * Sg * A)⁻¹ * (Aᵀ * S * A) * (Aᵀ * Sg * A)⁻¹ * Aᵀ - Sg⁻¹ * S * Sg⁻¹) * Sg).trace| ≤
      4 * ‖whiten B S‖ ^ 2 * ((m : ℝ) - k) := by
  obtain ⟨h1, h2, h3⟩ := contrProj_spec hS hG
  have := abs_trace_sq_sub_proj_le (D := whiten B S) h1 h2
  rw [trace_sub, trace_one, Fintype.card_fin, h3] at this
  rw [trace_KSKS hS, whiten_scoreMat hB hS]
  rw [← neg_sub, neg_mul_neg]
  exact this

end Whiten

section Chebyshev

variable {m : ℕ → ℕ}

/-- **Chebyshev for centred Gaussian quadratic forms, general covariance**: under `N(0, Sₙ)`, if `Kₙ` is symmetric and
`tr(KₙSₙKₙSₙ) → 0`, then `yᵀKₙy - tr(KₙSₙ) = o_P(1)` (`E(yᵀKy - tr KS)² = 2 tr(KSKS)`). -/
theorem convP_quadForm_sub_cov {S K : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hS : ∀ n, (S n).PosSemidef)
    (hK : ∀ n, (K n)ᵀ = K n) (h : Tendsto (fun n => (K n * S n * K n * S n).trace) atTop (𝓝 0)) :
    AsymptoticStats.ConvP (fun n => multivariateGaussian 0 (S n))
      (fun n y => quadForm (K n) y - (K n * S n).trace) := by
  refine AsymptoticStats.ConvP.of_lintegral_sq
    (fun n => ((continuous_quadForm _).sub continuous_const).aemeasurable) ?_
  have hlim : Tendsto (fun n => ENNReal.ofReal (2 * (K n * S n * K n * S n).trace)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (h.const_mul 2)
    simpa using this
  refine hlim.congr fun n => ?_
  have hi := AsymptoticStats.integrable_quadForm_mul (S n) (K n) (K n) (hS n) (hK n) (hK n)
    (K n * S n).trace (K n * S n).trace
  have he := AsymptoticStats.integral_quadForm_mul (S n) (K n) (K n) (hS n) (hK n) (hK n)
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => mul_self_nonneg _)]
  simp_rw [sq]

end Chebyshev

end AsymptoticStats.Contrast
