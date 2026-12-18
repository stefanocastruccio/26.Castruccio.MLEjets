import Mathlib

/-!
# Matrix expansions for local asymptotic normality of Gaussian experiments

Deterministic spectral estimates for a real symmetric matrix `E : Matrix n n ℝ` (`E.IsHermitian`, which for
real matrices is `Eᵀ = E`), with `‖E‖` the L2 operator (spectral) norm (`open scoped Matrix.Norms.L2Operator`)
and `tr(E²) = (E * E).trace` the squared Hilbert–Schmidt norm.

## Main results

* `specFun hE f = U diag(f λᵢ) Uᵀ`: a lightweight real spectral calculus, with `specFun_mul`, `specFun_add`,
  `specFun_id`, `trace_specFun` (`tr f(E) = ∑ f(λᵢ)`), `det_specFun` (`det f(E) = ∏ f(λᵢ)`), `norm_specFun`
  (`‖f(E)‖ = maxᵢ |f(λᵢ)|`), `inv_one_add_eq_specFun`, `mul_inv_one_add_eq_specFun`.
* `abs_eigenvalues_le_norm`: `|λᵢ| ≤ ‖E‖`; `trace_mul_self_eq_sum_sq`: `tr(E²) = ∑ λᵢ²`;
  `norm_sq_le_trace_mul_self`: `‖E‖² ≤ tr(E²)`.
* `posDef_one_add`: `‖E‖ < 1 → (1 + E).PosDef`.
* `abs_log_det_sub_le` (**log-det expansion**): if `‖E‖ ≤ 1/2`,
  `|log det(1+E) - tr(E(1+E)⁻¹) - ½ tr(E²)| ≤ 2 ‖E‖ tr(E²)`; scalar version `abs_log_one_add_sub_le`.
* `trace_sq_mul_inv_one_add_sub_le` (**Hilbert–Schmidt closeness**): if `‖E‖ ≤ 1/2`,
  `tr((E(1+E)⁻¹ - E)²) ≤ 4 ‖E‖² tr(E²)`; `trace_sq_mul_inv_one_add_le`: `tr((E(1+E)⁻¹)²) ≤ 4 tr(E²)`;
  `isHermitian_mul_inv_one_add`.
* Hilbert–Schmidt facts for symmetric `A`, `B`: `trace_mul_self_nonneg`, `trace_mul_sq_le` (Cauchy–Schwarz
  `tr(AB)² ≤ tr(A²) tr(B²)`), `abs_trace_mul_le`, `trace_add_mul_self_le` (`tr((A+B)²) ≤ 2tr(A²) + 2tr(B²)`).
* `abs_trace_add_mul_self_sub_le` (**quadratic expansion**): `|tr((D+R)²) - tr(D²)| ≤ 2√tr(D²)√tr(R²) + tr(R²)`.

## Relation to Mathlib

Mathlib has the spectral theorem (`Matrix.IsHermitian.spectral_theorem`), `det`/`trace` as product/sum of
eigenvalues, and the operator-vs-Frobenius norm comparison (`Matrix.l2_opNorm_le_frobenius_norm`). New here:
the explicit `specFun` calculus for real symmetric matrices (an elementary alternative to `cfc`, with exact
trace/det/inverse/norm formulas), the eigenvalue bound `|λᵢ| ≤ ‖E‖`, and all the quantitative expansions above.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace AsymptoticStats

variable {n : Type*} [Fintype n]

section Spectral

variable [DecidableEq n]

/-- Real spectral calculus for a real symmetric matrix: `specFun hE f = U diag(f λᵢ) Uᵀ`, where
`E = U diag(λᵢ) Uᵀ` is the diagonalisation given by `Matrix.IsHermitian.spectral_theorem`. -/
noncomputable def specFun {E : Matrix n n ℝ} (hE : E.IsHermitian) (f : ℝ → ℝ) : Matrix n n ℝ :=
  (hE.eigenvectorUnitary : Matrix n n ℝ) * diagonal (fun i => f (hE.eigenvalues i)) *
    star (hE.eigenvectorUnitary : Matrix n n ℝ)

variable {E : Matrix n n ℝ} (hE : E.IsHermitian)
include hE

/-- The spectral calculus is multiplicative. -/
theorem specFun_mul (f g : ℝ → ℝ) :
    specFun hE f * specFun hE g = specFun hE (fun x => f x * g x) := by
  simp only [specFun]
  rw [show ∀ A B C D F : Matrix n n ℝ, A * B * C * (D * F * C) = A * B * (C * D) * F * C by
    intros; simp only [mul_assoc]]
  rw [Unitary.coe_star_mul_self, mul_one]
  simp only [mul_assoc]
  rw [← mul_assoc (diagonal _), diagonal_mul_diagonal]

/-- The spectral calculus is additive. -/
theorem specFun_add (f g : ℝ → ℝ) :
    specFun hE f + specFun hE g = specFun hE (fun x => f x + g x) := by
  simp only [specFun, ← add_mul, ← mul_add, diagonal_add]

/-- `specFun hE id = E` (the spectral theorem). -/
theorem specFun_id : specFun hE id = E := by
  conv_rhs => rw [hE.spectral_theorem]
  simp [specFun]

/-- `specFun hE 1 = 1`. -/
theorem specFun_one : specFun hE (fun _ => 1) = 1 := by
  simp [specFun]

/-- `tr f(E) = ∑ f(λᵢ)`. -/
theorem trace_specFun (f : ℝ → ℝ) : (specFun hE f).trace = ∑ i, f (hE.eigenvalues i) := by
  rw [specFun, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal]

/-- `det f(E) = ∏ f(λᵢ)`. -/
theorem det_specFun (f : ℝ → ℝ) : (specFun hE f).det = ∏ i, f (hE.eigenvalues i) := by
  rw [specFun, det_mul, det_mul, det_diagonal, mul_comm, ← mul_assoc, ← det_mul,
    Unitary.coe_star_mul_self, det_one, one_mul]

/-- `f(E)` is symmetric. -/
theorem isHermitian_specFun (f : ℝ → ℝ) : (specFun hE f).IsHermitian := by
  rw [IsHermitian, specFun, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose,
    ← star_eq_conjTranspose, star_star, ← star_eq_conjTranspose, mul_assoc]
  simp

/-- Operator norm of `f(E)`: `‖f(E)‖ = maxᵢ |f(λᵢ)|` (sup norm of the vector `(f λᵢ)ᵢ`). -/
theorem norm_specFun (f : ℝ → ℝ) : ‖specFun hE f‖ = ‖fun i => f (hE.eigenvalues i)‖ := by
  rw [specFun, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hE.eigenvectorUnitary.2),
    CStarRing.norm_mem_unitary_mul _ hE.eigenvectorUnitary.2, l2_opNorm_diagonal]

/-- The spectral calculus commutes with subtraction. -/
theorem specFun_sub (f g : ℝ → ℝ) :
    specFun hE f - specFun hE g = specFun hE (fun x => f x - g x) := by
  simp only [specFun, ← sub_mul, ← mul_sub, diagonal_sub]

/-- `f(E)` only depends on the values of `f` at the eigenvalues. -/
theorem specFun_congr {f g : ℝ → ℝ} (h : ∀ i, f (hE.eigenvalues i) = g (hE.eigenvalues i)) :
    specFun hE f = specFun hE g := by
  simp only [specFun, funext h]

/-- `1 + E = f(E)` with `f x = 1 + x`. -/
theorem one_add_eq_specFun : 1 + E = specFun hE (fun x => 1 + x) := by
  have h := specFun_add hE (fun _ => 1) id
  rw [specFun_one, specFun_id] at h
  exact h

/-- `f(E)` is positive definite when `f` is positive at every eigenvalue. -/
theorem posDef_specFun {f : ℝ → ℝ} (h : ∀ i, 0 < f (hE.eigenvalues i)) :
    (specFun hE f).PosDef :=
  (Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe).2
    (posDef_diagonal_iff.2 h)

/-- `(1 + E)⁻¹ = f(E)` with `f x = (1 + x)⁻¹`, when no eigenvalue equals `-1`. -/
theorem inv_one_add_eq_specFun (h : ∀ i, 1 + hE.eigenvalues i ≠ 0) :
    (1 + E)⁻¹ = specFun hE (fun x => (1 + x)⁻¹) := by
  rw [one_add_eq_specFun hE]
  refine inv_eq_left_inv ?_
  rw [specFun_mul, specFun_congr hE (g := fun _ => 1) (fun i => inv_mul_cancel₀ (h i)),
    specFun_one]

/-- `E (1 + E)⁻¹ = f(E)` with `f x = x / (1 + x)`, when no eigenvalue equals `-1`. -/
theorem mul_inv_one_add_eq_specFun (h : ∀ i, 1 + hE.eigenvalues i ≠ 0) :
    E * (1 + E)⁻¹ = specFun hE (fun x => x / (1 + x)) := by
  have h' := specFun_mul hE id (fun x => (1 + x)⁻¹)
  rw [specFun_id, ← inv_one_add_eq_specFun hE h] at h'
  simpa [div_eq_mul_inv] using h'

/-- The L2 operator norm of a symmetric matrix is the sup norm of its eigenvalue vector. -/
theorem norm_eq_norm_eigenvalues : ‖E‖ = ‖hE.eigenvalues‖ := by
  conv_lhs => rw [← specFun_id hE]
  rw [norm_specFun]
  rfl

/-- `|λᵢ| ≤ ‖E‖` for every eigenvalue of a symmetric `E` (L2 operator norm). -/
theorem abs_eigenvalues_le_norm (i : n) : |hE.eigenvalues i| ≤ ‖E‖ := by
  rw [norm_eq_norm_eigenvalues hE, ← Real.norm_eq_abs]
  exact norm_le_pi_norm hE.eigenvalues i

/-- `tr(E²) = ∑ λᵢ²` for symmetric `E`. -/
theorem trace_mul_self_eq_sum_sq : (E * E).trace = ∑ i, hE.eigenvalues i ^ 2 := by
  have h := specFun_mul hE id id
  rw [specFun_id] at h
  rw [h, trace_specFun]
  simp [sq]

/-- `‖E‖² ≤ tr(E²)` for symmetric `E`: the operator norm is at most the Hilbert–Schmidt norm. -/
theorem norm_sq_le_trace_mul_self : ‖E‖ ^ 2 ≤ (E * E).trace := by
  rw [trace_mul_self_eq_sum_sq hE]
  have hS : 0 ≤ ∑ i, hE.eigenvalues i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ‖E‖ ≤ √(∑ i, hE.eigenvalues i ^ 2) := by
    rw [norm_eq_norm_eigenvalues hE, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (hE.eigenvalues j))
      (Finset.mem_univ i))
  calc ‖E‖ ^ 2 ≤ √(∑ i, hE.eigenvalues i ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = _ := Real.sq_sqrt hS

omit hE in
/-- Scalar expansion: for `|x| ≤ 1/2`, `|log(1+x) - x/(1+x) - x²/2| ≤ 2|x|³`
(`log(1+x) - x/(1+x) = x²/2 - 2x³/3 + …`). Proof via the fifth-order Taylor remainder of the
logarithm (`Real.abs_log_sub_add_sum_range_le`). -/
theorem abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x / (1 + x) - x ^ 2 / 2| ≤ 2 * |x| ^ 3 := by
  have hx1 : |-x| < 1 := by rw [abs_neg]; linarith
  have hR := Real.abs_log_sub_add_sum_range_le hx1 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at hR
  push_cast at hR
  set R := -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 3 + (-x) ^ 4 / 4 + (-x) ^ 5 / 5 + Real.log (1 + x)
    with hRdef
  have ha := abs_nonneg x
  have hxl := (abs_le.1 hx).1
  have hxu := (abs_le.1 hx).2
  have h1x : 0 < 1 + x := by linarith
  have hRb : |R| ≤ |x| ^ 3 / 4 := by
    refine le_trans (le_of_eq ?_) (hR.trans ?_)
    · rw [hRdef]; congr 1; ring
    rw [div_le_iff₀ (by linarith)]
    have : |x| ^ 3 ≤ 1 / 8 := by
      calc |x| ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ ha hx 3
        _ = 1 / 8 := by norm_num
    have h3 := pow_nonneg ha 3
    nlinarith
  have hkey : Real.log (1 + x) - x / (1 + x) - x ^ 2 / 2 =
      R + x ^ 3 * (1 / 3 - x / 4 + x ^ 2 / 5 - 1 / (1 + x)) := by
    rw [hRdef]; field_simp; ring
  have hc : |1 / 3 - x / 4 + x ^ 2 / 5 - 1 / (1 + x)| ≤ 7 / 4 := by
    rw [abs_le]
    have hinv : 1 / (1 + x) * (1 + x) = 1 := by field_simp
    have hinvpos : 0 < 1 / (1 + x) := by positivity
    constructor <;> nlinarith
  rw [hkey]
  calc |R + x ^ 3 * (1 / 3 - x / 4 + x ^ 2 / 5 - 1 / (1 + x))|
      ≤ |R| + |x| ^ 3 * |1 / 3 - x / 4 + x ^ 2 / 5 - 1 / (1 + x)| := by
        rw [← abs_pow, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |x| ^ 3 / 4 + |x| ^ 3 * (7 / 4) := by gcongr
    _ = 2 * |x| ^ 3 := by ring

/-- If `‖E‖ < 1`, every `1 + λᵢ` is positive. -/
theorem one_add_eigenvalues_pos (hE1 : ‖E‖ < 1) (i : n) : 0 < 1 + hE.eigenvalues i := by
  have := (abs_lt.1 (lt_of_le_of_lt (abs_eigenvalues_le_norm hE i) hE1)).1
  linarith

/-- If `‖E‖ < 1` (in particular if `‖E‖ ≤ 1/2`), then `1 + E` is positive definite. -/
theorem posDef_one_add (hE1 : ‖E‖ < 1) : (1 + E).PosDef := by
  rw [one_add_eq_specFun hE]
  exact posDef_specFun hE fun i => one_add_eigenvalues_pos hE hE1 i

/-- `det(1 + E) = ∏ (1 + λᵢ)`. -/
theorem det_one_add_eq_prod : (1 + E).det = ∏ i, (1 + hE.eigenvalues i) := by
  rw [one_add_eq_specFun hE, det_specFun]

/-- `tr(E (1 + E)⁻¹) = ∑ λᵢ/(1 + λᵢ)` when `‖E‖ < 1`. -/
theorem trace_mul_inv_one_add (hE1 : ‖E‖ < 1) :
    (E * (1 + E)⁻¹).trace = ∑ i, hE.eigenvalues i / (1 + hE.eigenvalues i) := by
  rw [mul_inv_one_add_eq_specFun hE fun i => (one_add_eigenvalues_pos hE hE1 i).ne', trace_specFun]

/-- `log det(1 + E) = ∑ log(1 + λᵢ)` when `‖E‖ < 1`. -/
theorem log_det_one_add (hE1 : ‖E‖ < 1) :
    Real.log (1 + E).det = ∑ i, Real.log (1 + hE.eigenvalues i) := by
  rw [det_one_add_eq_prod hE, Real.log_prod]
  exact fun i _ => (one_add_eigenvalues_pos hE hE1 i).ne'

/-- **Log-determinant expansion.** If `E` is symmetric with `‖E‖ ≤ 1/2`, then
`|log det(1+E) - tr(E(1+E)⁻¹) - ½ tr(E²)| ≤ 2 ‖E‖ tr(E²)`. -/
theorem abs_log_det_sub_le (hE1 : ‖E‖ ≤ 1 / 2) :
    |Real.log (1 + E).det - (E * (1 + E)⁻¹).trace - (E * E).trace / 2| ≤
      2 * ‖E‖ * (E * E).trace := by
  have hlt : ‖E‖ < 1 := by linarith
  rw [log_det_one_add hE hlt, trace_mul_inv_one_add hE hlt, trace_mul_self_eq_sum_sq hE,
    Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hi := abs_eigenvalues_le_norm hE i
  refine (abs_log_one_add_sub_le (hi.trans hE1)).trans ?_
  rw [show |hE.eigenvalues i| ^ 3 = |hE.eigenvalues i| * hE.eigenvalues i ^ 2 by
    rw [pow_succ', sq_abs]]
  rw [← mul_assoc]
  gcongr

/-- `E (1 + E)⁻¹` is symmetric when `‖E‖ < 1`. -/
theorem isHermitian_mul_inv_one_add (hE1 : ‖E‖ < 1) : (E * (1 + E)⁻¹).IsHermitian := by
  rw [mul_inv_one_add_eq_specFun hE fun i => (one_add_eigenvalues_pos hE hE1 i).ne']
  exact isHermitian_specFun hE _

/-- **Hilbert–Schmidt closeness.** If `‖E‖ ≤ 1/2`, then
`tr((E(1+E)⁻¹ - E)²) ≤ 4 ‖E‖² tr(E²)` (eigenvalues `x/(1+x) - x = -x²/(1+x)`). -/
theorem trace_sq_mul_inv_one_add_sub_le (hE1 : ‖E‖ ≤ 1 / 2) :
    ((E * (1 + E)⁻¹ - E) * (E * (1 + E)⁻¹ - E)).trace ≤ 4 * ‖E‖ ^ 2 * (E * E).trace := by
  have hlt : ‖E‖ < 1 := by linarith
  have h := specFun_sub hE (fun x => x / (1 + x)) id
  rw [specFun_id, ← mul_inv_one_add_eq_specFun hE
    fun i => (one_add_eigenvalues_pos hE hlt i).ne'] at h
  rw [h, specFun_mul, trace_specFun, trace_mul_self_eq_sum_sq hE, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := abs_eigenvalues_le_norm hE i
  have hpos := one_add_eigenvalues_pos hE hlt i
  set x := hE.eigenvalues i
  have hx := abs_le.1 (hi.trans hE1)
  set y := x / (1 + x) with hy
  have hyx : y * (1 + x) = x := by rw [hy]; field_simp
  have hy2 : y ^ 2 ≤ 4 * x ^ 2 := by
    have h14 : 1 / 4 ≤ (1 + x) ^ 2 := by nlinarith
    have hsq : y ^ 2 * (1 + x) ^ 2 = x ^ 2 := by rw [← mul_pow, hyx]
    nlinarith [mul_le_mul_of_nonneg_left h14 (sq_nonneg y)]
  have hyx' : y - x = -(x * y) := by linear_combination hyx
  have hx2 : x ^ 2 ≤ ‖E‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hi 2
  simp only [id]
  rw [hyx']
  nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg (sq_nonneg x) (sq_nonneg y)]

/-- If `‖E‖ ≤ 1/2`, then `tr((E(1+E)⁻¹)²) ≤ 4 tr(E²)`. -/
theorem trace_sq_mul_inv_one_add_le (hE1 : ‖E‖ ≤ 1 / 2) :
    ((E * (1 + E)⁻¹) * (E * (1 + E)⁻¹)).trace ≤ 4 * (E * E).trace := by
  have hlt : ‖E‖ < 1 := by linarith
  rw [mul_inv_one_add_eq_specFun hE fun i => (one_add_eigenvalues_pos hE hlt i).ne',
    specFun_mul, trace_specFun, trace_mul_self_eq_sum_sq hE, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := abs_eigenvalues_le_norm hE i
  have hpos := one_add_eigenvalues_pos hE hlt i
  set x := hE.eigenvalues i
  have hx := abs_le.1 (hi.trans hE1)
  set y := x / (1 + x) with hy
  have hyx : y * (1 + x) = x := by rw [hy]; field_simp
  have hy2 : y ^ 2 ≤ 4 * x ^ 2 := by
    have h14 : 1 / 4 ≤ (1 + x) ^ 2 := by nlinarith
    have hsq : y ^ 2 * (1 + x) ^ 2 = x ^ 2 := by rw [← mul_pow, hyx]
    nlinarith [mul_le_mul_of_nonneg_left h14 (sq_nonneg y)]
  nlinarith

end Spectral

section HilbertSchmidt

variable {A B : Matrix n n ℝ}

/-- Frobenius form of the trace pairing: `tr(AB) = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ` for symmetric `B`. -/
theorem trace_mul_eq_sum_mul (hB : B.IsHermitian) :
    (A * B).trace = ∑ i, ∑ j, A i j * B i j := by
  simp only [trace, diag]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hB.apply i j, star_trivial]

/-- `tr(A²) = ∑ᵢⱼ Aᵢⱼ²` for symmetric `A`. -/
theorem trace_mul_self_eq_sum_entries_sq (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
  rw [trace_mul_eq_sum_mul hA]
  simp [sq]

/-- `tr(A²) ≥ 0` for symmetric `A`. -/
theorem trace_mul_self_nonneg (hA : A.IsHermitian) : 0 ≤ (A * A).trace := by
  rw [trace_mul_self_eq_sum_entries_sq hA]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

/-- **Cauchy–Schwarz** for the Frobenius inner product: `tr(AB)² ≤ tr(A²) tr(B²)`,
`A`, `B` symmetric. -/
theorem trace_mul_sq_le (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace ^ 2 ≤ (A * A).trace * (B * B).trace := by
  rw [trace_mul_eq_sum_mul hB, trace_mul_self_eq_sum_entries_sq hA, trace_mul_self_eq_sum_entries_sq hB]
  simp only [← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- `|tr(AB)| ≤ √tr(A²) √tr(B²)` for symmetric `A`, `B`. -/
theorem abs_trace_mul_le (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |(A * B).trace| ≤ √(A * A).trace * √(B * B).trace := by
  rw [← Real.sqrt_mul (trace_mul_self_nonneg hA)]
  exact Real.abs_le_sqrt (trace_mul_sq_le hA hB)

/-- `tr((A+B)²) ≤ 2 tr(A²) + 2 tr(B²)` for symmetric `A`, `B`. -/
theorem trace_add_mul_self_le (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A + B) * (A + B)).trace ≤ 2 * (A * A).trace + 2 * (B * B).trace := by
  rw [trace_mul_self_eq_sum_entries_sq (hA.add hB), trace_mul_self_eq_sum_entries_sq hA,
    trace_mul_self_eq_sum_entries_sq hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply]
  nlinarith [sq_nonneg (A i j - B i j)]

/-- `tr((A+B)²) = tr(A²) + 2 tr(AB) + tr(B²)` (any square matrices). -/
theorem trace_add_mul_self_eq :
    ((A + B) * (A + B)).trace = (A * A).trace + 2 * (A * B).trace + (B * B).trace := by
  have hBA : (B * A).trace = (A * B).trace := trace_mul_comm B A
  rw [add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, hBA]
  ring

/-- **Quadratic expansion of the trace term.** For symmetric `D`, `R` (so `E = D + R`),
`|tr(E²) - tr(D²)| ≤ 2 √tr(D²) √tr(R²) + tr(R²)`. -/
theorem abs_trace_add_mul_self_sub_le {D R : Matrix n n ℝ} (hD : D.IsHermitian)
    (hR : R.IsHermitian) :
    |((D + R) * (D + R)).trace - (D * D).trace| ≤
      2 * √(D * D).trace * √(R * R).trace + (R * R).trace := by
  rw [trace_add_mul_self_eq]
  have h1 := abs_trace_mul_le hD hR
  have h2 := trace_mul_self_nonneg hR
  calc |(D * D).trace + 2 * (D * R).trace + (R * R).trace - (D * D).trace|
      = |2 * (D * R).trace + (R * R).trace| := by ring_nf
    _ ≤ |2 * (D * R).trace| + |(R * R).trace| := abs_add_le _ _
    _ = 2 * |(D * R).trace| + (R * R).trace := by rw [abs_mul, abs_two, abs_of_nonneg h2]
    _ ≤ 2 * (√(D * D).trace * √(R * R).trace) + (R * R).trace := by gcongr
    _ = _ := by ring

end HilbertSchmidt

end AsymptoticStats
