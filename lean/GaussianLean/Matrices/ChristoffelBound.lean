import Mathlib

/-!
# The Christoffel-function bound for complex exponential sums

Moved from `MLEJets.Christoffel` (general part). Namespace `GaussianLean.R1` kept.
* `norm_sum_mul_sq_le`: `|∑ c_k e_k|² ≤ n ∑ |c_k|²` for `|e_k| ≤ 1`;
* `quadC S c = Re(c* S c)`, `quadC_add_smul_one`: `c*(S + sI)c = c* S c + s|c|²`;
* `christoffel_le`: if `c* S c ≥ λ|c|²` for all `c`, then `|∑ c_k e_k|² ≤ n/λ` for unit `e_k` and `c* S c ≤ 1`.
-/

namespace GaussianLean.R1

open Matrix
open scoped ComplexConjugate

variable {n : ℕ}

/-- Cauchy–Schwarz: `|∑ c_k e_k|² ≤ n ∑ |c_k|²` for `|e_k| ≤ 1`. -/
theorem norm_sum_mul_sq_le (c e : Fin n → ℂ) (he : ∀ k, ‖e k‖ ≤ 1) :
    ‖∑ k, c k * e k‖ ^ 2 ≤ n * ∑ k, ‖c k‖ ^ 2 := by
  have h1 : ‖∑ k, c k * e k‖ ≤ ∑ k, ‖c k‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (he k)
  have h2 : (∑ k, ‖c k‖) ^ 2 ≤ n * ∑ k, ‖c k‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ‖c k‖)
    simpa using this
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- The real quadratic form `c* S c` (real part; it is real for Hermitian `S`). -/
noncomputable def quadC (S : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ) : ℝ := (star c ⬝ᵥ (S *ᵥ c)).re

/-- **Christoffel bound.** If `c* Σ₀ c ≥ λ|c|²` (`λ > 0`) for all `c`, then for every `w = ∑ c_k v_k` with
`‖w‖² = c* Σ₀ c ≤ 1`, `|w₁(ω)|² = |∑ c_k e_k|² ≤ n/λ`; so `ϰ ≤ n/λ`. -/
theorem christoffel_le (S : Matrix (Fin n) (Fin n) ℂ) (lam : ℝ) (hlam : 0 < lam)
    (hS : ∀ c, lam * ∑ k, ‖c k‖ ^ 2 ≤ quadC S c) (e : Fin n → ℂ) (he : ∀ k, ‖e k‖ = 1)
    (c : Fin n → ℂ) (hc : quadC S c ≤ 1) :
    ‖∑ k, c k * e k‖ ^ 2 ≤ n / lam := by
  have h1 := norm_sum_mul_sq_le c e fun k => (he k).le
  have h2 : ∑ k, ‖c k‖ ^ 2 ≤ 1 / lam := by
    rw [le_div_iff₀ hlam]; linarith [hS c]
  calc ‖∑ k, c k * e k‖ ^ 2 ≤ n * ∑ k, ‖c k‖ ^ 2 := h1
    _ ≤ n * (1 / lam) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = n / lam := by ring

/-- `c* (Σ_f + s I) c = c* Σ_f c + s |c|²`. -/
lemma quadC_add_smul_one (Sf : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (c : Fin n → ℂ) :
    quadC (Sf + (s : ℂ) • 1) c = quadC Sf c + s * ∑ k, ‖c k‖ ^ 2 := by
  unfold quadC
  rw [add_mulVec, dotProduct_add, Complex.add_re, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  congr 2
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.conj_mul']
  norm_cast

end GaussianLean.R1
