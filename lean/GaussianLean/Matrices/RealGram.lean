import Mathlib

/-!
# Real Gram bounds from complex ones

If real vectors `ũ_k` have Gram entries `ũ_k · ũ_l = Re G_{kl}` and the complex quadratic form of `G`
is bounded, `|∑ c̄_k c_l G_{kl}| ≤ γ |c|²` for complex `c`, then the real quadratic form is bounded by
`γ |c|²` for real `c` (realification of a continuum Gram bound).
-/

namespace GaussianLean

open Matrix

theorem real_quad_le_of_complex {K α : Type*} [Fintype K] [Fintype α] (ut : K → α → ℝ)
    (G : K → K → ℂ) (hG : ∀ k l, ut k ⬝ᵥ ut l = (G k l).re) {γ : ℝ}
    (hc : ∀ c : K → ℂ, ‖∑ k, ∑ l, (starRingEnd ℂ) (c k) * c l * G k l‖ ≤ γ * ∑ k, ‖c k‖ ^ 2)
    (c : K → ℝ) : (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) ≤ γ * ∑ k, c k ^ 2 := by
  have e : (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) =
      (∑ k, ∑ l, (starRingEnd ℂ) ((c k : ℂ)) * (c l : ℂ) * G k l).re := by
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.re_sum, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dotProduct_comm, hG, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
  have := hc (fun k => (c k : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  rw [e]; exact (Complex.re_le_norm _).trans this

end GaussianLean
