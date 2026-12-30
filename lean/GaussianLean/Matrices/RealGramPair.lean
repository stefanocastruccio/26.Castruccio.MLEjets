import GaussianLean.Matrices.RealGram
import GaussianLean.Traces.TestVectorTrace

/-!
# Real Gram bounds for realified complex families

A complex family `w_k` (Gram matrix `G_{kl} = ⟨w_k, w_l⟩`) is, over `ℝ`, the family `w_k, i·w_k` indexed by
`K × Fin 2`, with real Gram entries `Re(conj(ι_a) ι_b G_{kl})`, `ι = (1, i)` (`R1.unitTwo`).

* `real_quad_le_of_complex_pair`: the complex quadratic form bound `|∑ c̄_k c_l G_{kl}| ≤ γ|c|²` gives the real one
  for the realified family (the companion of `real_quad_le_of_complex`, which covers the family `w_k` alone);
* `rvec_sum_unitTwo`: `∑_{k,a} c_{ka} rvec(ι_a w_k) = rvec(∑_k z_k w_k)`, `z_k = c_{k0} + i c_{k1}`;
* `sum_norm_sq_pair`: `∑_k |z_k|² = ∑_{k,a} c_{ka}²`.
-/

namespace GaussianLean

open Matrix GaussianLean.R1

set_option linter.unusedSectionVars false

/-- `z_k = c_{k0} + i c_{k1}`. -/
noncomputable def pairCplx {K : Type*} (c : K × Fin 2 → ℝ) (k : K) : ℂ :=
  ∑ a : Fin 2, (c (k, a) : ℂ) * unitTwo a

lemma pairCplx_eq {K : Type*} (c : K × Fin 2 → ℝ) (k : K) :
    pairCplx c k = (c (k, 0) : ℂ) + (c (k, 1) : ℂ) * Complex.I := by
  simp [pairCplx, Fin.sum_univ_two, unitTwo]

lemma sum_norm_sq_pair {K : Type*} [Fintype K] (c : K × Fin 2 → ℝ) :
    ∑ k, ‖pairCplx c k‖ ^ 2 = ∑ p, c p ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pairCplx_eq, Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two]
  simp; ring

/-- **Realified Gram bound.** If `ũ_{(k,a)} · ũ_{(l,b)} = Re(conj(ι_a) ι_b G_{kl})` and the complex quadratic form of
`G` is bounded by `γ`, then so is the real quadratic form of the family `ũ` indexed by `K × Fin 2`. -/
theorem real_quad_le_of_complex_pair {K α : Type*} [Fintype K] [Fintype α] (ut : K × Fin 2 → α → ℝ)
    (G : K → K → ℂ)
    (hG : ∀ p p', ut p ⬝ᵥ ut p' = ((star (unitTwo p.2) * unitTwo p'.2) * G p.1 p'.1).re) {γ : ℝ}
    (hc : ∀ c : K → ℂ, ‖∑ k, ∑ l, (starRingEnd ℂ) (c k) * c l * G k l‖ ≤ γ * ∑ k, ‖c k‖ ^ 2)
    (c : K × Fin 2 → ℝ) : (∑ p, c p • ut p) ⬝ᵥ (∑ p, c p • ut p) ≤ γ * ∑ p, c p ^ 2 := by
  have e : (∑ p, c p • ut p) ⬝ᵥ (∑ p, c p • ut p) =
      (∑ k, ∑ l, (starRingEnd ℂ) (pairCplx c k) * pairCplx c l * G k l).re := by
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, hG,
      Complex.re_sum]
    conv_rhs => rw [Finset.sum_comm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [pairCplx_eq, unitTwo, Complex.mul_re, Complex.mul_im, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.star_def, Complex.neg_re, Complex.neg_im]
    simp
    ring
  rw [e, ← sum_norm_sq_pair]
  exact (Complex.re_le_norm _).trans (hc _)

/-- `∑_{k,a} c_{ka} rvec(ι_a w_k) = rvec(∑_k z_k w_k)`. -/
lemma rvec_sum_unitTwo {K ι : Type*} [Fintype K] (c : K × Fin 2 → ℝ) (w : K → ι → ℂ) :
    ∑ p, c p • rvec (unitTwo p.2 • w p.1) = rvec (∑ k, pairCplx c k • w k) := by
  ext (i | i) <;>
  · simp only [rvec, Finset.sum_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, Complex.re_sum,
      Complex.im_sum, Fintype.sum_prod_type, Fin.sum_univ_two, pairCplx_eq, unitTwo, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [sub_eq_add_neg]

lemma rvec_sub {ι : Type*} (z w : ι → ℂ) : rvec (z - w) = rvec z - rvec w := by
  ext (i | i) <;> simp [rvec]

/-- `|∑_{k,a} c_{ka}(rvec(ι_a w_k) − rvec(ι_a w̃_k))|² = |∑_k z_k(w_k − w̃_k)|²`. -/
lemma rvec_pair_close {K ι : Type*} [Fintype K] [Fintype ι] (c : K × Fin 2 → ℝ) (w wt : K → ι → ℂ) :
    (∑ p, c p • (rvec (unitTwo p.2 • w p.1) - rvec (unitTwo p.2 • wt p.1))) ⬝ᵥ
        (∑ p, c p • (rvec (unitTwo p.2 • w p.1) - rvec (unitTwo p.2 • wt p.1))) =
      (star (∑ k, pairCplx c k • (w k - wt k)) ⬝ᵥ (∑ k, pairCplx c k • (w k - wt k))).re := by
  simp_rw [← rvec_sub, ← smul_sub]
  rw [rvec_sum_unitTwo c (fun k => w k - wt k), rvec_dot]

end GaussianLean
