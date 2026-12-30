import Mathlib

/-!
# Kullback–Leibler divergence between centred Gaussian vectors, in eigenvalue form

For centred Gaussian laws with covariances `Σ₀` and `Σ₁`, let `λᵢ` be the eigenvalues of `Σ₀^{-1/2} Σ₁ Σ₀^{-1/2}`. Then
`KL(N(0,Σ₁) ‖ N(0,Σ₀)) = ½ ∑ φ(λᵢ)` and `KL(N(0,Σ₀) ‖ N(0,Σ₁)) = ½ ∑ φ(λᵢ⁻¹)`, with `φ(x) = x - 1 - log x`.
This file proves the scalar bounds on `φ` that make both divergences comparable with `∑ (λᵢ - 1)²`
(the squared Hilbert–Schmidt norm of `Σ₀^{-1/2} Σ₁ Σ₀^{-1/2} - I`) when the eigenvalues lie in a fixed interval `[a, b]`.
-/

namespace GaussianLean

open Real Finset

/-- One eigenvalue's contribution to twice the Kullback–Leibler divergence. -/
noncomputable def phi (x : ℝ) : ℝ := x - 1 - Real.log x

theorem phi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ phi x := by
  unfold phi; linarith [Real.log_le_sub_one_of_pos hx]

/-- Upper bound: `φ(x) ≤ (x - 1)² / x`. -/
theorem phi_le {x : ℝ} (hx : 0 < x) : phi x ≤ (x - 1) ^ 2 / x := by
  have h := Real.one_sub_inv_le_log_of_pos hx
  have e : (x - 1) ^ 2 / x = x - 1 - (1 - x⁻¹) := by field_simp
  unfold phi; rw [e]; linarith

/-- Lower bound: `φ(x) ≥ (x - 1)² / (√x + 1)²`, from `log x = 2 log √x ≤ 2(√x - 1)`. -/
theorem phi_ge {x : ℝ} (hx : 0 < x) : (x - 1) ^ 2 / (Real.sqrt x + 1) ^ 2 ≤ phi x := by
  set s := Real.sqrt x with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hx
  have hsx : s ^ 2 = x := Real.sq_sqrt hx.le
  have hlog : Real.log x = 2 * Real.log s := by
    rw [← hsx, Real.log_pow]; norm_num
  have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
  have e : (x - 1) ^ 2 / (s + 1) ^ 2 = (s - 1) ^ 2 := by
    rw [← hsx]; field_simp; ring
  unfold phi; rw [e, hlog]; nlinarith [hsx]

/-- Two-sided comparison on an interval `[a, b]`, `0 < a`. -/
theorem phi_comparable {a b x : ℝ} (ha : 0 < a) (hxa : a ≤ x) (hxb : x ≤ b) :
    (x - 1) ^ 2 / (Real.sqrt b + 1) ^ 2 ≤ phi x ∧ phi x ≤ (x - 1) ^ 2 / a := by
  have hx : 0 < x := lt_of_lt_of_le ha hxa
  constructor
  · refine le_trans ?_ (phi_ge hx)
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    have : Real.sqrt x ≤ Real.sqrt b := Real.sqrt_le_sqrt hxb
    have h0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
    nlinarith
  · refine le_trans (phi_le hx) ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) ha hxa

/-- Summed form: if every eigenvalue lies in `[a, b]`, `∑ φ(λᵢ)` is between `m ∑ (λᵢ - 1)²` and `M ∑ (λᵢ - 1)²`
with `m = 1/(√b + 1)²` and `M = 1/a`. -/
theorem sum_phi_comparable {ι : Type*} (s : Finset ι) (lam : ι → ℝ) {a b : ℝ} (ha : 0 < a)
    (h : ∀ i ∈ s, a ≤ lam i ∧ lam i ≤ b) :
    (∑ i ∈ s, (lam i - 1) ^ 2) / (Real.sqrt b + 1) ^ 2 ≤ ∑ i ∈ s, phi (lam i) ∧
    ∑ i ∈ s, phi (lam i) ≤ (∑ i ∈ s, (lam i - 1) ^ 2) / a := by
  constructor
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (phi_comparable ha (h i hi).1 (h i hi).2).1
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (phi_comparable ha (h i hi).1 (h i hi).2).2

/-- The reverse divergence uses `φ(1/x)`, and `(1/x - 1)² = (x - 1)² / x²`; so on `[a, b]` it is comparable with
`(x - 1)²` too. -/
theorem phi_inv_comparable {a b x : ℝ} (ha : 0 < a) (hxa : a ≤ x) (hxb : x ≤ b) :
    (x - 1) ^ 2 / (b ^ 2 * (Real.sqrt a⁻¹ + 1) ^ 2) ≤ phi x⁻¹ ∧ phi x⁻¹ ≤ (x - 1) ^ 2 / (a ^ 2 * b⁻¹) := by
  have hx : 0 < x := lt_of_lt_of_le ha hxa
  have hb : 0 < b := lt_of_lt_of_le hx hxb
  have hi := phi_comparable (a := b⁻¹) (b := a⁻¹) (x := x⁻¹) (by positivity)
    (inv_anti₀ hx hxb) (inv_anti₀ ha hxa)
  have e : (x⁻¹ - 1) ^ 2 = (x - 1) ^ 2 / x ^ 2 := by field_simp; ring
  rw [e] at hi
  constructor
  · refine le_trans ?_ hi.1
    rw [div_div]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    have : x ^ 2 ≤ b ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.sqrt a⁻¹ + 1)]
  · refine le_trans hi.2 ?_
    rw [div_div]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    have : a ^ 2 ≤ x ^ 2 := by nlinarith
    have hbinv : 0 < b⁻¹ := by positivity
    nlinarith

end GaussianLean
