import Mathlib

/-!
# `e^S − 1` against `S`: pointwise comparison and the band integral

Paper: `supp/part2.tex`, proof of `prop:nlkl` / `prop:nlbeta`(c), near region: the field symbol of the perturbation
is `g_u = e^{S_u} − 1` (`S_u` the linear symbol), and on a band where `|S_u| ≤ B`,
`∫(e^{S_u} − 1)² ≥ e^{−2B}∫S_u²`, so the nondegeneracy of the linear symbol (`ass:nlbeta`(ii)) transfers.

* `exp_neg_abs_mul_abs_le`: `e^{−|s|}|s| ≤ |e^s − 1|`;
* `abs_exp_sub_one_le_exp_abs`: `|e^s − 1| ≤ e^{|s|}|s|`;
* `sq_le_exp_sq_expm1`: `|s| ≤ B ⇒ e^{−2B}s² ≤ (e^s − 1)²`;
* **`setIntegral_expm1_sq_ge`**: `|S| ≤ B` on `A` ⇒ `e^{−2B}∫_A S² ≤ ∫_A (e^S − 1)²`.

General (class 1). No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory

/-- `e^{−|s|}|s| ≤ |e^s − 1|`. -/
lemma exp_neg_abs_mul_abs_le (s : ℝ) : Real.exp (-|s|) * |s| ≤ |Real.exp s - 1| := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    have h1 : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
    have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  · rw [abs_of_neg hs, neg_neg]
    have h1 : -s ≤ Real.exp (-s) - 1 := by linarith [Real.add_one_le_exp (-s)]
    have he : Real.exp s - 1 < 0 := by linarith [Real.exp_lt_one_iff.2 hs]
    rw [abs_of_neg he]
    have e : 1 - Real.exp s = Real.exp s * (Real.exp (-s) - 1) := by
      rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [neg_sub, e]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos s).le

/-- `|e^s − 1| ≤ e^{|s|}|s|`. -/
lemma abs_exp_sub_one_le_exp_abs (s : ℝ) : |Real.exp s - 1| ≤ Real.exp |s| * |s| := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs, abs_of_nonneg (by linarith [Real.add_one_le_exp s])]
    -- `e^s − 1 = ∫₀ˢ eᵗ ≤ s e^s`: from `e^{−s} ≥ 1 − s`
    have h := Real.add_one_le_exp (-s)
    have e : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos s]
  · rw [abs_of_neg hs, abs_of_neg (by linarith [Real.exp_lt_one_iff.2 hs])]
    have h := Real.add_one_le_exp s
    have h1 : 1 ≤ Real.exp (-s) := Real.one_le_exp (by linarith)
    nlinarith

/-- `|s| ≤ B ⇒ e^{−2B}s² ≤ (e^s − 1)²`. -/
lemma sq_le_exp_sq_expm1 {s B : ℝ} (hs : |s| ≤ B) : Real.exp (-(2 * B)) * s ^ 2 ≤ (Real.exp s - 1) ^ 2 := by
  have h1 := exp_neg_abs_mul_abs_le s
  have h2 : Real.exp (-B) ≤ Real.exp (-|s|) := Real.exp_le_exp.2 (by linarith)
  have h3 : Real.exp (-B) * |s| ≤ |Real.exp s - 1| :=
    (mul_le_mul_of_nonneg_right h2 (abs_nonneg s)).trans h1
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  rw [mul_pow, sq_abs, sq_abs] at h4
  have e : Real.exp (-B) ^ 2 = Real.exp (-(2 * B)) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rwa [e] at h4

/-- **The band integral**: if `|S| ≤ B` on `A` and `S²` is integrable on `A`, then
`e^{−2B}∫_A S² ≤ ∫_A (e^S − 1)²`. -/
theorem setIntegral_expm1_sq_ge {α : Type*} [MeasurableSpace α] {μ : Measure α} {A : Set α}
    (hA : MeasurableSet A) {S : α → ℝ} (hSm : Measurable S) (hS : IntegrableOn (fun ω => S ω ^ 2) A μ)
    {B : ℝ} (hB : ∀ ω ∈ A, |S ω| ≤ B) :
    Real.exp (-(2 * B)) * ∫ ω in A, S ω ^ 2 ∂μ ≤ ∫ ω in A, (Real.exp (S ω) - 1) ^ 2 ∂μ := by
  have hle : ∀ ω ∈ A, (Real.exp (S ω) - 1) ^ 2 ≤ Real.exp (2 * B) * S ω ^ 2 := fun ω hω => by
    have h := abs_exp_sub_one_le_exp_abs (S ω)
    have h2 : Real.exp |S ω| ≤ Real.exp B := Real.exp_le_exp.2 (hB ω hω)
    have h3 : |Real.exp (S ω) - 1| ≤ Real.exp B * |S ω| :=
      h.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [mul_pow, sq_abs, sq_abs] at h4
    have e : Real.exp B ^ 2 = Real.exp (2 * B) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rwa [e] at h4
  have hint : IntegrableOn (fun ω => (Real.exp (S ω) - 1) ^ 2) A μ := by
    refine Integrable.mono' (hS.const_mul (Real.exp (2 * B))) ?_ ?_
    · exact ((Real.measurable_exp.comp hSm).sub_const 1).pow_const 2 |>.aestronglyMeasurable
    · refine (ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun ω hω => ?_)
      simpa [Real.norm_eq_abs] using hle ω hω
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hS.const_mul _) hint hA fun ω hω => sq_le_exp_sq_expm1 (hB ω hω)

end MLEJets.Bridge
