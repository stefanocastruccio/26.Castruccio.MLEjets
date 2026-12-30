import Mathlib

/-!
# Two elementary tools for identifiability bounds

* `min_mul_abs_log_le`, `abs_sub_one_le_max_mul_abs_log`: `min(x,1)|log x| ≤ |x-1| ≤ max(x,1)|log x|`, `x > 0`;
* `tsum_wavg_bounds`: if every `y_i` lies on the same side of `1` as `y_{i₀}` and no farther from `1`, the weighted
  average `R = ∑a_iy_i/∑a_i` (`a ≥ 0`) satisfies `(R-1)(y_{i₀}-1) ≥ 0`, `|R-1| ≤ |y_{i₀}-1|` and
  `|R-1| ≥ (a_{i₀}/∑a)|y_{i₀}-1|`.

All class 1.
-/

namespace GaussianLean

open Real

lemma min_mul_abs_log_le {x : ℝ} (hx : 0 < x) : min x 1 * |Real.log x| ≤ |x - 1| := by
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.one_sub_inv_le_log_of_pos hx
  rcases le_or_gt 1 x with h | h
  · rw [min_eq_right h, one_mul, abs_of_nonneg (Real.log_nonneg h), abs_of_nonneg (by linarith)]; exact h1
  · rw [min_eq_left h.le, abs_of_neg (Real.log_neg hx h), abs_of_neg (by linarith)]
    have : x * (1 - x⁻¹) = x - 1 := by field_simp
    nlinarith

lemma abs_sub_one_le_max_mul_abs_log {x : ℝ} (hx : 0 < x) : |x - 1| ≤ max x 1 * |Real.log x| := by
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.one_sub_inv_le_log_of_pos hx
  rcases le_or_gt 1 x with h | h
  · rw [max_eq_left h, abs_of_nonneg (Real.log_nonneg h), abs_of_nonneg (by linarith)]
    have : x * (1 - x⁻¹) = x - 1 := by field_simp
    nlinarith
  · rw [max_eq_right h.le, one_mul, abs_of_neg (Real.log_neg hx h), abs_of_neg (by linarith)]; linarith

/-- **Weighted averages of numbers on one side of `1`.** -/
theorem tsum_wavg_bounds {ι : Type*} {a y : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hsa : Summable a)
    (hsay : Summable fun i => a i * y i) (i₀ : ι) (hS : 0 < ∑' i, a i)
    (hsame : ∀ i, 0 ≤ (y i - 1) * (y i₀ - 1)) (hle : ∀ i, |y i - 1| ≤ |y i₀ - 1|) :
    0 ≤ ((∑' i, a i * y i) / ∑' i, a i - 1) * (y i₀ - 1) ∧
      |(∑' i, a i * y i) / ∑' i, a i - 1| ≤ |y i₀ - 1| ∧
      a i₀ / (∑' i, a i) * |y i₀ - 1| ≤ |(∑' i, a i * y i) / ∑' i, a i - 1| := by
  set S := ∑' i, a i
  set D := y i₀ - 1
  have hT : Summable fun i => a i * (y i - 1) := by
    simpa [mul_sub] using hsay.sub hsa
  set T := ∑' i, a i * (y i - 1)
  have hTe : T = (∑' i, a i * y i) - S := by
    show ∑' i, a i * (y i - 1) = _
    rw [← hsay.tsum_sub hsa]; congr 1; ext i; ring
  have hR : (∑' i, a i * y i) / S - 1 = T / S := by
    rw [hTe, sub_div, div_self hS.ne']
  rw [hR]
  -- `T·D ≥ a_{i₀}D² ≥ 0`
  have hTD : a i₀ * D ^ 2 ≤ T * D := by
    rw [← tsum_mul_right]
    have hs : Summable fun i => a i * (y i - 1) * D := hT.mul_right D
    have h0 : ∀ i, 0 ≤ a i * (y i - 1) * D := fun i => by
      rw [mul_assoc]; exact mul_nonneg (ha i) (hsame i)
    have := hs.le_tsum i₀ (fun i _ => h0 i)
    simpa [D, _root_.sq, mul_assoc] using this
  -- `|T| ≤ |D|S`
  have hTle : |T| ≤ |D| * S := by
    rw [abs_le]
    have hs1 : Summable fun i => a i * |D| := hsa.mul_right _
    constructor
    · have : ∑' i, -(a i * |D|) ≤ T := (hs1.neg).tsum_le_tsum (fun i => by
        have := hle i; have := neg_abs_le (y i - 1)
        nlinarith [ha i]) hT
      rw [tsum_neg, tsum_mul_right] at this; linarith
    · have : T ≤ ∑' i, a i * |D| := hT.tsum_le_tsum (fun i => by
        have := hle i; have := le_abs_self (y i - 1)
        nlinarith [ha i]) hs1
      rw [tsum_mul_right] at this; linarith
  have ha0 := ha i₀
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div]; exact div_nonneg (by nlinarith [sq_nonneg D]) hS.le
  · rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]; exact hTle
  · rw [abs_div, abs_of_pos hS, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hS]
    rcases eq_or_ne D 0 with h0 | h0
    · simp [h0]
    · have hD : 0 < |D| := abs_pos.2 h0
      have : a i₀ * |D| * |D| ≤ |T| * |D| := by
        calc a i₀ * |D| * |D| = a i₀ * D ^ 2 := by rw [mul_assoc, ← _root_.sq, sq_abs]
          _ ≤ T * D := hTD
          _ ≤ |T * D| := le_abs_self _
          _ = |T| * |D| := abs_mul _ _
      exact le_of_mul_le_mul_right this hD

end GaussianLean
