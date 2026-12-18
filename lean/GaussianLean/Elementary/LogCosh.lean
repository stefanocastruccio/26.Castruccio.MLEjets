import Mathlib

/-!
# Scalar core of the Hellinger affinity bound for Gaussian vectors

For centred Gaussian vectors whose covariances have generalized eigenvalues `μᵢ`, minus the log Hellinger affinity is
`½ ∑ ζ(log μᵢ)` with `ζ(x) = log cosh(x/2)`. This file proves the scalar inequalities that turn a perturbation
`log μᵢ = aᵢ + eᵢ`, `|eᵢ| ≤ 3ε`, into the lower bound `½ ∑ min{ζ(aᵢ+eᵢ),1} ≥ ¼ ∑ min{ζ(aᵢ),1} - (9/16) m ε²`.
-/

namespace GaussianLean

open Real Finset

/-- `ζ(x) = log cosh(x/2)`. -/
noncomputable def zeta (x : ℝ) : ℝ := Real.log (Real.cosh (x / 2))

lemma zeta_nonneg (x : ℝ) : 0 ≤ zeta x := Real.log_nonneg (Real.one_le_cosh _)

lemma zeta_neg (x : ℝ) : zeta (-x) = zeta x := by unfold zeta; rw [neg_div, Real.cosh_neg]

/-- `ζ(e) ≤ e²/8`, from `cosh y ≤ exp(y²/2)`. -/
lemma zeta_le_sq (e : ℝ) : zeta e ≤ e ^ 2 / 8 := by
  unfold zeta
  have h := Real.cosh_le_exp_half_sq (e / 2)
  have := (Real.log_le_log_iff (Real.cosh_pos _) (Real.exp_pos _)).mpr h
  rw [Real.log_exp] at this; linarith [show (e / 2) ^ 2 / 2 = e ^ 2 / 8 by ring]

/-- `ζ(2x) ≤ 4 ζ(x)`: with `c = cosh(x/2)`, `cosh x = 2c² - 1 ≤ c⁴`. -/
lemma zeta_two_mul (x : ℝ) : zeta (2 * x) ≤ 4 * zeta x := by
  unfold zeta
  set c := Real.cosh (x / 2)
  have hc : 0 < c := Real.cosh_pos _
  have hcx : Real.cosh x = 2 * c ^ 2 - 1 := by
    have h1 := Real.cosh_two_mul (x / 2)
    have h2 := Real.cosh_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1; rw [h1]; simp only [c]; linarith
  rw [show 2 * x / 2 = x by ring, hcx, show 4 * Real.log c = Real.log (c ^ 4) by rw [Real.log_pow]; norm_num]
  apply Real.log_le_log (by nlinarith [Real.one_le_cosh (x / 2)])
  nlinarith [sq_nonneg (c ^ 2 - 1)]

/-- Midpoint convexity: `ζ((u+v)/2) ≤ (ζ u + ζ v)/2`, i.e. `cosh((p+q)/2)² ≤ cosh p cosh q`. -/
lemma zeta_midpoint (u v : ℝ) : zeta ((u + v) / 2) ≤ (zeta u + zeta v) / 2 := by
  unfold zeta
  set p := u / 2; set q := v / 2
  have hm : (u + v) / 2 / 2 = (p + q) / 2 := by simp only [p, q]; ring
  rw [hm]
  have key : Real.cosh ((p + q) / 2) ^ 2 ≤ Real.cosh p * Real.cosh q := by
    have h1 := Real.cosh_two_mul ((p + q) / 2)
    have h2 := Real.cosh_sq ((p + q) / 2)
    rw [show 2 * ((p + q) / 2) = p + q by ring] at h1
    have h3 := Real.cosh_add p q
    have h4 := Real.cosh_sub p q
    have h5 := Real.one_le_cosh (p - q)
    nlinarith
  have hpos := Real.cosh_pos ((p + q) / 2)
  have := Real.log_le_log (by positivity) key
  rw [Real.log_pow, Real.log_mul (Real.cosh_pos p).ne' (Real.cosh_pos q).ne'] at this
  push_cast at this; linarith

/-- `ζ(a) ≤ 2ζ(a+e) + 2ζ(e)`. -/
lemma zeta_le_two (a e : ℝ) : zeta a ≤ 2 * zeta (a + e) + 2 * zeta e := by
  have h := zeta_midpoint (2 * (a + e)) (2 * (-e))
  rw [show (2 * (a + e) + 2 * -e) / 2 = a by ring] at h
  have h1 := zeta_two_mul (a + e)
  have h2 := zeta_two_mul (-e)
  rw [zeta_neg] at h2
  linarith

/-- Truncated version: `min{ζ(a+e),1} ≥ ½ min{ζ(a),1} - ζ(e)`. -/
lemma min_zeta_add_ge (a e : ℝ) : (1 / 2) * min (zeta a) 1 - zeta e ≤ min (zeta (a + e)) 1 := by
  have h := zeta_le_two a e
  have he := zeta_nonneg e
  rcases le_total (zeta (a + e)) 1 with h1 | h1
  · rw [min_eq_left h1]
    have : min (zeta a) 1 ≤ zeta a := min_le_left _ _
    linarith
  · rw [min_eq_right h1]
    have : min (zeta a) 1 ≤ 1 := min_le_right _ _
    linarith

/-- `log((1+ε)/(1-ε)) ≤ 3ε` for `0 ≤ ε ≤ 1/3`. -/
lemma log_ratio_le (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 3) : Real.log ((1 + ε) / (1 - ε)) ≤ 3 * ε := by
  have hpos : 0 < (1 + ε) / (1 - ε) := by apply div_pos <;> linarith
  refine le_trans (Real.log_le_sub_one_of_pos hpos) ?_
  rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
  nlinarith

/-- **Summed bound.** If `|eᵢ| ≤ 3ε`, then `½ ∑ min{ζ(aᵢ+eᵢ),1} ≥ ¼ ∑ min{ζ(aᵢ),1} - (9/16) m ε²`, `m` the number of terms. -/
theorem sum_min_zeta_ge {ι : Type*} (s : Finset ι) (a e : ι → ℝ) (ε : ℝ) (he : ∀ i ∈ s, |e i| ≤ 3 * ε) :
    (1 / 4) * ∑ i ∈ s, min (zeta (a i)) 1 - (9 / 16) * s.card * ε ^ 2 ≤
      (1 / 2) * ∑ i ∈ s, min (zeta (a i + e i)) 1 := by
  have hterm : ∀ i ∈ s, (1 / 2) * min (zeta (a i)) 1 - (9 / 8) * ε ^ 2 ≤ min (zeta (a i + e i)) 1 := by
    intro i hi
    have h1 := min_zeta_add_ge (a i) (e i)
    have h2 := zeta_le_sq (e i)
    have h3 : (e i) ^ 2 ≤ 9 * ε ^ 2 := by
      have := he i hi
      have : |e i| ^ 2 ≤ (3 * ε) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at this; nlinarith
    linarith
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hs
  nlinarith

end GaussianLean
