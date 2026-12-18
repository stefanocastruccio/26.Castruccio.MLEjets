import GaussianLean.Elementary.ExpLogBounds

/-!
# Brackets for the far region (`lem:far-brackets`, `lem:nlbrackets`): pointwise inequalities and constants

All statements are the scalar/pointwise steps of the proofs, with the constants of the paper.

The general scalar steps (`bracket_of_abs_log_sub_le`, `abs_sub_le_of_partial_bound`, `exp_mul_one_add_log`,
`one_add_rpow_sub_one_le`, `tsum_le_of_weighted`, `exp_sub_exp_half_ge`) are in `GaussianLean.Elementary.ExpLogBounds`.
-/

namespace GaussianLean

open Real

/-- The brackets shift the smoothness by `∓C₄ρ/2` (`lem:far-brackets`(i)): if `f ≤ C(1+r)^{-2β}` then
`f · exp{a(1+log(1+r))} ≤ C e^a (1+r)^{-2(β - a/2)}`, and if `f ≥ c(1+r)^{-2β}` then
`f · exp{-a(1+log(1+r))} ≥ c e^{-a} (1+r)^{-2(β + a/2)}`. -/
theorem bracket_smoothness_shift {f C c β a r : ℝ} (hr : 0 ≤ r) :
    (f ≤ C * (1 + r) ^ (-2 * β) → f * exp (a * (1 + log (1 + r))) ≤ C * exp a * (1 + r) ^ (-2 * (β - a / 2))) ∧
    (c * (1 + r) ^ (-2 * β) ≤ f →
      c * exp (-a) * (1 + r) ^ (-2 * (β + a / 2)) ≤ f * exp (-a * (1 + log (1 + r)))) := by
  have h1r : 0 < 1 + r := by linarith
  constructor
  · intro hf
    rw [exp_mul_one_add_log a r hr]
    calc f * (exp a * (1 + r) ^ a) ≤ C * (1 + r) ^ (-2 * β) * (exp a * (1 + r) ^ a) := by
          gcongr
      _ = C * exp a * (1 + r) ^ (-2 * (β - a / 2)) := by
          rw [show -2 * (β - a / 2) = -2 * β + a by ring, rpow_add h1r]; ring
  · intro hf
    rw [exp_mul_one_add_log (-a) r hr]
    calc c * exp (-a) * (1 + r) ^ (-2 * (β + a / 2)) = c * (1 + r) ^ (-2 * β) * (exp (-a) * (1 + r) ^ (-a)) := by
          rw [show -2 * (β + a / 2) = -2 * β + -a by ring, rpow_add h1r]; ring
      _ ≤ f * (exp (-a) * (1 + r) ^ (-a)) := by gcongr

/-- **Bracket ratio** (`lem:far-brackets`(ii),(iii)): `f⁺/f⁻ = exp{2a(1+log(1+r))} = e^{2a}(1+r)^{2a}`; on grids, if
`1 + |ω_j| ≤ K(1+|j|)` then `f⁺(ω_j) ≤ e^{2a} K^{2a} (1+|j|)^{2a} f⁻(ω_j)` (`a = C₄ρ ≥ 0`). -/
theorem bracket_ratio_grid {f a r K J : ℝ} (hf : 0 ≤ f) (ha : 0 ≤ a) (hr : 0 ≤ r) (hJ : 0 ≤ J)
    (hrK : 1 + r ≤ K * (1 + J)) :
    f * exp (a * (1 + log (1 + r))) ≤
      exp (2 * a) * K ^ (2 * a) * (1 + J) ^ (2 * a) * (f * exp (-a * (1 + log (1 + r)))) := by
  have h1r : 0 < 1 + r := by linarith
  have hK : 0 ≤ K := by
    by_contra h; push Not at h; nlinarith
  set X := 1 + log (1 + r)
  have e : f * exp (a * X) = exp (2 * a) * (1 + r) ^ (2 * a) * (f * exp (-a * X)) := by
    rw [← exp_mul_one_add_log (2 * a) r hr, show exp (a * X) = exp (2 * a * X) * exp (-a * X) by
      rw [← exp_add]; ring_nf]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hf (exp_pos _).le)
  rw [mul_assoc (exp (2 * a))]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  calc (1 + r) ^ (2 * a) ≤ (K * (1 + J)) ^ (2 * a) := rpow_le_rpow h1r.le hrK (by linarith)
    _ = K ^ (2 * a) * (1 + J) ^ (2 * a) := mul_rpow hK (by linarith)

/-- **Constant check for `lem:far-brackets`(iii)**: with `A = n^{C₂}` and `δ = C'ρ log n`, the bracket ratio on
`|ω| ≤ A` is at most `e^{δ/2}` as soon as `C' ≥ 8 C₄ (C₂ + 1)`; this holds for every `n ≥ 3`:
`2 C₄ ρ (1 + log(1 + n^{C₂})) ≤ C' ρ log n / 2`. -/
theorem far_brackets_iii_constant {n C₂ C₄ C' ρ : ℝ} (hn : 3 ≤ n) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄) (hρ : 0 ≤ ρ)
    (hC' : 8 * C₄ * (C₂ + 1) ≤ C') :
    2 * C₄ * ρ * (1 + log (1 + n ^ C₂)) ≤ C' * ρ * log n / 2 := by
  have hn0 : 0 < n := by linarith
  have h1 : 1 ≤ n ^ C₂ := one_le_rpow (by linarith) hC₂
  have hlog3 : 1 < log n := by
    have : log 3 ≤ log n := log_le_log (by norm_num) hn
    have h3 : 1 < log 3 := by
      rw [lt_log_iff_exp_lt (by norm_num)]
      have := exp_one_lt_d9; norm_num at this ⊢; linarith
    linarith
  have hl : log (1 + n ^ C₂) ≤ log 2 + C₂ * log n := by
    calc log (1 + n ^ C₂) ≤ log (2 * n ^ C₂) := log_le_log (by linarith) (by linarith)
      _ = log 2 + C₂ * log n := by rw [log_mul (by norm_num) (by linarith), log_rpow hn0]
  have hl2 := log_two_lt_d9
  have key : 1 + log (1 + n ^ C₂) ≤ 2 * (C₂ + 1) * log n := by nlinarith
  have hC4ρ : 0 ≤ C₄ * ρ := mul_nonneg hC₄ hρ
  calc 2 * C₄ * ρ * (1 + log (1 + n ^ C₂)) ≤ 2 * C₄ * ρ * (2 * (C₂ + 1) * log n) := by
        have := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ 2 * (C₄ * ρ)); nlinarith
    _ = 8 * C₄ * (C₂ + 1) * ρ * log n / 2 := by ring
    _ ≤ C' * ρ * log n / 2 := by
        have : 0 ≤ ρ * log n := mul_nonneg hρ (by linarith)
        nlinarith

/-- **Noise brackets** (`lem:nlbrackets`): with `s²_± = σ² ± ρ`, `0 ≤ ρ ≤ σ²` and `0 ≤ δ ≤ 1`,
`e^δ s²_- - s²_+ ≥ δσ² - 3ρ`, and this is `≥ δσ²/2` when `6ρ ≤ δσ²`. The paper uses `δ ≤ 1` and `s²_- ≥ 0`
(`ρ ≤ σ²`) implicitly; both hold for large `n` (`δ = C'ρ log n` with `ρ` small). -/
theorem noise_bracket {σ2 ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ ≤ σ2) (hδ1 : δ ≤ 1) :
    δ * σ2 - 3 * ρ ≤ exp δ * (σ2 - ρ) - (σ2 + ρ) ∧
    (6 * ρ ≤ δ * σ2 → δ * σ2 / 2 ≤ exp δ * (σ2 - ρ) - (σ2 + ρ)) := by
  have h1 := add_one_le_exp δ
  have h2 : (δ + 1) * (σ2 - ρ) ≤ exp δ * (σ2 - ρ) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h3 : δ * σ2 - 3 * ρ ≤ exp δ * (σ2 - ρ) - (σ2 + ρ) := by nlinarith
  exact ⟨h3, fun h => by linarith⟩

end GaussianLean
