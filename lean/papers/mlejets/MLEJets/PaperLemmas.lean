import GaussianLean.Traces.HSTestVectors
import GaussianLean.Elementary.WeightedSquares

/-!
# Compositions that give lemmas of the paper directly

* `kl_combination`: `lem:kl-main`(d), the combination of the signal and noise bounds with explicit constants.

`tv_generic_c` (`lem:tv-generic`(c)), `kl_split` and `kl_split_lower` (`lem:kl-main`(e)) are general and now live in
`GaussianLean.Traces.HSTestVectors` (same names).
-/

namespace GaussianLean

/-- `lem:kl-main`(d): combining the signal bound (b) and the noise bound (c). With `δ = min{1/4, c₁/(2C₂)}`, `N ≤ δn/2`,
`C₁N' ≤ n/32`: `T ≥ (c₁/4) Q + n r²/32 - (C₁/2 + c₁/4)`. -/
theorem kl_combination (T Q I n N N' r c₁ C₁ C₂ : ℝ) (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hQ : 0 ≤ Q) (hn : 0 ≤ n)
    (hb : c₁ * Q - C₁ * N' * r ^ 2 - C₁ ≤ T)
    (hc : ∀ δ, 0 < δ → δ ≤ 1 / 4 → (1 / 4) * r ^ 2 * (n - N / δ) - δ * I ≤ T)
    (hI : I ≤ C₂ * (Q + 1)) (hI0 : 0 ≤ I)
    (hN : N ≤ min (1 / 4) (c₁ / (2 * C₂)) * n / 2) (hN' : C₁ * N' ≤ n / 32) :
    (c₁ / 4) * Q + n * r ^ 2 / 32 - (C₁ / 2 + c₁ / 4) ≤ T := by
  set δ := min (1 / 4) (c₁ / (2 * C₂))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ2 : δ ≤ c₁ / (2 * C₂) := min_le_right _ _
  have h1 := hc δ hδ0 hδ1
  have hNd : N / δ ≤ n / 2 := by rw [div_le_iff₀ hδ0]; linarith
  have hδC : δ * C₂ ≤ c₁ / 2 := by
    have := mul_le_mul_of_nonneg_right hδ2 hC₂.le
    rwa [div_mul_eq_mul_div, mul_div_assoc, div_mul_cancel_right₀ hC₂.ne' 2] at this
  have h2 : n * r ^ 2 / 8 - (c₁ / 2) * (Q + 1) ≤ T := by
    have a : (1 / 4) * r ^ 2 * (n / 2) ≤ (1 / 4) * r ^ 2 * (n - N / δ) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have b : δ * I ≤ (c₁ / 2) * (Q + 1) := by
      calc δ * I ≤ δ * (C₂ * (Q + 1)) := mul_le_mul_of_nonneg_left hI hδ0.le
        _ = (δ * C₂) * (Q + 1) := by ring
        _ ≤ (c₁ / 2) * (Q + 1) := mul_le_mul_of_nonneg_right hδC (by linarith)
    nlinarith
  have hr : 0 ≤ r ^ 2 := sq_nonneg r
  have h3 : C₁ * N' * r ^ 2 ≤ n / 32 * r ^ 2 := mul_le_mul_of_nonneg_right hN' hr
  nlinarith

end GaussianLean
