import Mathlib

/-!
# Power weights at nearby points

For `‖ω − k‖ ≤ ‖k‖/2` the points `ω` and `k` have comparable `1 + |·|`, so
`(1+|ω|)^{-γ}` and `(1+|k|)^{-γ}` agree up to `2^G` for `0 ≤ γ ≤ G` (`rpow_neg_near`).
-/

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E]

lemma one_add_norm_near {ω k : E} (h : ‖ω - k‖ ≤ ‖k‖ / 2) :
    1 + ‖k‖ ≤ 2 * (1 + ‖ω‖) ∧ 1 + ‖ω‖ ≤ 2 * (1 + ‖k‖) := by
  have h1 : ‖k‖ ≤ ‖ω‖ + ‖ω - k‖ := by
    have := norm_sub_le ω (ω - k); simpa [sub_sub_cancel] using this
  have h2 : ‖ω‖ ≤ ‖k‖ + ‖ω - k‖ := by
    have := norm_add_le k (ω - k); simpa using this
  constructor <;> nlinarith [norm_nonneg ω, norm_nonneg k]

/-- **Power weights at nearby points**: `‖ω − k‖ ≤ ‖k‖/2`, `0 ≤ γ ≤ G` give
`(1+|ω|)^{-γ} ≤ 2^G(1+|k|)^{-γ}` and `(1+|k|)^{-γ} ≤ 2^G(1+|ω|)^{-γ}`. -/
lemma rpow_neg_near {ω k : E} (h : ‖ω - k‖ ≤ ‖k‖ / 2) {γ G : ℝ} (hγ : 0 ≤ γ) (hG : γ ≤ G) :
    (1 + ‖ω‖) ^ (-γ) ≤ 2 ^ G * (1 + ‖k‖) ^ (-γ) ∧ (1 + ‖k‖) ^ (-γ) ≤ 2 ^ G * (1 + ‖ω‖) ^ (-γ) := by
  obtain ⟨h1, h2⟩ := one_add_norm_near h
  have key : ∀ a b : ℝ, 0 < a → 0 < b → b ≤ 2 * a → a ^ (-γ) ≤ 2 ^ G * b ^ (-γ) := by
    intro a b ha hb hab
    have e1 : a ^ (-γ) ≤ (b / 2) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have e2 : (b / 2) ^ (-γ) = 2 ^ γ * b ^ (-γ) := by
      rw [Real.div_rpow hb.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      field_simp
    have e3 : (2 : ℝ) ^ γ ≤ 2 ^ G := Real.rpow_le_rpow_of_exponent_le (by norm_num) hG
    rw [e2] at e1
    exact e1.trans (mul_le_mul_of_nonneg_right e3 (by positivity))
  exact ⟨key _ _ (by positivity) (by positivity) h1, key _ _ (by positivity) (by positivity) h2⟩

end GaussianLean
