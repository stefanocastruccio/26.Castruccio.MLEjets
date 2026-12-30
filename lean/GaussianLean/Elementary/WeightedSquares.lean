import Mathlib

/-!
# Elementary inequalities

Scalar inequalities used repeatedly in lower bounds for Fisher information and Kullback–Leibler divergences.
-/

namespace GaussianLean

/-- Weighted square inequality: `(x + y)² ≥ (1 - η) x² - y² / η` for `η > 0`.
Used to separate a main term `x` from an error term `y` in trace lower bounds. -/
theorem sq_add_ge (x y η : ℝ) (hη : 0 < η) :
    (1 - η) * x ^ 2 - y ^ 2 / η ≤ (x + y) ^ 2 := by
  have key : η * ((x + y) ^ 2 - ((1 - η) * x ^ 2 - y ^ 2 / η)) = (η * x + y) ^ 2 + η * y ^ 2 := by
    field_simp
    ring
  have hpos : 0 ≤ (η * x + y) ^ 2 + η * y ^ 2 := by positivity
  have : 0 ≤ (x + y) ^ 2 - ((1 - η) * x ^ 2 - y ^ 2 / η) := by
    by_contra h
    have := mul_neg_of_pos_of_neg hη (not_le.mp h)
    linarith
  linarith

end GaussianLean
