import GaussianLean.Traces.HSTestVectors
import GaussianLean.Traces.Projections

/-!
# Hilbert–Schmidt bounds for a perturbed compression (truncation step)

* `trace_sq_add_ge_half`: for symmetric `X`, `Y`, `tr((X+Y)²) ≥ ½ tr(X²) - tr(Y²)`
  (`‖X+Y‖²_HS ≥ ½‖X‖²_HS - ‖Y‖²_HS`).
* `trace_compress_sq_le`: `tr((ΠGΠ)²) ≤ tr(ΠG²Π)` for an orthogonal projection `Π` and symmetric `G`
  (`‖ΠGΠ‖_HS ≤ ‖GΠ‖_HS`).
* `trace_compress_add_sq_ge`: the combination, `tr((Π(R+G)Π)²) ≥ ½ tr((ΠRΠ)²) - tr(ΠG²Π)` (the truncation step of
  `prop:kl-ID`(b) of the MLE-jets paper, in matrix form).

No `sorry`, no `axiom`.
-/

namespace GaussianLean

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `tr((X+Y)²) ≥ ½ tr(X²) - tr(Y²)` for symmetric `X`, `Y`. -/
theorem trace_sq_add_ge_half (X Y : Matrix ι ι ℝ) (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (1 / 2) * (X * X).trace - (Y * Y).trace ≤ ((X + Y) * (X + Y)).trace := by
  have hcs := GaussianLean.R1.trace_mul_sq_le_gen X Y hX hY
  have ha : 0 ≤ (X * X).trace := by
    have := trace_transpose_mul_self_nonneg X; rwa [hX] at this
  have hb : 0 ≤ (Y * Y).trace := by
    have := trace_transpose_mul_self_nonneg Y; rwa [hY] at this
  have hYX : (Y * X).trace = (X * Y).trace := trace_mul_comm Y X
  have e : ((X + Y) * (X + Y)).trace = (X * X).trace + 2 * (X * Y).trace + (Y * Y).trace := by
    rw [add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, hYX]; ring
  rw [e]
  set a := (X * X).trace
  set b := (Y * Y).trace
  set t := (X * Y).trace
  -- `|t| ≤ a/4 + b` from `t² ≤ ab ≤ (a/4 + b)²`
  have hab : a * b ≤ (a / 4 + b) ^ 2 := by nlinarith [sq_nonneg (a / 4 - b)]
  have ht : -(a / 4 + b) ≤ t := by
    by_contra h
    push Not at h
    have h1 : (a / 4 + b) ^ 2 < t ^ 2 := by nlinarith
    linarith
  linarith

/-- `tr((ΠGΠ)²) ≤ tr(ΠG²Π)` for an orthogonal projection `Π` and symmetric `G`. -/
theorem trace_compress_sq_le (P G : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (hG : Gᵀ = G) :
    (P * G * P * (P * G * P)).trace ≤ (P * (G * G) * P).trace := by
  rw [GaussianLean.R1.trace_compress_sq P G hP]
  refine (trace_proj_mul_le P G hP hPt hG).trans (le_of_eq ?_)
  rw [Matrix.trace_mul_comm (P * (G * G)) P, ← Matrix.mul_assoc, hP, Matrix.mul_assoc]

/-- **Truncation step** (`prop:kl-ID`(b), matrix form): for an orthogonal projection `Π` and symmetric `R`, `G`,
`tr((Π(R+G)Π)²) ≥ ½ tr((ΠRΠ)²) - tr(ΠG²Π)`. -/
theorem trace_compress_add_sq_ge (P R G : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (hR : Rᵀ = R)
    (hG : Gᵀ = G) :
    (1 / 2) * (P * R * P * (P * R * P)).trace - (P * (G * G) * P).trace ≤
      (P * (R + G) * P * (P * (R + G) * P)).trace := by
  have hsym : ∀ S : Matrix ι ι ℝ, Sᵀ = S → (P * S * P)ᵀ = P * S * P := fun S hS => by
    simp [Matrix.transpose_mul, hPt, hS, Matrix.mul_assoc]
  have e : P * (R + G) * P = P * R * P + P * G * P := by rw [mul_add, add_mul]
  rw [e]
  have h1 := trace_sq_add_ge_half (P * R * P) (P * G * P) (hsym R hR) (hsym G hG)
  have h2 := trace_compress_sq_le P G hP hPt hG
  linarith

end GaussianLean
