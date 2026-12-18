import Mathlib

/-!
# Explicit constants of `cor:boundsS` and the unknown-smoothness envelope system (part 3)
-/

namespace GaussianLean

open Real Matrix

/-- The limit matrix of `thm:gammaS`(b) for `d = 4` (coordinates `τᶜ, a, β`). -/
def gamma4 (ρ₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, ρ₀; 0, 1, 0; ρ₀, 0, 1]

/-- Its inverse, for `|ρ₀| < 1`. -/
noncomputable def gamma4Inv (ρ₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / (1 - ρ₀ ^ 2), 0, -ρ₀ / (1 - ρ₀ ^ 2); 0, 1, 0; -ρ₀ / (1 - ρ₀ ^ 2), 0, 1 / (1 - ρ₀ ^ 2)]

/-- **`cor:boundsS`(a)**: for `|ρ₀| < 1`, `Γ⁻¹` is the matrix above, so the efficiency bound of the range coordinate `a`
(normalized) is `(Γ⁻¹)_{aa} = 1`: unknown smoothness costs nothing for `α²` in `d = 4`, and the bound in raw units is
`Δ_aa² = 1/J_aa`. -/
theorem gamma4_inv {ρ₀ : ℝ} (h : |ρ₀| < 1) :
    (gamma4 ρ₀)⁻¹ = gamma4Inv ρ₀ ∧ (gamma4 ρ₀)⁻¹ 1 1 = 1 := by
  have hρ : ρ₀ ^ 2 < 1 := by
    have := sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2; simpa using this
  have hne : 1 - ρ₀ ^ 2 ≠ 0 := by linarith
  have hinv : (gamma4 ρ₀)⁻¹ = gamma4Inv ρ₀ := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gamma4, gamma4Inv, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp <;> ring
  exact ⟨hinv, by rw [hinv]; simp [gamma4Inv]⟩

/-- `det Γ = 1 - ρ₀²` for `Γ` of `thm:gammaS`(b), `d = 4`. -/
theorem gamma4_det (ρ₀ : ℝ) : (gamma4 ρ₀).det = 1 - ρ₀ ^ 2 := by
  simp [gamma4, Matrix.det_fin_three]; ring

/-- **`cor:boundsS`(a), constants**: with `J_aa = |D| β₀² log(1/h)/(16π²)` the bound is
`1/J_aa = 16π²/(|D| β₀² log(1/h))`; an estimator with variance `16π²/(|D|β₀² eff log(1/h))` has efficiency `eff`. -/
theorem boundsS_matern {D β₀ L eff : ℝ} (hD : 0 < D) (hβ : β₀ ≠ 0) (hL : 0 < L) (heff : 0 < eff) :
    (D * β₀ ^ 2 * L / (16 * π ^ 2))⁻¹ = 16 * π ^ 2 / (D * β₀ ^ 2 * L) ∧
    (16 * π ^ 2 / (D * β₀ ^ 2 * L)) / (16 * π ^ 2 / (D * β₀ ^ 2 * eff * L)) = eff := by
  have hπ : π ≠ 0 := pi_ne_zero
  have hβ2 : β₀ ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  constructor
  · rw [inv_div]
  · field_simp

/-- **`cor:boundsS`(b), raw coordinates**: with `τᶜ = τ - 2(β - β₀) log(1/h)`,
`τ̂ - τ₀ = (τ̂ᶜ - τᶜ₀) + 2(β̂ - β₀) log(1/h)`; and with `n = h^{-d}`, `h^{d/2} log(1/h) = n^{-1/2} (log n)/d`. -/
theorem boundsS_raw (τ τ₀ β β₀ L : ℝ) :
    τ - τ₀ = ((τ - 2 * (β - β₀) * L) - (τ₀ - 2 * (β₀ - β₀) * L)) + 2 * (β - β₀) * L := by ring

theorem boundsS_order {h : ℝ} (hh : 0 < h) {d : ℕ} (hd : 0 < d) :
    h ^ ((d : ℝ) / 2) * log (1 / h) = (h ^ (-(d : ℝ))) ^ (-(1 / 2 : ℝ)) * (log (h ^ (-(d : ℝ))) / d) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← rpow_mul hh.le, log_rpow hh, one_div, log_inv]
  congr 1
  · ring_nf
  · field_simp

/-- **Envelope system, `τᶜ`** (part 3, proof of `thm:infoS`): `Δ²_ττ = 2(2π)^d/(|D| |C_h|)` with `|C_h| = (2π/h)^d` equals
`2h^d/|D|`. -/
theorem delta_tau_sq {D h : ℝ} (hD : 0 < D) (hh : 0 < h) (d : ℕ) :
    2 * (2 * π) ^ d / (D * (2 * π / h) ^ d) = 2 * h ^ d / D := by
  have : (2 * π) ≠ 0 := by positivity
  rw [div_pow]; field_simp

end GaussianLean
