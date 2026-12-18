import Mathlib

/-!
# Scalar order bounds (moved from the MLE-jets paper folder, round 17b)

General scalar and finite-sum steps that mention no paper object; declaration names and namespaces are kept from
their original paper modules so that downstream code is unchanged.

* `GaussianLean.R1.id1_floor`: lowering a bound `κX - C ≤ T` to `κ₀Y - C ≤ T` (`κ ≥ κ₀ ≥ 0`, `X ≥ Y`, `T, C ≥ 0`).
* `GaussianLean.R1.nlkl_orders`: `min(c, c_r²c)|u|² ≤ ∑_{a≠e}(Δ_a u_a)² m_a + n r²` from `c ≤ Δ_a² m_a` (`a ≠ e`),
  `c ≤ Δ_e² n`, `c_r|Δ_e u_e| ≤ |r|` (on `EuclideanSpace ℝ (Fin q)`).
* `GaussianLean.noise_eigen_gap`: for `λ_k ≥ 0`, `s > 0`,
  `n/s² - ∑ 1/(λ_k+s)² = ∑ λ_k(λ_k+2s)/{s²(λ_k+s)²} ∈ [0, (2/s²)∑ λ_k/(λ_k+s)]` (the scalar core of
  `GaussianLean.noise_trace_gap`).
* `MLEJets.PcLower.sq_sum_abs_mul_le`: Cauchy–Schwarz `(∑_a |v_a| x_a)² ≤ q ∑_a v_a² x_a²`.

All class 1.
-/

namespace GaussianLean.R1

/-- Lowering (ID1) to a fixed `κ₀`: if `κ X - C ≤ T` with `κ ≥ κ₀ ≥ 0`, `X ≥ Y`, `T, C ≥ 0`, then `κ₀ Y - C ≤ T`. -/
lemma id1_floor {T κ κ₀ X Y C : ℝ} (hT : 0 ≤ T) (hκ : κ₀ ≤ κ) (hκ₀ : 0 ≤ κ₀) (hXY : Y ≤ X) (hC : 0 ≤ C)
    (h : κ * X - C ≤ T) : κ₀ * Y - C ≤ T := by
  rcases le_or_gt 0 Y with hY | hY
  · have h1 : κ₀ * Y ≤ κ * Y := mul_le_mul_of_nonneg_right hκ hY
    have h2 : κ * Y ≤ κ * X := mul_le_mul_of_nonneg_left hXY (hκ₀.trans hκ)
    linarith
  · have : κ₀ * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ₀ hY.le
    linarith

/-- **Orders of a jet/noise quadratic form** (`prop:nlkl` of the MLE-jets paper: `Δ_{aa}^{-2} ≍ ∫m_a²`,
`Δ_{εε}^{-2} ≍ n`, `|r_n| ≍ |σ_ε² - σ_{ε,0}²|`): with `Q = ∑_{a≠e}(Δ_a u_a)² m_a`, `c ≤ Δ_a² m_a` (`a ≠ e`),
`c ≤ Δ_e² n` and `c_r|Δ_e u_e| ≤ |r_n|`, `min(c, c_r²c)|u|² ≤ Q + n r_n²`. -/
lemma nlkl_orders {q : ℕ} (e : Fin q) (u : EuclideanSpace ℝ (Fin q)) (Δ menv : Fin q → ℝ) {n rn cΔ cr : ℝ}
    (hcr : 0 < cr)
    (hcΔ : 0 < cΔ) (hΔa : ∀ a, a ≠ e → cΔ ≤ Δ a ^ 2 * menv a) (hΔe : cΔ ≤ Δ e ^ 2 * n)
    (hrn : cr * |Δ e * u e| ≤ |rn|) :
    min cΔ (cr ^ 2 * cΔ) * ‖u‖ ^ 2 ≤ ∑ a ∈ Finset.univ.erase e, (Δ a * u a) ^ 2 * menv a + n * rn ^ 2 := by
  set m := min cΔ (cr ^ 2 * cΔ)
  have hm0 : 0 ≤ m := le_min hcΔ.le (by positivity)
  rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), mul_add, Finset.mul_sum]
  have hjet : ∑ a ∈ Finset.univ.erase e, m * ‖u a‖ ^ 2 ≤
      ∑ a ∈ Finset.univ.erase e, (Δ a * u a) ^ 2 * menv a := by
    refine Finset.sum_le_sum fun a ha => ?_
    have hae := Finset.ne_of_mem_erase ha
    rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_assoc, mul_comm (u a ^ 2), ← mul_assoc]
    have := hΔa a hae
    have h1 : m * u a ^ 2 ≤ cΔ * u a ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : cΔ * u a ^ 2 ≤ Δ a ^ 2 * menv a * u a ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith
  have hnoise : m * ‖u e‖ ^ 2 ≤ n * rn ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    have h1 : m * u e ^ 2 ≤ cr ^ 2 * cΔ * u e ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have h2 : (cr * |Δ e * u e|) ^ 2 ≤ rn ^ 2 := by
      rw [← sq_abs rn]; exact pow_le_pow_left₀ (by positivity) hrn 2
    have h3 : cr ^ 2 * (Δ e ^ 2 * u e ^ 2) ≤ rn ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow] at h2; exact h2
    have hn0 : 0 ≤ n := by
      by_contra hneg
      replace hneg := lt_of_not_ge hneg
      have : Δ e ^ 2 * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le
      linarith
    -- `cr²cΔ u_e² ≤ cr² Δ_e² n u_e² ≤ n rn²`
    have h4 : cr ^ 2 * cΔ * u e ^ 2 ≤ cr ^ 2 * (Δ e ^ 2 * n) * u e ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔe (by positivity)) (sq_nonneg _)
    have h5 : cr ^ 2 * (Δ e ^ 2 * n) * u e ^ 2 = n * (cr ^ 2 * (Δ e ^ 2 * u e ^ 2)) := by ring
    have h6 : n * (cr ^ 2 * (Δ e ^ 2 * u e ^ 2)) ≤ n * rn ^ 2 := mul_le_mul_of_nonneg_left h3 hn0
    linarith
  linarith

end GaussianLean.R1

namespace GaussianLean

/-- **Noise-variance information gap, eigenvalue form.** For `λ_k ≥ 0` and `s > 0`:
`n/s² - ∑ 1/(λ_k+s)² = ∑ λ_k(λ_k+2s)/{s²(λ_k+s)²} ∈ [0, (2/s²)∑ λ_k/(λ_k+s)]`. -/
theorem noise_eigen_gap {n : ℕ} (lam : Fin n → ℝ) (s : ℝ) (hs : 0 < s) (hl : ∀ k, 0 ≤ lam k) :
    (n : ℝ) / s ^ 2 - ∑ k, 1 / (lam k + s) ^ 2 = ∑ k, lam k * (lam k + 2 * s) / (s ^ 2 * (lam k + s) ^ 2) ∧
    0 ≤ (n : ℝ) / s ^ 2 - ∑ k, 1 / (lam k + s) ^ 2 ∧
    (n : ℝ) / s ^ 2 - ∑ k, 1 / (lam k + s) ^ 2 ≤ 2 / s ^ 2 * ∑ k, lam k / (lam k + s) := by
  have hterm : ∀ k, 1 / s ^ 2 - 1 / (lam k + s) ^ 2 = lam k * (lam k + 2 * s) / (s ^ 2 * (lam k + s) ^ 2) := by
    intro k; have := hl k; field_simp; ring
  have hsum : (n : ℝ) / s ^ 2 - ∑ k, 1 / (lam k + s) ^ 2 = ∑ k, (1 / s ^ 2 - 1 / (lam k + s) ^ 2) := by
    rw [Finset.sum_sub_distrib]; simp [div_eq_mul_inv]
  refine ⟨by rw [hsum]; exact Finset.sum_congr rfl fun k _ => hterm k, ?_, ?_⟩
  · rw [hsum]; refine Finset.sum_nonneg fun k _ => ?_
    rw [hterm]; have := hl k; positivity
  · rw [hsum, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
    rw [hterm]; have hk := hl k
    rw [div_le_iff₀ (by positivity)]
    have : 0 < lam k + s := by linarith
    field_simp
    nlinarith [mul_nonneg hk hk, mul_nonneg hk hs.le]

end GaussianLean

namespace MLEJets.PcLower

/-- Cauchy–Schwarz: `(∑_a |v_a| x_a)² ≤ q ∑_a v_a² x_a²`. -/
lemma sq_sum_abs_mul_le {q : ℕ} (v x : Fin q → ℝ) :
    (∑ a, |v a| * x a) ^ 2 ≤ q * ∑ a, v a ^ 2 * x a ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |v a| * x a)
  rw [Finset.card_univ, Fintype.card_fin] at this
  refine this.trans_eq ?_
  congr 1; exact Finset.sum_congr rfl fun a _ => by rw [mul_pow, sq_abs]

end MLEJets.PcLower
