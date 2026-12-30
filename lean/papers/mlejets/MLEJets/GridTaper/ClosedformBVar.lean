import MLEJets.GridTaper.ClosedformB
import MLEJets.GridTaper.ClosedformSmall

/-!
# `cor:closedform`(b) with the companion CLT variance as denominator

In `thm_grid_a_J_full` (Theorem 5(a) of the companion) with `J = 0`, `√D_N (μ̂ - μ) ⇒ N(0, μ₀²κ_χ G_c⁻¹)`, so the
variance of `μ̂₀` is `μ₀²κ_χ (G_c⁻¹)₀₀ / gramDiag₀₀`. With `a₀ ≡ 1` on `𝒦_N`, `gramDiag₀₀ = #𝒦_N`
(`gramDiag_eq_card`), and with `γ₀ = d/2`, `(G_c⁻¹)₀₀ = 1` (`gridGc_inv_apply_self`). Hence this variance is the
literal `μ₀²κ_χ/#𝒦_N` of `closedform_b_limit`, and `closedform_b_limit_var` restates that limit with the companion
variance as denominator.

No `sorry`, no `axiom`.
-/

open MeasureTheory Set Metric Filter Topology GaussianLean
open scoped Real

namespace MLEJets.ClosedformBVar

/-- `gramDiag₀₀ = #K` when the `j`-th regressor is identically `1` on `K`. -/
theorem gramDiag_eq_card {ι : Type*} {p : ℕ} (K : Finset ι) (a : ι → Fin p → ℝ) (j : Fin p)
    (ha : ∀ k ∈ K, a k j = 1) : gramDiag K a j = (K.card : ℝ) := by
  unfold gramDiag
  rw [Finset.sum_congr rfl fun k hk => by rw [ha k hk, one_pow], Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The companion's variance for `μ̂₀`, `μ₀²κ_χ (G_c⁻¹)₀₀ / gramDiag₀₀`, equals `μ₀²κ_χ/#𝒦` (`J = 0`, `a₀ ≡ 1`,
`γ₀ = d/2`, `G_c` invertible). -/
theorem companion_var_eq {d : ℕ} (e : Fin 1 → Freq d → ℝ) (β : ℝ) (γ : Fin 1 → ℝ) (c μ0 κ : ℝ)
    (hγ : γ 0 = d / 2) (hinv : IsUnit (Microergodic.gridGc e β γ c).det)
    {ι : Type*} (K : Finset ι) (a : ι → Fin 1 → ℝ) (ha : ∀ k ∈ K, a k 0 = 1) :
    μ0 ^ 2 * κ * (Microergodic.gridGc e β γ c)⁻¹ 0 0 / gramDiag K a 0 = μ0 ^ 2 * κ / (K.card : ℝ) := by
  rw [MLEJets.ClosedformSmall.gridGc_inv_apply_self e β γ c hγ hinv, gramDiag_eq_card K a 0 ha, mul_one]

/-- **`cor:closedform`(b), companion-variance form**: `(2μ₀²h^d/|D|) / (μ₀²κ_χ(G_c⁻¹)₀₀/gramDiag₀₀(𝒦_N))
→ eff_tap · |B₁|(cπ)^d/(2π)^d`, for `J = 0`, `γ₀ = d/2`, `a₀ ≡ 1` on `𝒦_N`. -/
theorem closedform_b_limit_var {d : ℕ} (hd : 0 < d) {L K₀ c μ0 : ℝ} (hL : 0 < L) (hK : 0 < K₀) (hc : 0 < c)
    (hμ : μ0 ≠ 0) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (χ : Freq d → ℝ) (D : Set (Freq d)) (hD0 : 0 < volume.real D)
    (h2 : 0 < ∫ x, χ x ^ 2) (h4 : 0 < ∫ x, χ x ^ 4)
    (e : Fin 1 → Freq d → ℝ) (β : ℝ) (γ : Fin 1 → ℝ) (hγ : γ 0 = d / 2)
    (hinv : IsUnit (Microergodic.gridGc e β γ c).det)
    (a : ℕ → (Fin d → ℤ) → Fin 1 → ℝ)
    (ha : ∀ n, ∀ k ∈ Microergodic.freqSet d L K₀ (c * π / h n), a n k 0 = 1) :
    Tendsto (fun n => (2 * μ0 ^ 2 * h n ^ d / volume.real D) /
        (μ0 ^ 2 * Microergodic.kappaChi χ L * (Microergodic.gridGc e β γ c)⁻¹ 0 0 /
          gramDiag (Microergodic.freqSet d L K₀ (c * π / h n)) (a n) 0)) atTop
      (𝓝 (TaperEff.effTap volume χ D * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (c * π) ^ d) /
        (2 * π) ^ d)) := by
  refine (MLEJets.BallCount.closedform_b_limit hd hL hK hc hμ hh hh0 χ D hD0 h2 h4).congr fun n => ?_
  rw [companion_var_eq e β γ c μ0 _ hγ hinv _ (a n) (ha n)]

end MLEJets.ClosedformBVar
