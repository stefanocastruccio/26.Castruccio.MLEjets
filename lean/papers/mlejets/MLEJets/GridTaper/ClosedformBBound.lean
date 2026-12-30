import MLEJets.GridTaper.ClosedformBVar
import MLEJets.Skeleton.Part3

/-!
# `cor:closedform`(b): the bound `2μ₀²h^d/|D|` derived from the Whittle information

In the `τ = log μ₀` coordinate the score is `s_τ ≡ 1`, so the Whittle information on the cell `C_h`,
`|C_h| = (2π/h)^d`, is `J_{h,ττ} = |D|/(2(2π)^d) · (2π/h)^d = |D|/(2h^d)` (`P3_Jtau`). The delta step
`τ → μ₀ = e^τ` multiplies the variance bound by `μ₀²`, giving `μ₀² J_{h,ττ}⁻¹ = 2μ₀²h^d/|D|`.
`closedform_b_limit_info` restates `closedform_b_limit_var` with that information bound as numerator.

No `sorry`, no `axiom`.
-/

open MeasureTheory Set Metric Filter Topology GaussianLean
open scoped Real

namespace MLEJets.ClosedformBBound

/-- Whittle information of `τ = log μ₀` on the cell `C_h` (score `s_τ ≡ 1`, `∫_{C_h} s_τ² = (2π/h)^d`). -/
noncomputable def jTauTau (Dv h : ℝ) (d : ℕ) : ℝ :=
  Dv / (2 * (2 * π) ^ d) * (2 * π / h) ^ d

/-- Delta step `τ → μ₀`: `μ₀² · J_{h,ττ}⁻¹ = 2μ₀²h^d/|D|`. -/
theorem mu0_bound_eq (Dv h μ0 : ℝ) (d : ℕ) (hD : 0 < Dv) (hh : 0 < h) :
    μ0 ^ 2 * (jTauTau Dv h d)⁻¹ = 2 * μ0 ^ 2 * h ^ d / Dv := by
  unfold jTauTau
  rw [(Skeleton.P3_Jtau Dv h d hD hh).1]
  have : 0 < h ^ d := pow_pos hh d
  field_simp

/-- **`cor:closedform`(b), information-bound form**: `(μ₀² J_{h,ττ}⁻¹) / (μ₀²κ_χ(G_c⁻¹)₀₀/gramDiag₀₀(𝒦_N))
→ eff_tap · |B₁|(cπ)^d/(2π)^d`. -/
theorem closedform_b_limit_info {d : ℕ} (hd : 0 < d) {L K₀ c μ0 : ℝ} (hL : 0 < L) (hK : 0 < K₀) (hc : 0 < c)
    (hμ : μ0 ≠ 0) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (χ : Freq d → ℝ) (D : Set (Freq d)) (hD0 : 0 < volume.real D)
    (h2 : 0 < ∫ x, χ x ^ 2) (h4 : 0 < ∫ x, χ x ^ 4)
    (e : Fin 1 → Freq d → ℝ) (β : ℝ) (γ : Fin 1 → ℝ) (hγ : γ 0 = d / 2)
    (hinv : IsUnit (Microergodic.gridGc e β γ c).det)
    (a : ℕ → (Fin d → ℤ) → Fin 1 → ℝ)
    (ha : ∀ n, ∀ k ∈ Microergodic.freqSet d L K₀ (c * π / h n), a n k 0 = 1) :
    Tendsto (fun n => (μ0 ^ 2 * (jTauTau (volume.real D) (h n) d)⁻¹) /
        (μ0 ^ 2 * Microergodic.kappaChi χ L * (Microergodic.gridGc e β γ c)⁻¹ 0 0 /
          gramDiag (Microergodic.freqSet d L K₀ (c * π / h n)) (a n) 0)) atTop
      (𝓝 (TaperEff.effTap volume χ D * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (c * π) ^ d) /
        (2 * π) ^ d)) := by
  refine (MLEJets.ClosedformBVar.closedform_b_limit_var hd hL hK hc hμ hh hh0 χ D hD0 h2 h4 e β γ hγ hinv a
    ha).congr fun n => ?_
  rw [mu0_bound_eq _ _ _ _ hD0 (hh n)]

end MLEJets.ClosedformBBound
