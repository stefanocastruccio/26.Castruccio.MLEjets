import MLEJets.GridTaper.BallCount
import MLEJets.GridTaper.TaperEff

/-!
# `cor:closedform`(b): the frequency efficiency as a limit

Proof of `cor:closedform`(b) (`supp/part3.tex`, Section `sec:proofs-cor`): the bound for `μ₀` is `2μ₀²h^d/|D|`;
by Theorem 5(a) of the companion paper the spectral moment estimator has variance `μ₀²κ_χ/H_N`, `H_N = #𝒦_N` the
number of frequencies used (half the lattice points of `(2π/L)ℤ^d` with `K₀ ≤ |k| ≤ cπ/h`), and
`κ_χ = L^d/(|D|eff_tap)`. Then `bound/variance → eff_tap·|{|u| ≤ cπ}|/(2π)^d`.

`P3_closedform_leading` (Skeleton) did the algebra with `H_N` replaced by its first-order value; here the count
`H_N ∼ ½(L/2π)^d|B_{cπ}|h^{-d}` is proved (`card_freqSet_ratio`) and `κ_χ` is the companion's `kappaChi`
(`kappaChi_eq_effTap`).

No `sorry`, no `axiom`.
-/

open MeasureTheory Set Metric Filter Topology GaussianLean
open scoped Real

namespace MLEJets.BallCount

variable {d : ℕ}

/-- **`cor:closedform`(b)**: `(2μ₀²h^d/|D|) / (μ₀²κ_χ/#𝒦_N) → eff_tap · |B₁|(cπ)^d/(2π)^d`, with
`𝒦_N = {k ∈ Λ⁺ : K₀ ≤ |k| ≤ cπ/h_N}` and `κ_χ = kappaChi χ L` (`|B₁|(cπ)^d = |{|u| ≤ cπ}|`). -/
theorem closedform_b_limit (hd : 0 < d) {L K₀ c μ0 : ℝ} (hL : 0 < L) (hK : 0 < K₀) (hc : 0 < c) (hμ : μ0 ≠ 0)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (χ : Freq d → ℝ) (D : Set (Freq d)) (hD0 : 0 < volume.real D)
    (h2 : 0 < ∫ x, χ x ^ 2) (h4 : 0 < ∫ x, χ x ^ 4) :
    Tendsto (fun n => (2 * μ0 ^ 2 * h n ^ d / volume.real D) /
        (μ0 ^ 2 * Microergodic.kappaChi χ L / ((Microergodic.freqSet d L K₀ (c * π / h n)).card : ℝ))) atTop
      (𝓝 (TaperEff.effTap volume χ D * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (c * π) ^ d) /
        (2 * π) ^ d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV : 0 < V := by
    simp only [V, measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set e := TaperEff.effTap volume χ D
  have he : 0 < e := by
    simp only [e, TaperEff.effTap]; positivity
  have hT : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩
  have hR : Tendsto (fun n => c * π / h n) atTop atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp hT).const_mul_atTop (show 0 < c * π by positivity)
    exact this.congr fun n => by simp [div_eq_mul_inv]
  have hq := card_freqSet_ratio hd hL hK hR
  have := hq.const_mul (e * (V * (c * π) ^ d) / (2 * π) ^ d)
  rw [mul_one] at this
  refine this.congr fun n => ?_
  have hn := hh n
  rw [freqSet_micro_eq hL, TaperEff.kappaChi_eq_effTap χ L D hD0 h2 h4]
  set H : ℝ := ((freqSet d L K₀ (c * π / h n)).card : ℝ)
  have hp : (0 : ℝ) < 2 * π := by positivity
  rcases eq_or_ne H 0 with h0 | h0
  · rw [h0]; simp
  · rw [div_pow, div_pow]
    field_simp
    ring_nf
    have hV' : (volume.real (ball (0 : Freq d) 1)) ≠ 0 := hV.ne'
    field_simp
    exact mul_comm _ _

end MLEJets.BallCount
