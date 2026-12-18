import AsymptoticStats.VanTreesMinimax

/-!
# The van Trees steps of `gd-cor:minimax` (and of the minimax bound of `M-thm:part2`(a))

Paper `part1.tex`, Corollary `gd-cor:minimax` (lower bound for every design and every estimator): along the
submodel `θ_x = θ₀ + x e_j`, `|x| ≤ δ_n`, with the prior `π_n(x) = δ_n⁻¹ cos²(πx/(2δ_n))` of information
`π²/δ_n²`, the van Trees inequality (Gill–Levit 1995, `AsymptoticStats.vanTrees`) gives
`sup_{|x|≤δ_n} E_{θ_x}(θ̂_{j,n} - θ_{0j} - x)² ≥ {sup_{|x|≤δ_n} e_jᵀ I_{T_n}(θ_x) e_j + π²/δ_n²}⁻¹`; with
`δ_n = M (log n)^{-1/2}` and the information bound `sup_x e_jᵀ I(θ_x) e_j ≤ (1+ε) K log n + C_ε` (uniform over
designs, `K = |D| A(θ₀) |S^{d-1}| / (2d(2π)^d)`, from `gd-thm:bound` and `gd-cor:rates`(c)), the local minimax risk
satisfies `lim_M liminf_n log n · sup risk ≥ 1/K`.

The data of the `n`-th experiment are abstract: a measurable space `X n` with an s-finite dominating measure
`μ n`, the densities `q n x` of the submodel at `θ₀ + x e_j` with `x`-derivatives `q' n x`, and an estimator
`θhat n` of `θ_j`; the Fisher information of the submodel is `AsymptoticStats.fisherInfo (μ n) (q n) (q' n) x`
(`= e_jᵀ I_{T_n}(θ_x) e_j`), and the information bound is a hypothesis (it is the content of `gd-thm:bound`).

Main results:
* `SubmodelReg`, `vanTrees_submodel`, `minimax_lower_bound_fixedM`, `minimax_lower_bound`: the general steps, now in
  `AsymptoticStats.VanTreesMinimax`.
* `gd_cor_minimax`: the paper's statement with `rate_n = log n` and `K = |D| A(θ₀) |S^{d-1}| / (2d(2π)^d)`.
* `part2_minimax`: the minimax bound in the proof of `M-thm:part2`(a), `K = κ_J d/(2β)`.

`liminf ≥ L` is stated as `∀ c < L, ∀ᶠ n, ∃ x, |x| ≤ δ_n ∧ c < rate_n · risk_n(x)` (no boundedness needed), and
`lim_M ... ≥ L` as `∀ c < L, ∀ᶠ M, ∀ᶠ n, ...`. `Theorem gd-thm:lower` (an information lower bound) has no van
Trees step. All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.VanTreesUses

open MeasureTheory Set Filter Topology Real AsymptoticStats

/-- **Corollary `gd-cor:minimax`** (paper form, `rate_n = log n`): with
`K = |D| A(θ₀) |S^{d-1}| / (2d(2π)^d)` and the uniform information bound
`sup_{|x|≤ρ'} e_jᵀ I_{T_n}(θ_x) e_j ≤ (1+ε) K log n + C_ε` (the content of `gd-thm:bound` and
`gd-cor:rates`(c) uniformly on the submodel, with `A` continuous at `θ₀`),
`lim_M liminf_n log n · sup_{|θ-θ₀|≤M(log n)^{-1/2}} E_θ(θ̂_{j,n} - θ_j)² ≥ 2d(2π)^d / (|D| A(θ₀) |S^{d-1}|)`. -/
theorem gd_cor_minimax {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, SFinite (μ n)] {q q' : ∀ n, ℝ → X n → ℝ} {θhat : ∀ n, X n → ℝ}
    {θ0 ρ volD A areaS : ℝ} {d : ℕ} (hρ : 0 < ρ) (hvol : 0 < volD) (hA : 0 < A) (hS : 0 < areaS)
    (hd : 0 < d)
    (hreg : ∀ n, SubmodelReg (μ n) (q n) (q' n) (θhat n) θ0 ρ)
    (hinfo : ∀ ε > 0, ∃ C : ℝ, ∃ ρ' > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc (-ρ') ρ',
      fisherInfo (μ n) (q n) (q' n) x
        ≤ (1 + ε) * (volD * A * areaS / (2 * d * (2 * π) ^ d)) * Real.log n + C)
    {c : ℝ} (hc : c < 2 * d * (2 * π) ^ d / (volD * A * areaS)) :
    ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop, ∃ x ∈ Icc (-(M / √(Real.log n))) (M / √(Real.log n)),
      c < Real.log n * ∫ y, (θhat n y - θ0 - x) ^ 2 * q n x y ∂(μ n) := by
  have hK : 0 < volD * A * areaS / (2 * d * (2 * π) ^ d) := by positivity
  have hrate : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine minimax_lower_bound hρ hK hrate hreg hinfo ?_
  rwa [one_div_div]

/-- **The minimax bound in the proof of `M-thm:part2`(a)** (`part2.tex`, "the van Trees argument of
Corollary `gd-cor:minimax`"): with `sup_x I_{n,JJ}(ϑ_x) ≤ (1+ε) κ_J (d/(2β)) log n + C_ε`,
`lim_M liminf_n log n · sup_x E(θ̂_J - θ_{0J} - x)² ≥ {κ_J d/(2β)}⁻¹`. -/
theorem part2_minimax {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, SFinite (μ n)] {q q' : ∀ n, ℝ → X n → ℝ} {θhat : ∀ n, X n → ℝ}
    {θ0 ρ κ β : ℝ} {d : ℕ} (hρ : 0 < ρ) (hκ : 0 < κ) (hβ : 0 < β) (hd : 0 < d)
    (hreg : ∀ n, SubmodelReg (μ n) (q n) (q' n) (θhat n) θ0 ρ)
    (hinfo : ∀ ε > 0, ∃ C : ℝ, ∃ ρ' > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc (-ρ') ρ',
      fisherInfo (μ n) (q n) (q' n) x ≤ (1 + ε) * (κ * d / (2 * β)) * Real.log n + C)
    {c : ℝ} (hc : c < 1 / (κ * d / (2 * β))) :
    ∀ᶠ M in atTop, ∀ᶠ n : ℕ in atTop, ∃ x ∈ Icc (-(M / √(Real.log n))) (M / √(Real.log n)),
      c < Real.log n * ∫ y, (θhat n y - θ0 - x) ^ 2 * q n x y ∂(μ n) :=
  minimax_lower_bound hρ (by positivity) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    hreg hinfo hc

end MLEJets.VanTreesUses
