import MLEJets.Bridge.Constr4Mixed_51m

/-!
# `ass:nlregular` as one hypothesis, for the unknown-smoothness chain

`NlRegData s K xd` (`s = 2β₀`): an LPR degree `m ≥ d` with `s < 2m+2` and `2d/(m+1+d) < 1 − d/s`, a compact `K₁` with
nonempty interior, radii `r_n → 0` with `r_n ≤ n^{-1/d+o(1)}` and `c₁ > 0`, `C₁` such that `ass:nlregular` (i)–(ii)
(`NlRegularAt`) hold for all large `n`. The condition `s < 2m+2` is the one the Lean lower-bound construction with the
logarithmic Rayleigh clause (`constr4_mixed_concrete`, via `lem_quclose_c_log_paper`) needs; the paper's
condition for prop:nlbeta on such designs is `2m+2+d > 2(β₊+1)` (supp/part2.tex l.567), which implies `s < 2m+2` for
`d ≤ 2` but not for `d ≥ 3`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology GaussianLean GaussianLean.Taper

/-- `ass:nlregular` with the degree condition of the unknown-smoothness chain, as one hypothesis. -/
def NlRegData {d : ℕ} (s : ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ m : ℕ, d ≤ m ∧ s < 2 * (m : ℝ) + 2 ∧ closeExp d m < 1 - d / s ∧
  ∃ K₁ : Set (EuclideanSpace ℝ (Fin d)), IsCompact K₁ ∧ (interior K₁).Nonempty ∧
  ∃ rr : ℕ → ℝ, (∀ n, 0 < rr n) ∧ Tendsto rr atTop (𝓝 0) ∧
    (∀ δ > 0, ∀ᶠ n in atTop, rr n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) ∧
  ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, NlRegularAt m (xd n) ((K n : ℕ) : ℝ) (rr n) c₁ C₁ K₁

end MLEJets.Part1Lower
