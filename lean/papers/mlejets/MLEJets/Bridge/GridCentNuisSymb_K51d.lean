import MLEJets.Bridge.GridCentNuisSymb2_50j
import MLEJets.Bridge.GridCentNearSymb

/-!
# Near-set constant `K₀`: folded symbol bounds and (F1) range of the centred nuisance model on `|Δ_ββu_β|log(1/h) ≤ K₀`

Redo of the 50h/50j near-set lemmas with a general constant `K₀ ≥ 0` (in particular `K₀ = 2`, the near region
`P3near … (2·1)` of the composition with `Lh = log(1/h)`), as `centModel_ratio_bounds_K` does without nuisance.
Same proofs; `foldRatio_bound` is used with `K = 2K₀` and `abs_log_centRatio_le_K`, `centModel_l2Rep_range_K`.

* `centNuisFold_ratio_le_K`, `centNuisFold_ratio2_le_K`: first/second-order folded bounds uniform in `η ∈ H`;
* `centNuisRep_range_near_K`: (F1) range of `centNuisRep` on the near set × `H`;
* `cnDr_bound_K`: `|∂_{u_a}r_{u,η}| ≤ KΔ_aaM^h_a` on the near set.

The `_K` lemmas (`centNuisFold_ratio_le_K`, `centNuisFold_ratio2_le_K`, `centNuisRep_range_near_K`, `cnDr_bound_K`)
now live next to their `K₀ = 1` cases (GridCentNuisSymb50j, GridCentNuisSymb2_50j, GridCentNuisKappa50h), which are
corollaries of them; this module is kept for its import position.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section kA

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

end kA

section kB

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

end kB

end MLEJets.Bridge
