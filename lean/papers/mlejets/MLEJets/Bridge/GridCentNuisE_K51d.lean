import MLEJets.Bridge.GridCentNuisSymb_K51d
import MLEJets.Bridge.GridCentNuisJF50j

/-!
# Near-set constant `K₀`: (E) and (F1) of `cnRepJ` on `{ϑ₀+Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ K₀}` × `H`

Redo of `cnRepJ_ept`, `cnRepJ_HE_near` (GridCentNuisE50j) and `cnRepJ_hypF1`, `cnRepJ_hypE` (GridCentNuisJF50j)
with a general near-set constant `K₀ ≥ 0` (same proofs, from `GridCentNuisSymb_K51d`).

The `_K` lemmas now live next to their `K₀ = 1` cases (`cnRepJ_ept_K`, `cnRepJ_HE_near_K` in GridCentNuisE50j,
`cnRepJ_hypF1_K`, `cnRepJ_hypE_K` in GridCentNuisJF50j), which are corollaries of them; this module is kept for its
import position.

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
