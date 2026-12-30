import MLEJets.Bridge.GridCentNuisDom_K51d
import MLEJets.Bridge.GridCentNuisHypN51b
import MLEJets.Bridge.GridCentNuisAllL2_51b
import MLEJets.Bridge.GridCentNuisRegM51b

/-!
# Near-set constant `K₀`: atom-level (N), `HypGlobalVerif`, the `L²` links of the centred nuisance model

Redo of GridCentNuisHypN51b, GridCentNuisAllL2_51b and GridCentNuisRegM51b on the near set with a general constant
`K₀ ≥ 0`:

* `cnNear_K K₀ = {u : ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β| log(1/h) ≤ K₀}`, `cnNuisAtoms_K K₀ Cs Cn A`;
* **`cnRepJ_hypN_K`**, **`cnRepJ_globConcl_K`**, **`cnRepJ_hypGlobalVerif_K`**: (F1), (F2), (E), (N) on `S × H` and (B)
  at every `η ∈ H` for `S` eventually in `cnNear_K K₀` (for `K₀ = 2`: the near region `P3near … (2·1)` with
  `Lh = log(1/h)`, see GridCentNuisJointRed_K51d);
* `cnRepJ_nuisField_K`, **`cnRepJ_allMatchesL2_K`**, **`cnRepJ_allMatchesL2_reml_K`**, **`cnRepJ_lkKLMat_K`**,
  **`cnRepJ_regMatchesL2_of_K`**.

Same inputs as the `K₀ = 1` versions (all in the paper); the constants now depend on `K₀`.

These definitions and theorems now live next to their `K₀ = 1` versions (GridCentNuisHypN51b, GridCentNuisAllL2_51b,
GridCentNuisRegM51b), which are corollaries of them; this module is kept for its import position.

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
