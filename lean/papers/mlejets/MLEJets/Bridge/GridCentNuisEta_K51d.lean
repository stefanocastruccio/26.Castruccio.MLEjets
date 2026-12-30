import MLEJets.Bridge.GridCentNuisE_K51d
import MLEJets.Bridge.GridCentNuisMixSym50m
import MLEJets.Bridge.GridCentNuisPack50j

/-!
# Near-set constant `K₀`: first/second-order (N) and `BddOn` of the centred nuisance representation

Redo with a general near-set constant `K₀ ≥ 0` (`|Δ_ββu_β|log(1/h) ≤ K₀`) of `centNuisRep_HN1on_near`
(GridCentNuisEtaDeriv50j), `centNuisRep_HN2on_near` (GridCentNuisN2_50m), `cnRepJ_HN2on_near` (GridCentNuisMixSym50m),
`centNuisRep_bddOn_near`, `cnRepJ_nuisPack` (GridCentNuisPack50j). Same proofs (`foldRatio_bound` with `K = 2K₀`).
`centNuisRep_HN1on_near_K` and `centNuisRep_HN2on_near_K` now live next to their `K₀ = 1` cases (GridCentNuisEtaDeriv50j,
GridCentNuisN2_50m), which are corollaries of them.

`centNuisRep_bddOn_near_K` and `cnRepJ_nuisPack_K` now live in GridCentNuisPack50j (with their `K₀ = 1` cases as
corollaries).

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

/-- **Second-order (N) for `cnRepJ`** on the near set × `H` (`lem:pc-nuis`(iii) with thm:jointbeta's hypothesis
`|∂²_η log f| ≤ C w_{γ'}`, `AssH2S`). -/
theorem cnRepJ_HN2on_near_K (Knear : ℝ) (hKnear : 0 ≤ Knear) (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (Cs : ℝ) :
    (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs).HN2on (wN γ')
      (fun n => {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear}) H
      (cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) :=
  centNuisRep_HN2on_near_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear h2

end kB

end MLEJets.Bridge
