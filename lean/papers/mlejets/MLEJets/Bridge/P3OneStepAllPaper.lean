import MLEJets.Bridge.P3OneStepL2Paper
import MLEJets.Bridge.P3OneStepNuisStarPaper
import MLEJets.Bridge.P3CentNuisPaper

/-!
# `thm:onestep` and `prop:uniform`: all cases of the paper

Paper: `supp/part3.tex`, `thm:onestep` and `prop:uniform`, which cover four cases: known smoothness (Assumptions
A–C) or unknown smoothness (Assumptions E–G, centred coordinates), each without nuisance (`r = 0`) or with a nuisance
(Assumption H, step at `η* ∈ H`, norming and limit at `η*`). Each conjunct below is the statement of one case, with
that case's hypotheses:

| case | `thm:onestep` | `prop:uniform` |
|---|---|---|
| known, `r = 0` | `P3FoldModelAB.P3_thm_onestep_noNuis_paper` | `P3FoldModelAB.P3_prop_uniform_noNuis_paper` |
| known, nuisance | `P3FoldModelABH.P3_thm_onestep_nuis_paper_star` | `P3FoldModelABH.P3_prop_uniform_nuis_paper_star` |
| unknown, `r = 0` | `P3_thm_onestepS_paper` | `P3_prop_uniformS_paper` |
| unknown, nuisance | `P3_thm_onestepS_nuis_paper` | `P3_prop_uniformS_nuis_paper` |

With a nuisance, both cases use `Δ_h(η*)`, `Γ(η*)` (the paper's remark after `thm:onestep`), the pilot condition
under `P₀`, and the transfer to every `η ∈ H` through the contiguity of the grid-data laws (pilot a statistic of
the grid data). The known-smoothness nuisance case with the common norming `Δ_h(η₀)` is
`P3FoldModelABH.P3_thm_onestep_nuis_paper` (38l).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

/-- **`thm:onestep`, all four cases** (known / unknown smoothness, without / with nuisance). -/
theorem P3_thm_onestep_paper_all :
    (type_of% @P3FoldModelAB.P3_thm_onestep_noNuis_paper) ∧
    (type_of% @P3FoldModelABH.P3_thm_onestep_nuis_paper_star) ∧
    (type_of% @P3_thm_onestepS_paper) ∧
    (type_of% @P3_thm_onestepS_nuis_paper) :=
  ⟨@P3FoldModelAB.P3_thm_onestep_noNuis_paper, @P3FoldModelABH.P3_thm_onestep_nuis_paper_star,
    @P3_thm_onestepS_paper, @P3_thm_onestepS_nuis_paper⟩

/-- **`prop:uniform`, all four cases** (known / unknown smoothness, without / with nuisance). -/
theorem P3_prop_uniform_paper_all :
    (type_of% @P3FoldModelAB.P3_prop_uniform_noNuis_paper) ∧
    (type_of% @P3FoldModelABH.P3_prop_uniform_nuis_paper_star) ∧
    (type_of% @P3_prop_uniformS_paper) ∧
    (type_of% @P3_prop_uniformS_nuis_paper) :=
  ⟨@P3FoldModelAB.P3_prop_uniform_noNuis_paper, @P3FoldModelABH.P3_prop_uniform_nuis_paper_star,
    @P3_prop_uniformS_paper, @P3_prop_uniformS_nuis_paper⟩

end MLEJets.Bridge
