import MLEJets.Bridge.GridThmGridBundle50j
import MLEJets.Bridge.GridCentNuisPaper_K51d

/-!
# `thm:grid`: the bundle after 51d (thm:jointbeta, joint estimation over `H`, unknown smoothness)

**`thm_grid_general_bundle_51d`**: `thm_grid_general_bundle_50j` together with the paper-level thm:jointbeta for the
centred grid model with nuisance (ML, REML, profile ML; `centNuis_jointbeta_{,reml_,prof_}paper_51d`) and its main
new ingredients: the near-set constant `K₀` (`cnRepJ_hypGlobalVerif_K`), joint `C¹`/measurability (`cnRepJ_HC1on_K`,
`cnRepJ_RegDer_K`, `cnRepJ_regMatchesL2_K`), the far link uniform over the compact `H` (the data `centNuisFarLinkU`, not
bundled as it is not a proposition; named input `hKunifEta`), the band condition at `(ϑ,η)` (`centNuisFarBand`), the grid structure `cnGrid` and its near
link, (P), (F5)/local hypotheses, `hsymb`, `hspec`, `hlow` for the nuisance model.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`thm:grid`, bundle 51d**: see the module docstring. -/
theorem thm_grid_general_bundle_51d :
    (type_of% @thm_grid_general_bundle_50j) ∧
    (type_of% @centNuis_jointbeta_paper_51d) ∧
    (type_of% @centNuis_jointbeta_reml_paper_51d) ∧
    (type_of% @centNuis_jointbeta_prof_paper_51d) ∧
    (type_of% @cnRepJ_hypGlobalVerif_K) ∧
    (type_of% @cnRepJ_HC1on_K) ∧
    (type_of% @cnRepJ_RegDer_K) ∧
    (type_of% @cnRepJ_regMatchesL2_K) ∧
    (type_of% @centNuisFarBand) ∧
    (type_of% @centNuisFarClass) ∧
    (type_of% @cnGrid_nearLink) ∧
    (type_of% @cnHypP) ∧
    (type_of% @cnJ_localF5) ∧
    (type_of% @cnGrid_pcSymbNear) ∧
    (type_of% @cnGrid_pcKSpec) ∧
    (type_of% @cnGrid_pcKLowerFrom) :=
  ⟨thm_grid_general_bundle_50j, @centNuis_jointbeta_paper_51d, @centNuis_jointbeta_reml_paper_51d,
    @centNuis_jointbeta_prof_paper_51d, @cnRepJ_hypGlobalVerif_K, @cnRepJ_HC1on_K, @cnRepJ_RegDer_K,
    @cnRepJ_regMatchesL2_K, @centNuisFarBand, @centNuisFarClass, @cnGrid_nearLink, @cnHypP,
    @cnJ_localF5, @cnGrid_pcSymbNear, @cnGrid_pcKSpec, @cnGrid_pcKLowerFrom⟩

end MLEJets.Bridge
