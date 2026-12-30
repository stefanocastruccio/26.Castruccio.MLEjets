import MLEJets.Bridge.GridThmGridBundle50f
import MLEJets.Bridge.GridInfoEquicontGrid50h
import MLEJets.Bridge.GridCentNuisRep50h
import MLEJets.Bridge.GridCentNuisCnRep50h

/-!
# `thm:grid`: the bundle after 50h

**`thm_grid_general_bundle_50h`**: `thm_grid_general_bundle_50f` together with

* the equicontinuity in `η ∈ H` of the normalised information (`InfoEquicontOn`), which 50f had as an input outside
  the paper, **derived**: general matrix/representation level (`info_rep_lip`, `L2Rep.infoField_eq_repη`,
  `infoEquicontOn_of_rep`, `infoEquicontOn_of_repN`), fold-model level (`P3FoldModelAB.infoEquicontOn_l2`,
  `P3FoldCov.infoEquicontOn_l2Rep`) and paper level (`P3FoldModelABH.infoEquicontOn_paper`);
* known smoothness, standard errors / coverage from the information at the joint ML and the joint REML / profile-ML
  estimates `(ϑ̂ₙ, η̂ₙ)`, under the paper's assumptions only (`P3FoldModelABH.grid_paper_F_known_ML_coverage_est_paper`,
  `P3FoldModelABH.grid_paper_F_known_REML_prof_coverage_est_paper`);
* groundwork for the `η`-dependent centred nuisance chain (unknown smoothness): `L2Rep.ept_of_rebase`,
  `centNuisRep`, `centNuisRep_whitens`, `centNuisRep_r_rebase`; the rebasing factor bounded on `H`
  (`centNuisKappa_bounds`), the slices compared on `H` (`centNuisCov_F_ratio`), and (F1) on the near region × `H` for
  the joint representation (`centNuisRep_range_near`) and for the existing `cnRep` (`cnRep_eq_centNuisRep`,
  `cnRep_range_near`, `cnRep_hypF1`: `HypF1 S H` of the centred nuisance model with `L²`-spectral atoms).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`thm:grid`, bundle 50h**: see the module docstring. -/
theorem thm_grid_general_bundle_50h :
    (type_of% @thm_grid_general_bundle_50f) ∧
    (type_of% @info_rep_lip) ∧
    (type_of% @L2Rep.infoField_eq_repη) ∧
    (type_of% @infoEquicontOn_of_rep) ∧
    (type_of% @infoEquicontOn_of_repN) ∧
    (type_of% @P3FoldModelAB.infoEquicontOn_l2) ∧
    (type_of% @P3FoldCov.infoEquicontOn_l2Rep) ∧
    (type_of% @P3FoldModelABH.infoEquicontOn_paper) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_ML_coverage_est_paper) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_REML_prof_coverage_est_paper) ∧
    (type_of% @L2Rep.ept_of_rebase) ∧
    (type_of% @centNuisRep_whitens) ∧
    (type_of% @centNuisRep_r_rebase) ∧
    (type_of% @centNuisKappa_bounds) ∧
    (type_of% @centNuisCov_F_ratio) ∧
    (type_of% @centNuisRep_range_near) ∧
    (type_of% @cnRep_eq_centNuisRep) ∧
    (type_of% @cnRep_range_near) ∧
    (type_of% @cnRep_hypF1) :=
  ⟨thm_grid_general_bundle_50f, @info_rep_lip, @L2Rep.infoField_eq_repη, @infoEquicontOn_of_rep,
    @infoEquicontOn_of_repN, @P3FoldModelAB.infoEquicontOn_l2, @P3FoldCov.infoEquicontOn_l2Rep,
    @P3FoldModelABH.infoEquicontOn_paper, @P3FoldModelABH.grid_paper_F_known_ML_coverage_est_paper,
    @P3FoldModelABH.grid_paper_F_known_REML_prof_coverage_est_paper, @L2Rep.ept_of_rebase, @centNuisRep_whitens,
    @centNuisRep_r_rebase, @centNuisKappa_bounds, @centNuisCov_F_ratio, @centNuisRep_range_near,
    @cnRep_eq_centNuisRep, @cnRep_range_near, @cnRep_hypF1⟩

end MLEJets.Bridge
