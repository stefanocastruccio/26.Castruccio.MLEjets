import MLEJets.Bridge.GridThmGridRemlCov50c
import MLEJets.Bridge.GridCentProfNuis50e
import MLEJets.Bridge.GridCentNuisJoint50e
import MLEJets.Bridge.GridSinglePointHReml50e

/-!
# `thm:grid`: the bundle after 50e

**`thm_grid_general_bundle_50e`**: `thm_grid_general_bundle_50c` together with

* unknown smoothness, **profile ML** on the paper's box (`grid_paper_globalmle_unknown_box_prof`, same hypotheses as
  `grid_paper_globalmle_unknown_box_reml`) and transferred to every true nuisance `η ∈ H`
  (`centNuis_globalmle_transfer_prof`);
* the general profile far step (`P3GridFarLinkN.farBound_prof`: Loewner bound `Dpr = O(log 1/h)` on the far region and
  the contrast far bound at the growing level) and the profile `thm:globalmle` (`P3_thm_globalmle_prof_lan_dN`);
* REML and profile ML maximised **jointly over `Uₙ × H₁`** (`P3_thm_jointbeta_reml_lan_dN`,
  `P3_thm_jointbeta_prof_lan_dN`, the concrete-model forms `covData_jointbeta_reml`, `covData_jointbeta_prof`, and the
  reductions for the centred model with nuisance `centNuis_jointbeta_reml_reduce`, `centNuis_jointbeta_prof_reduce`,
  which leave the same grid/far-link inputs undischarged as `centNuis_jointbeta_reduce` for ML);
* known smoothness, ML / REML / profile ML with a **single-point nuisance set allowed**
  (`(interior H).Nonempty ∨ H = {η₀}`: `P3FoldModelABH.grid_paper_F_known_ML_gen`,
  `P3FoldModelABH.grid_paper_F_known_ML_REML_gen`; review gap 6).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`thm:grid`, bundle 50e**: see the module docstring. -/
theorem thm_grid_general_bundle_50e :
    (type_of% @thm_grid_general_bundle_50c) ∧
    (type_of% @grid_paper_globalmle_unknown_box_prof) ∧
    (type_of% @centNuis_globalmle_transfer_prof) ∧
    (type_of% @P3GridFarLinkN.farBound_prof) ∧
    (type_of% @P3_thm_globalmle_prof_lan_dN) ∧
    (type_of% @P3_thm_jointbeta_reml_lan_dN) ∧
    (type_of% @P3_thm_jointbeta_prof_lan_dN) ∧
    (type_of% @covData_jointbeta_reml) ∧
    (type_of% @covData_jointbeta_prof) ∧
    (type_of% @centNuis_jointbeta_reml_reduce) ∧
    (type_of% @centNuis_jointbeta_prof_reduce) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_ML_gen) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_ML_REML_gen) :=
  ⟨thm_grid_general_bundle_50c, @grid_paper_globalmle_unknown_box_prof, @centNuis_globalmle_transfer_prof,
    @P3GridFarLinkN.farBound_prof, @P3_thm_globalmle_prof_lan_dN, @P3_thm_jointbeta_reml_lan_dN,
    @P3_thm_jointbeta_prof_lan_dN, @covData_jointbeta_reml, @covData_jointbeta_prof,
    @centNuis_jointbeta_reml_reduce, @centNuis_jointbeta_prof_reduce, @P3FoldModelABH.grid_paper_F_known_ML_gen,
    @P3FoldModelABH.grid_paper_F_known_ML_REML_gen⟩

end MLEJets.Bridge
