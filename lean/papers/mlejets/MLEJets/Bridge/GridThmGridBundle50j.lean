import MLEJets.Bridge.GridThmGridBundle50h
import MLEJets.Bridge.GridCentNuisJF50j
import MLEJets.Bridge.GridCentNuisBaseB50j
import MLEJets.Bridge.GridCentNuisEtaDeriv50j
import MLEJets.Bridge.GridCentNuisPack50j
import MLEJets.Bridge.GridCentNuisReml50j

/-!
# `thm:grid`: the bundle after 50j

**`thm_grid_general_bundle_50j`**: `thm_grid_general_bundle_50h` together with the (F1), (F2), (E) parts of the
centred nuisance chain on `𝒰 × H` (unknown smoothness, nuisance maximised jointly, `thm:jointbeta`), from the paper's
assumptions:

* `lem:pc-symb`(c) first order, uniform in `η ∈ H` (`AssHS` only): `AssHS.abs_pd_centLin_sub_le`,
  `AssHS.abs_pd_centLin_le_unif`, `centNuisFold_ratio_le`, `cnDr_bound`;
* (F2) on `H`: `cnRep_hypF2` (atoms of the existing `cnRep`), `cnRepJ_hypF2`;
* `lem:pc-symb`(b)–(c) second order, uniform in `η ∈ H` (`AssHSU`: the uniformity clause of ass:H(ii)):
  `AssHSU.abs_pd2_centLin_le_unif`, `centNuisFold_ratio2_le`;
* the joint representation `cnRepJ` with `η`-dependent second derivative (`cnD2r`), (E) on the near set × `H`
  (`cnRepJ_ept`, `cnRepJ_HE_near`, `cnRepJ_HE_ball`, `cnRepJ_hypE`) and (F1) on the near set × `H` (`cnRepJ_hypF1`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`thm:grid`, bundle 50j**: see the module docstring. -/
theorem thm_grid_general_bundle_50j :
    (type_of% @thm_grid_general_bundle_50h) ∧
    (type_of% @AssHS.abs_pd_centLin_sub_le) ∧
    (type_of% @AssHS.abs_pd_centLin_le_unif) ∧
    (type_of% @centNuisFold_ratio_le) ∧
    (type_of% @cnDr_bound) ∧
    (type_of% @cnRep_hypF2) ∧
    (type_of% @AssHSU.abs_pd2_centLin_le_unif) ∧
    (type_of% @centNuisFold_ratio2_le) ∧
    (type_of% @cnRepJ_ept) ∧
    (type_of% @cnRepJ_HE_near) ∧
    (type_of% @cnRepJ_HE_ball) ∧
    (type_of% @cnRepJ_hypF1) ∧
    (type_of% @cnRepJ_hypF2) ∧
    (type_of% @cnRepJ_hypE) ∧
    (type_of% @centNuisCov_Sig_rebase) ∧
    (type_of% @centNuis_baseB) ∧
    (type_of% @AssHS.hasFDerivAt_foldSum_eta) ∧
    (type_of% @AssHS.norm_foldSum_eta_deriv_le) ∧
    (type_of% @centNuisRep_HN1on_near) ∧
    (type_of% @centNuisRep_bddOn_near) ∧
    (type_of% @cnRepJ_nuisPack) ∧
    (type_of% @withReml_hypF1_iff) ∧
    (type_of% @withReml_hypF2_iff) ∧
    (type_of% @withReml_hypE_iff) ∧
    (type_of% @withReml_hypN_iff) ∧
    (type_of% @withReml_baseB_iff) :=
  ⟨thm_grid_general_bundle_50h, @AssHS.abs_pd_centLin_sub_le, @AssHS.abs_pd_centLin_le_unif,
    @centNuisFold_ratio_le, @cnDr_bound, @cnRep_hypF2, @AssHSU.abs_pd2_centLin_le_unif, @centNuisFold_ratio2_le,
    @cnRepJ_ept, @cnRepJ_HE_near, @cnRepJ_HE_ball, @cnRepJ_hypF1, @cnRepJ_hypF2, @cnRepJ_hypE,
    @centNuisCov_Sig_rebase, @centNuis_baseB,
    @AssHS.hasFDerivAt_foldSum_eta, @AssHS.norm_foldSum_eta_deriv_le, @centNuisRep_HN1on_near,
    @centNuisRep_bddOn_near, @cnRepJ_nuisPack,
    @withReml_hypF1_iff, @withReml_hypF2_iff, @withReml_hypE_iff, @withReml_hypN_iff, @withReml_baseB_iff⟩

end MLEJets.Bridge
