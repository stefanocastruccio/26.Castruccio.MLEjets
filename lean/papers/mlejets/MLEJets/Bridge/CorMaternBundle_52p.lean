import MLEJets.Bridge.CorMaternBundle_52n
import MLEJets.Bridge.CorMaternRangeTaper_52p
import MLEJets.Bridge.CorMaternC5bTaper_52p
import MLEJets.Bridge.CorMaternRefBall_52p

/-!
# `cor:matern` (Matérn model on grids): the bundle after the 52n review

**`cor_matern_paper_52p`** lists every conjunct explicitly (no nested bundle). Changes from `cor_matern_paper_52n`:

* **N1** (taper chosen after the truth): every one-step-from-the-spectral-moment-estimator clause now quantifies the
  taper `χ` (and the companion constants `Lc`, `K₀`, `c`) **universally**, under the companion's taper conditions
  only (`0 < Lc`, smooth, compact support in a cube of side `Lc`, `tsupport χ ⊆ D`, `χ(x₀) ≠ 0`):
  `MaternNuisD3.grid_paper_F_unified_matern_companion_paperD_52p`, `MaternNuisD3.matern_d3_companion5b_U_52p`,
  `MaternRangeR52p.range_onestep_d4_companion_52p`, `MaternC5bD4R52p.matern_d4_companion5b_U_52p`,
  `MaternRangeR52p.range_onestep_d5_companion_52p`. Satisfiability of the taper conditions under the paper's domain
  assumptions: the new conjunct `exists_taper_interior_paper`.
* `matern_thm_grid_all_KKnuis` (which bundled the old `paperD` and `..._companion5b_matern_mB_paper`, both with the
  taper existential after the truth) is replaced by its remaining parts, `MaternNuisD3.matern_clause4_nuis` and
  `MaternNuisD3.grid_paper_globalmle_unknown_box_matern_paperbox` (`grid_paper_F_unified_matern_ML` is already a
  conjunct; the clipped-model 5(b) clause is superseded by `matern_d3_companion5b_U_52p`).
* **m1**: `exists_ball_superset_52p` (any reference range `a_b > 0` fits in an enlarged admissible `H`).
* **m7**: superseded conjuncts dropped: `matern_d{4,5}_infoLam_51q` (by `matern_d{4,5}_infoLam_U_52a`),
  `range_onestep_d4`, `range_onestep_d5` (pilot as a hypothesis; by the `_companion_52p` clauses).

This file sets `autoImplicit false`. No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open GaussianLean.Skeleton

/-- **Main-text `cor:matern`, bundle.** -/
theorem cor_matern_paper_52p :
    -- constants
    (type_of% @exists_taper_interior_paper) ∧
    (type_of% @P3_Jtau) ∧
    (type_of% @P3_matern_d4) ∧
    -- (a) d ≤ 3, ν known
    (type_of% @MaternGrid.MaternParams.Jmat_eq_paper) ∧
    (type_of% @P3FoldModelAB.Γn_tau_eq) ∧
    (type_of% @MaternGrid.MaternParams.grid_count_tendsto) ∧
    (type_of% @MaternGrid.MaternParams.bound_two_div_n) ∧
    (type_of% @MaternGrid.MaternParams.matern_grid_a) ∧
    (type_of% @MaternGrid.MaternParams.matern_grid_lam) ∧
    (type_of% @MaternGrid.MaternParams.matern_grid_b) ∧
    (type_of% @MaternGrid.MaternParams.matern_grid_reml) ∧
    (type_of% @MaternGrid.MaternParams.matern_grid_prof) ∧
    (type_of% @MaternGrid.MaternParams.matern_onestep) ∧
    (type_of% @MaternGrid.MaternParams.matern_grid_jointmle_field) ∧
    (type_of% @MaternGrid.MaternParams.matern_d3_range_not_consistent_known) ∧
    (type_of% @MaternNuisD3.grid_paper_F_unified_matern_ML) ∧
    (type_of% @MaternNuisD3.grid_paper_F_unified_matern_companion_paperD_52p) ∧
    -- (a) d ≤ 3, ν unknown
    (type_of% @MaternNuisD3.maternNuis_info) ∧
    (type_of% @MaternNuisD3.matern_d3_onestep_U_51q) ∧
    (type_of% @MaternNuisD3.matern_d3_coverage_U_51q) ∧
    (type_of% @MaternNuisD3.matern_d3_companion5b_U_52p) ∧
    (type_of% @exists_ball_superset_52p) ∧
    (type_of% @MaternNuisD3.matern_d3_fixedrange_ml_52n) ∧
    (type_of% @MaternNuisD3.matern_d3_infoLam_U_52a) ∧
    (type_of% @MaternNuisD3.matern_clause4_nuis_norm0) ∧
    (type_of% @MaternNuisD3.matern_d3_joint_ml_51q) ∧
    (type_of% @MaternNuisD3.matern_d3_joint_reml_51q) ∧
    (type_of% @MaternNuisD3.matern_d3_joint_prof_51q) ∧
    (type_of% @MaternNuisD3.matern_d3_joint_ml_coverage_51q) ∧
    (type_of% @MaternNuisD3.matern_d3_joint_reml_coverage_51q) ∧
    (type_of% @MaternNuisD3.matern_d3_joint_prof_coverage_51q) ∧
    (type_of% @MaternNuisD3.matern_d3_eta_field_51q) ∧
    (type_of% @MaternNuisD3.matern_d3_range_not_consistent_unknown) ∧
    (type_of% @MLEJets.Partials19b.Jh_bb_rate_d1) ∧
    (type_of% @raw_corr_tendsto) ∧
    (type_of% @MaternNuisD3.matern_d3_raw_corr) ∧
    (type_of% @MaternNuisD3.matern_clause4_nuis) ∧
    (type_of% @MaternNuisD3.grid_paper_globalmle_unknown_box_matern_paperbox) ∧
    -- (b) d = 4
    (type_of% @MaternRange.RangeParams.J11_sharp_paper) ∧
    (type_of% @MaternRange.RangeParams.hC2_d4) ∧
    (type_of% @MaternRange.RangeParams.range_grid_a) ∧
    (type_of% @MaternRangeR52p.range_onestep_d4_companion_52p) ∧
    (type_of% @MaternRange.RangeParams.range_mle_d4) ∧
    (type_of% @MaternRange.RangeParams.range_lam_d4) ∧
    (type_of% @MLEJets.Partials19b.gammaS_b_d4_full) ∧
    (type_of% @GaussianLean.gamma4_inv) ∧
    (type_of% @MaternD4U.matern_d4_alpha2_bound) ∧
    (type_of% @MaternD4U.matern_d4_infoLam_U_52a) ∧
    (type_of% @MaternC5bD4R52p.matern_d4_companion5b_U_52p) ∧
    (type_of% @MaternD4U.matern_d4_onestep_U_51q) ∧
    (type_of% @MaternD4U.matern_d4_coverage_U_51q) ∧
    (type_of% @MaternD4U.matCentBandK) ∧
    (type_of% @MaternD4U.matern_assE_box) ∧
    (type_of% @MaternD4U.matern_assF_box) ∧
    (type_of% @MaternD4U.matCentAssKi_box) ∧
    (type_of% @MaternD4U.matCentBandK_box) ∧
    (type_of% @MaternD4U.matKiiiBox_d4) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_box_52a) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_reml_box_52a) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_prof_box_52a) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_52a) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_reml_52a) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_prof_52a) ∧
    (type_of% @MaternInfoS.matern_infoS_limit_d4_all) ∧
    -- (c) d ≥ 5
    (type_of% @MaternRange.RangeParams.hC2_d5) ∧
    (type_of% @MaternRange.RangeParams.range_lam_d5) ∧
    (type_of% @MaternRangeR52p.range_onestep_d5_companion_52p) ∧
    (type_of% @MLEJets.Partials19b.gammaS_b_d5_full) ∧
    (type_of% @MLEJets.Partials19b.Jh_aa_rate_d5) ∧
    (type_of% @MaternD4U.matern_d5_onestep_U_51q) ∧
    (type_of% @MaternD4U.matern_d5_coverage_U_51q) ∧
    (type_of% @MaternD4U.matern_d5_infoLam_U_52a) ∧
    (type_of% @MaternD4U.matKiiiBox_d5) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_box_52a) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_reml_box_52a) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_prof_box_52a) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_52a) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_reml_52a) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_prof_52a) ∧
    (type_of% @MaternInfoS.matern_infoS_limit_d5_all) :=
  ⟨@exists_taper_interior_paper,
    @P3_Jtau,
    @P3_matern_d4,
    @MaternGrid.MaternParams.Jmat_eq_paper,
    @P3FoldModelAB.Γn_tau_eq,
    @MaternGrid.MaternParams.grid_count_tendsto,
    @MaternGrid.MaternParams.bound_two_div_n,
    @MaternGrid.MaternParams.matern_grid_a,
    @MaternGrid.MaternParams.matern_grid_lam,
    @MaternGrid.MaternParams.matern_grid_b,
    @MaternGrid.MaternParams.matern_grid_reml,
    @MaternGrid.MaternParams.matern_grid_prof,
    @MaternGrid.MaternParams.matern_onestep,
    @MaternGrid.MaternParams.matern_grid_jointmle_field,
    @MaternGrid.MaternParams.matern_d3_range_not_consistent_known,
    @MaternNuisD3.grid_paper_F_unified_matern_ML,
    @MaternNuisD3.grid_paper_F_unified_matern_companion_paperD_52p,
    @MaternNuisD3.maternNuis_info,
    @MaternNuisD3.matern_d3_onestep_U_51q,
    @MaternNuisD3.matern_d3_coverage_U_51q,
    @MaternNuisD3.matern_d3_companion5b_U_52p,
    @exists_ball_superset_52p,
    @MaternNuisD3.matern_d3_fixedrange_ml_52n,
    @MaternNuisD3.matern_d3_infoLam_U_52a,
    @MaternNuisD3.matern_clause4_nuis_norm0,
    @MaternNuisD3.matern_d3_joint_ml_51q,
    @MaternNuisD3.matern_d3_joint_reml_51q,
    @MaternNuisD3.matern_d3_joint_prof_51q,
    @MaternNuisD3.matern_d3_joint_ml_coverage_51q,
    @MaternNuisD3.matern_d3_joint_reml_coverage_51q,
    @MaternNuisD3.matern_d3_joint_prof_coverage_51q,
    @MaternNuisD3.matern_d3_eta_field_51q,
    @MaternNuisD3.matern_d3_range_not_consistent_unknown,
    @MLEJets.Partials19b.Jh_bb_rate_d1,
    @raw_corr_tendsto,
    @MaternNuisD3.matern_d3_raw_corr,
    @MaternNuisD3.matern_clause4_nuis,
    @MaternNuisD3.grid_paper_globalmle_unknown_box_matern_paperbox,
    @MaternRange.RangeParams.J11_sharp_paper,
    @MaternRange.RangeParams.hC2_d4,
    @MaternRange.RangeParams.range_grid_a,
    @MaternRangeR52p.range_onestep_d4_companion_52p,
    @MaternRange.RangeParams.range_mle_d4,
    @MaternRange.RangeParams.range_lam_d4,
    @MLEJets.Partials19b.gammaS_b_d4_full,
    @GaussianLean.gamma4_inv,
    @MaternD4U.matern_d4_alpha2_bound,
    @MaternD4U.matern_d4_infoLam_U_52a,
    @MaternC5bD4R52p.matern_d4_companion5b_U_52p,
    @MaternD4U.matern_d4_onestep_U_51q,
    @MaternD4U.matern_d4_coverage_U_51q,
    @MaternD4U.matCentBandK,
    @MaternD4U.matern_assE_box,
    @MaternD4U.matern_assF_box,
    @MaternD4U.matCentAssKi_box,
    @MaternD4U.matCentBandK_box,
    @MaternD4U.matKiiiBox_d4,
    @MaternD4U.matern_d4_globalmle_box_52a,
    @MaternD4U.matern_d4_globalmle_reml_box_52a,
    @MaternD4U.matern_d4_globalmle_prof_box_52a,
    @MaternD4U.matern_d4_globalmle_52a,
    @MaternD4U.matern_d4_globalmle_reml_52a,
    @MaternD4U.matern_d4_globalmle_prof_52a,
    @MaternInfoS.matern_infoS_limit_d4_all,
    @MaternRange.RangeParams.hC2_d5,
    @MaternRange.RangeParams.range_lam_d5,
    @MaternRangeR52p.range_onestep_d5_companion_52p,
    @MLEJets.Partials19b.gammaS_b_d5_full,
    @MLEJets.Partials19b.Jh_aa_rate_d5,
    @MaternD4U.matern_d5_onestep_U_51q,
    @MaternD4U.matern_d5_coverage_U_51q,
    @MaternD4U.matern_d5_infoLam_U_52a,
    @MaternD4U.matKiiiBox_d5,
    @MaternD4U.matern_d5_globalmle_box_52a,
    @MaternD4U.matern_d5_globalmle_reml_box_52a,
    @MaternD4U.matern_d5_globalmle_prof_box_52a,
    @MaternD4U.matern_d5_globalmle_52a,
    @MaternD4U.matern_d5_globalmle_reml_52a,
    @MaternD4U.matern_d5_globalmle_prof_52a,
    @MaternInfoS.matern_infoS_limit_d5_all⟩

end MLEJets.Bridge
