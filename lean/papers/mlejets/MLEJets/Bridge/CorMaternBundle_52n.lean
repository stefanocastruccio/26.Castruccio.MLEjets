import MLEJets.Bridge.CorMaternBundle_52k
import MLEJets.Bridge.CorMaternRangeOneStep_52n
import MLEJets.Bridge.CorMaternD3B0_52n
import MLEJets.Bridge.CorMaternD3FixedML_52n

/-!
# `cor:matern` (Matérn model on grids): the bundle after the 52k review

**`cor_matern_paper_52n`** lists every conjunct explicitly (no nested bundle), as `cor_matern_paper_51q` did, with:

* **D1** (`d = 4`, `ν` known, one step from the spectral moment estimator): `range_onestep_d4_companion` (needed
  `α_r < α₀` and `tsupport χ ⊆ D`, `χ(0) ≠ 0`) is replaced by `MaternRangeR52n.range_onestep_d4_companion_52n`
  (any reference range `a_r > 0`, taper constructed in `int D`); likewise `range_onestep_d5_companion` by
  `range_onestep_d5_companion_52n` (`5 ≤ d ≤ 7`; not claimed by the main text).
* **D2** (`d ≤ 3`, `ν` unknown, 5(b) pilot): `matern_d3_companion5b_U_51q` (fallback `b₀ = β₀`) is replaced by
  `MaternNuisD3.matern_d3_companion5b_U_52n` (any fallback `b₀ ∈ (d/2, hi)`).
* **m2**: `MaternNuisD3.matern_d3_fixedrange_ml_52n` (ML with the range held at any `a* ∈ H`, `ν` unknown, `d ≤ 3`).
* The twelve conditional 51q ML/REML/profile clauses for `ν` unknown, `d ≥ 4` (hypothesis `hKiii` / `hKbox`) are
  dropped in favour of the 52a clauses without it (`matern_d{4,5}_globalmle{,_reml,_prof}{,_box}_52a`,
  `matKiiiBox_d4/d5`); the 51q auto-bound conjunct is written with its qualified name
  `MaternNuisD3.grid_paper_F_unified_matern_companion_paperD`.
* Added from 52a/52k: `matern_d{3,4,5}_infoLam_U_52a`, `matern_d4_companion5b_U_52k`.

This file sets `autoImplicit false`. No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open GaussianLean.Skeleton

/-- **Main-text `cor:matern`, bundle.** -/
theorem cor_matern_paper_52n :
    -- constants
    (type_of% @P3_Jtau) ∧ (type_of% @P3_matern_d4) ∧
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
    (type_of% @MaternNuisD3.grid_paper_F_unified_matern_companion_paperD) ∧
    -- (a) d ≤ 3, ν unknown
    (type_of% @MaternNuisD3.maternNuis_info) ∧
    (type_of% @MaternNuisD3.matern_d3_onestep_U_51q) ∧
    (type_of% @MaternNuisD3.matern_d3_coverage_U_51q) ∧
    (type_of% @MaternNuisD3.matern_d3_companion5b_U_52n) ∧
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
    (type_of% @matern_thm_grid_all_KKnuis) ∧
    -- (b) d = 4
    (type_of% @MaternRange.RangeParams.J11_sharp_paper) ∧
    (type_of% @MaternRange.RangeParams.hC2_d4) ∧
    (type_of% @MaternRange.RangeParams.range_grid_a) ∧
    (type_of% @MaternRange.RangeParams.range_onestep_d4) ∧
    (type_of% @MaternRangeR52n.range_onestep_d4_companion_52n) ∧
    (type_of% @MaternRange.RangeParams.range_mle_d4) ∧
    (type_of% @MaternRange.RangeParams.range_lam_d4) ∧
    (type_of% @MLEJets.Partials19b.gammaS_b_d4_full) ∧
    (type_of% @MaternD4U.matern_d4_infoLam_51q) ∧
    (type_of% @GaussianLean.gamma4_inv) ∧
    (type_of% @MaternD4U.matern_d4_alpha2_bound) ∧
    (type_of% @MaternD4U.matern_d4_infoLam_U_52a) ∧
    (type_of% @MaternC5bD4R52k.matern_d4_companion5b_U_52k) ∧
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
    (type_of% @MaternRange.RangeParams.range_onestep_d5) ∧
    (type_of% @MaternRange.RangeParams.range_lam_d5) ∧
    (type_of% @MaternRangeR52n.range_onestep_d5_companion_52n) ∧
    (type_of% @MLEJets.Partials19b.gammaS_b_d5_full) ∧
    (type_of% @MLEJets.Partials19b.Jh_aa_rate_d5) ∧
    (type_of% @MaternD4U.matern_d5_infoLam_51q) ∧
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
  ⟨@P3_Jtau,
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
    @MaternNuisD3.grid_paper_F_unified_matern_companion_paperD,
    @MaternNuisD3.maternNuis_info,
    @MaternNuisD3.matern_d3_onestep_U_51q,
    @MaternNuisD3.matern_d3_coverage_U_51q,
    @MaternNuisD3.matern_d3_companion5b_U_52n,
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
    @matern_thm_grid_all_KKnuis,
    @MaternRange.RangeParams.J11_sharp_paper,
    @MaternRange.RangeParams.hC2_d4,
    @MaternRange.RangeParams.range_grid_a,
    @MaternRange.RangeParams.range_onestep_d4,
    @MaternRangeR52n.range_onestep_d4_companion_52n,
    @MaternRange.RangeParams.range_mle_d4,
    @MaternRange.RangeParams.range_lam_d4,
    @MLEJets.Partials19b.gammaS_b_d4_full,
    @MaternD4U.matern_d4_infoLam_51q,
    @GaussianLean.gamma4_inv,
    @MaternD4U.matern_d4_alpha2_bound,
    @MaternD4U.matern_d4_infoLam_U_52a,
    @MaternC5bD4R52k.matern_d4_companion5b_U_52k,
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
    @MaternRange.RangeParams.range_onestep_d5,
    @MaternRange.RangeParams.range_lam_d5,
    @MaternRangeR52n.range_onestep_d5_companion_52n,
    @MLEJets.Partials19b.gammaS_b_d5_full,
    @MLEJets.Partials19b.Jh_aa_rate_d5,
    @MaternD4U.matern_d5_infoLam_51q,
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
