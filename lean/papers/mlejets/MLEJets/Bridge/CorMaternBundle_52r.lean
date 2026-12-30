import MLEJets.Bridge.CorMaternBundle_52p
import MLEJets.Bridge.CorMaternRawPilotMatern_52r

/-!
# `cor:matern` (Matérn model on grids): the bundle after the third review of 52p

**`cor_matern_paper_52r`** is `cor_matern_paper_52p` with review defect **P1** fixed: in both `ν`-unknown
one-step-from-the-spectral-moment clauses the pilot is now the paper's, built from the RAW companion output
`C5b.gnStep` (supp `part3.tex` l.861, l.865–866: `μ̃₀` raw), not from the re-centred `C5b.thetaHatC … β₀ …`:

* `MaternNuisD3.matern_d3_companion5b_U_52p` → **`MaternNuisD3.matern_d3_companion5b_U_52r`**
  (pilot `centPilotRaw5bFB_52r … (rawLinkD3_52r β₀ h)`, i.e. `uncent_{β₀,h}(log μ̃₀, β̃)` in the local scale);
* `MaternC5bD4R52p.matern_d4_companion5b_U_52p` → **`MaternC5bD4R52r.matern_d4_companion5b_U_52r`**
  (pilot `uncent_{β₀,h}(log μ̃₀, a_r − μ̃₁/(β̃μ̃₀), β̃)`).

Both clauses now also state that the pilot is a stage statistic and `O_P(1)` under `P₀`. The truth enters the pilot
only through the local scale (`Δ`, `ϑ₀ᶜ`) and through `uncent_52r β₀ h`, the inverse of the paper's affine centring
`cent β₀ h`: new conjuncts **`RawPilotR52r.cent_rawLinkD3_52r`**, **`RawPilotR52r.cent_rawLinkD4_52r`**
(`cent β₀ h ∘ rawLink = raw statistic`) and **`RawPilotR52r.centPilotRaw5bFB_b_52r`** (the design's basis field is not
read by the pilot). All other conjuncts are those of `cor_matern_paper_52p`.

This file sets `autoImplicit false`. No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open GaussianLean.Skeleton

/-- **Main-text `cor:matern`, bundle.** -/
theorem cor_matern_paper_52r :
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
    (type_of% @MaternNuisD3.matern_d3_companion5b_U_52r) ∧
    (type_of% @RawPilotR52r.cent_rawLinkD3_52r) ∧
    (type_of% @RawPilotR52r.centPilotRaw5bFB_b_52r) ∧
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
    (type_of% @MaternC5bD4R52r.matern_d4_companion5b_U_52r) ∧
    (type_of% @RawPilotR52r.cent_rawLinkD4_52r) ∧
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
    @MaternNuisD3.matern_d3_companion5b_U_52r,
    @RawPilotR52r.cent_rawLinkD3_52r,
    @RawPilotR52r.centPilotRaw5bFB_b_52r,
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
    @MaternC5bD4R52r.matern_d4_companion5b_U_52r,
    @RawPilotR52r.cent_rawLinkD4_52r,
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
