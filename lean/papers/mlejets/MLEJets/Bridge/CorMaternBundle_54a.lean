import MLEJets.Bridge.CorMaternBundle_52r
import MLEJets.Bridge.CorOneStepMaternBox_54a
import MLEJets.Bridge.CorOneStepMaternPaper_53z
import MLEJets.GridTaper.ClosedformA1UnknownEv_54a

/-!
# `cor:matern`, `cor:onestepmatern`, `cor:onestepdle3`: bundles with truth-free one-step guards

Review suppA2, defect D2: in the `ν`-unknown, `d ≥ 4` one-step clauses the fallback guard of `IsOneStep` was
`mU4 τl τu βl a₀ β₀`, a window centred at the true `(a₀, β₀)`. All of them are restated with the guard an arbitrary
box `mBox4 τl τu al au βl βu` (`0 < al`, `d < 2βl`) fixed before the truth, truth in its interior
(`CorOneStepMaternBox_54a.lean`).

**`cor_matern_paper_54a`** is `cor_matern_paper_52r` with these replacements:
* `MaternC5bD4R52r.matern_d4_companion5b_U_52r` → **`MaternBoxR54a.matern_d4_companion5b_box_54a`**
  (one step from the raw spectral-moment pilot, `d = 4`);
* `MaternNuisD3.matern_d3_companion5b_U_52r` → **`MaternBoxR54a.matern_d3_companion5b_box_54a`** (the same
  statement: its guard `nBox τl τu βl βu` was already fixed before the truth; restated under the 54a name);
* `MaternD4U.matern_d{4,5}_onestep_U_51q`, `MaternD4U.matern_d{4,5}_coverage_U_51q` →
  **`MaternBoxR54a.matern_d{4,5}_onestep_box_54a`**, **`MaternBoxR54a.matern_d{4,5}_coverage_box_54a`**
  (one step from any `O_P(1)` stage-statistic pilot, and its standard errors);
* new conjunct **`MaternBoxR54a.matAssHS_box_54a`** (Assumption H with E, F on the box).

**`cor_onestepmatern_paper_54a`** is `cor_onestepmatern_paper_53z` with (a), `ν` unknown, replaced by
**`MaternBoxR54a.matern_d4_companion5b_alpha2_scalar_box_54a`**, and (b) extended to `ν` unknown (review D1):
**`MaternParams.closedform_a1_d4_unknown_ev_54a`** (CLT of the spectral-moment `α̃² = α_r² − μ̃₁/(β̃μ̃₀)` with `β̃`
plugged in, `0 < eff(χ) < 1`, variance/bound `→ 1/eff(χ)` against the bound `16π²/(|D|β²log(1/h))`) and
**`MaternParams.closedform_a1_d4_unknown_log_54a`** (`√log(1/h)(α̃² − α₀²) ⇒ N(0, 16π²/(|D|β²eff(χ)))`).

**`cor_onestepdle3_paper_54a`**: `MaternBoxR54a.matern_d3_companion5b_box_54a`.

This file sets `autoImplicit false`. No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open GaussianLean.Skeleton

/-- **Main-text `cor:matern`, bundle**: `cor_matern_paper_52r` with every `ν`-unknown one-step clause
stated with a fallback guard fixed before the truth. -/
theorem cor_matern_paper_54a :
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
    (type_of% @MaternBoxR54a.matern_d3_companion5b_box_54a) ∧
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
    (type_of% @MaternBoxR54a.matern_d4_companion5b_box_54a) ∧
    (type_of% @RawPilotR52r.cent_rawLinkD4_52r) ∧
    (type_of% @MaternBoxR54a.matern_d4_onestep_box_54a) ∧
    (type_of% @MaternBoxR54a.matern_d4_coverage_box_54a) ∧
    (type_of% @MaternD4U.matCentBandK) ∧
    (type_of% @MaternBoxR54a.matAssHS_box_54a) ∧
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
    (type_of% @MaternBoxR54a.matern_d5_onestep_box_54a) ∧
    (type_of% @MaternBoxR54a.matern_d5_coverage_box_54a) ∧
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
    @MaternBoxR54a.matern_d3_companion5b_box_54a,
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
    @MaternBoxR54a.matern_d4_companion5b_box_54a,
    @RawPilotR52r.cent_rawLinkD4_52r,
    @MaternBoxR54a.matern_d4_onestep_box_54a,
    @MaternBoxR54a.matern_d4_coverage_box_54a,
    @MaternD4U.matCentBandK,
    @MaternBoxR54a.matAssHS_box_54a,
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
    @MaternBoxR54a.matern_d5_onestep_box_54a,
    @MaternBoxR54a.matern_d5_coverage_box_54a,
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

namespace MLEJets.Bridge.MaternBoxR54a

universe u v

/-- **`cor:onestepmatern`, bundled**: (a) with `ν` known, (a) with `ν` unknown with the fallback guard
an arbitrary box fixed before the truth, (b) with `ν` known and (b) with `ν` unknown (taper nonzero somewhere). -/
theorem cor_onestepmatern_paper_54a :
    type_of% @OneStepMaternR53z.range_onestep_d4_alpha2_scalar_53z ∧
    type_of% @matern_d4_companion5b_alpha2_scalar_box_54a ∧
    type_of% @MLEJets.Bridge.MaternGrid.MaternParams.closedform_a1_ev_53z.{u, v} ∧
    type_of% @MLEJets.Bridge.MaternGrid.MaternParams.closedform_a1_d4_unknown_ev_54a ∧
    type_of% @MLEJets.Bridge.MaternGrid.MaternParams.closedform_a1_d4_unknown_log_54a ∧
    type_of% @MLEJets.Bridge.MaternGrid.MaternParams.volume_closure_toReal_eq_54a :=
  ⟨@OneStepMaternR53z.range_onestep_d4_alpha2_scalar_53z, @matern_d4_companion5b_alpha2_scalar_box_54a,
    @MLEJets.Bridge.MaternGrid.MaternParams.closedform_a1_ev_53z.{u, v},
    @MLEJets.Bridge.MaternGrid.MaternParams.closedform_a1_d4_unknown_ev_54a,
    @MLEJets.Bridge.MaternGrid.MaternParams.closedform_a1_d4_unknown_log_54a,
    @MLEJets.Bridge.MaternGrid.MaternParams.volume_closure_toReal_eq_54a⟩

/-- **`cor:onestepdle3`, bundled**: `d ≤ 3`, `ν` unknown, range held at a reference value in the fixed
ball `H`; one step of `(τᶜ, β)` from the raw spectral-moment pilot, fallback guard the box `nBox τl τu βl βu` fixed
before the truth; efficient (`⇒ N(0, Γ⁻¹)`, `Γ = gram2 d β₀`) under every true range in `H`. -/
theorem cor_onestepdle3_paper_54a : type_of% @matern_d3_companion5b_box_54a :=
  @matern_d3_companion5b_box_54a

end MLEJets.Bridge.MaternBoxR54a
