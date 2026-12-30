import MLEJets.Bridge.CorMaternD3Inst_51q
import MLEJets.Bridge.CorMaternD4Unknown_51q
import MLEJets.Bridge.CorMaternRate_51q
import MLEJets.GridTaper.CompanionRangeBridge
import MLEJets.Bridge.MaternGridLam
import MLEJets.Bridge.GridSliceMaternML
import MLEJets.Bridge.GridChiEventually
import MLEJets.Bridge.P3MaternRangeML
import MLEJets.Bridge.P3MaternRangeSharp
import MLEJets.Bridge.P3MaternInfoSAll
import MLEJets.Bridge.GridMaternClause4Nuis
import MLEJets.Bridge.MaternGridWitness
import MLEJets.Bridge.CorMaternNoConsist_51q
import MLEJets.Bridge.CorMaternKnownField_51q
import MLEJets.BoundsConstants
import MLEJets.Bridge.CorMaternRawCorr_51q
import MLEJets.Bridge.CorMaternCount_51q
import MLEJets.Bridge.CorMaternRangeLam_51q
import MLEJets.Bridge.CorMaternD4ML_51q
import MLEJets.Bridge.CorMaternD4Box_51q

/-!
# Main-text `cor:matern` (Matérn model on grids): bundle

Paper: `sections/part1.tex` l.68–84 (statement), `supp/outlines.tex` l.37–40 (proof: (a) is thm:grid with the range as
a nuisance, (b) the Whittle information of the folded score symbol of `α²`, (c) thm:grid(a) with the limit of
thm:gammaS; the one-step estimators of (a) with `ν` unknown and of (b) are cor:onestepdle3 and cor:onestepmatern).
Model `f = C_νσ²α^{2ν}(α²+|ω|²)^{-ν-d/2}`, i.e. `log f = τ - β log(a + |ω|²)` with `τ = log(C_νφ)`,
`φ = σ²α^{2ν}`, `β = ν + d/2`, `a = α²`.

**`cor_matern_paper_51q`** collects, clause by clause, the Lean statements (each derived from the reviewed thm:grid
theorems of `thm_grid_paper_final_51m` or from the earlier Matérn instances, with every hypothesis that is a property
of `f` discharged for the Matérn family):

Constants: `P3_Jtau` (`Ĩ_h = |D|/(2h^d)`, inverse `2/n` with `n = |D|/h^d`), `P3_matern_d4`
(`|D|β²log(1/h)/(16π²) = |D|β²log n/(64π²)`, inverse `16π²/{|D|β²log(1/h)}`).

(a) `d ≤ 3`, `ν` known (jet `τ`, range nuisance in any compact interval `H`):
`MaternParams.Jmat_eq_paper` (`J_h = |D̄|/(2h^d)`), `P3FoldModelAB.Γn_tau_eq` (`I_ττ = n/2`),
`grid_count_tendsto` (`n h^d → |D̄|`), `bound_two_div_n` (`J_h⁻¹/(2/n) → 1`: the bound is `2/n`, new), `matern_grid_a` (thm:grid(a)), `matern_grid_lam` (minimax bound
`1` in the scale `Δₙ² = 2h^d/|D̄|` at every true range: the bound for `log φ` is `2/n` whatever the range),
`matern_grid_b` (ML, range fixed at any `α* ∈ H` or maximised jointly, efficient under every true range),
`matern_grid_reml`, `matern_grid_prof`, `matern_onestep` (one step from any `O_P(1)` pilot),
`matern_grid_jointmle_field` (range maximised jointly: efficient, and the fitted range tends to a random limit, new),
`matern_d3_range_not_consistent_known` (the range cannot be estimated consistently, new),
`grid_paper_F_unified_matern_ML` (all of thm:grid's known/unknown-`ν` clauses (a), minimax, (b), ML),
`grid_paper_F_unified_matern_companion_paperD` (one step from the spectral moment pilot).

(a) `d ≤ 3`, `ν` unknown (centred jet `(τᶜ, β)`, `Γ = gram2 d β₀`, rate `n^{-1/2}`):
`maternNuis_info` (information), `matern_d3_onestep_U_51q`, `matern_d3_coverage_U_51q`,
`matern_d3_companion5b_U_51q` (one step from the spectral moment estimator, unclipped, new),
`matern_clause4_nuis_norm0` (ML with the range held at any `a* ∈ H`), `matern_d3_joint_ml_51q`, `_reml_51q`,
`_prof_51q`, `_ml_coverage_51q`, `_reml_coverage_51q`, `_prof_coverage_51q` (range maximised jointly, new), `matern_d3_eta_field_51q` (the fitted range tends to a
random limit, new), `matern_d3_range_not_consistent_unknown` (no consistent estimator of the range, new),
`raw_corr_tendsto`, `matern_d3_raw_corr` (the raw estimates of `log(C_νφ)` and `β` are almost perfectly
correlated: efficient raw correlation `→ 1`, new), `Jh_bb_rate_d1` (`J̃_{h,ββ} ≍ h^{-d}`: `β` at rate `n^{-1/2}`, every `d ≥ 1`, new; `J̃_{h,ττ} = |D|/(2h^d)` exactly),
`matern_thm_grid_all_KKnuis` (all clauses incl. minimax).

(b) `d = 4`: known `ν` (jet `(τ, α²)`): `J11_sharp_paper` (`J̃_{h,α²α²} ∼ |D|β²log(1/h)/(16π²)`), `hC2_d4` (`Γ = 1`),
`range_grid_a`, `range_onestep_d4`, `range_onestep_d4_companion` (one step from the spectral moment estimator),
`range_mle_d4` (ML), `range_lam_d4` (minimax bound, new); unknown `ν` (jet `(τᶜ, α², β)`): `gammaS_b_d4_full` (`Γ = gamma4 ρ₀`, `α²` decoupled, the same
sharp constant), `matern_d4_infoLam_51q` (information and minimax bound), `gamma4_inv` (`(Γ⁻¹)_{α²α²} = 1`),
`matern_d4_alpha2_bound` (`Δ_{h,α²}²(Γ⁻¹)_{α²α²} ∼ 16π²/{|D|β²log(1/h)}`, new), `matern_d4_onestep_U_51q`,
`matern_d4_coverage_U_51q` (new, unclipped), `matCentBandK` (K(ii) for the `(τ,a,β)` jet, new),
`matern_d4_globalmle_51q` (ML given K(iii) for the `(τ,a,β)` jet, the one remaining input; `_reml_51q`, `_prof_51q` likewise), and on any
paper box `mBox4 = (τl,τu)×(al,au)×(βl,βu)`: `matern_assE_box`, `matern_assF_box`, `matCentAssKi_box`, `matCentBandK_box`,
`matern_d4_globalmle{,_reml,_prof}_box_51q` (new), `matern_infoS_limit_d4_all`.

(c) `d ≥ 5`: `hC2_d5` (`Γ` = `(τ,α²)` block of the Gram limit), `range_grid_a`, `range_onestep_d5`, `range_lam_d5` (minimax, new),
`range_onestep_d5_companion` (`d ≤ 7`), `gammaS_b_d5_full` (`Γ = gramLim d β₀`, normalised Gram matrix of explicit
functions on `[-π,π)^d`), `Jh_aa_rate_d5` (`α²` at rate `h^{d/2-2}`, new), `matern_d5_infoLam_51q`,
`matern_d5_onestep_U_51q`, `matern_d5_coverage_U_51q` (new), `matern_d5_globalmle_51q` (ML given K(iii)), `matern_d5_globalmle{,_reml,_prof}_box_51q` (paper box),
`matern_infoS_limit_d5_all`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open GaussianLean.Skeleton

/-- **Main-text `cor:matern`, bundle.** -/
theorem cor_matern_paper_51q :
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
    (type_of% @grid_paper_F_unified_matern_companion_paperD) ∧
    -- (a) d ≤ 3, ν unknown
    (type_of% @MaternNuisD3.maternNuis_info) ∧
    (type_of% @MaternNuisD3.matern_d3_onestep_U_51q) ∧
    (type_of% @MaternNuisD3.matern_d3_coverage_U_51q) ∧
    (type_of% @MaternNuisD3.matern_d3_companion5b_U_51q) ∧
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
    (type_of% @MaternRange.RangeParams.range_onestep_d4_companion) ∧
    (type_of% @MaternRange.RangeParams.range_mle_d4) ∧
    (type_of% @MaternRange.RangeParams.range_lam_d4) ∧
    (type_of% @MLEJets.Partials19b.gammaS_b_d4_full) ∧
    (type_of% @MaternD4U.matern_d4_infoLam_51q) ∧
    (type_of% @GaussianLean.gamma4_inv) ∧
    (type_of% @MaternD4U.matern_d4_alpha2_bound) ∧
    (type_of% @MaternD4U.matern_d4_onestep_U_51q) ∧
    (type_of% @MaternD4U.matern_d4_coverage_U_51q) ∧
    (type_of% @MaternD4U.matCentBandK) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_51q) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_reml_51q) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_prof_51q) ∧
    (type_of% @MaternD4U.matern_assE_box) ∧
    (type_of% @MaternD4U.matern_assF_box) ∧
    (type_of% @MaternD4U.matCentAssKi_box) ∧
    (type_of% @MaternD4U.matCentBandK_box) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_box_51q) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_reml_box_51q) ∧
    (type_of% @MaternD4U.matern_d4_globalmle_prof_box_51q) ∧
    (type_of% @MaternInfoS.matern_infoS_limit_d4_all) ∧
    -- (c) d ≥ 5
    (type_of% @MaternRange.RangeParams.hC2_d5) ∧
    (type_of% @MaternRange.RangeParams.range_onestep_d5) ∧
    (type_of% @MaternRange.RangeParams.range_lam_d5) ∧
    (type_of% @MaternRange.RangeParams.range_onestep_d5_companion) ∧
    (type_of% @MLEJets.Partials19b.gammaS_b_d5_full) ∧
    (type_of% @MLEJets.Partials19b.Jh_aa_rate_d5) ∧
    (type_of% @MaternD4U.matern_d5_infoLam_51q) ∧
    (type_of% @MaternD4U.matern_d5_onestep_U_51q) ∧
    (type_of% @MaternD4U.matern_d5_coverage_U_51q) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_51q) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_reml_51q) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_prof_51q) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_box_51q) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_reml_box_51q) ∧
    (type_of% @MaternD4U.matern_d5_globalmle_prof_box_51q) ∧
    (type_of% @MaternInfoS.matern_infoS_limit_d5_all) :=
  ⟨@P3_Jtau, @P3_matern_d4,
    @MaternGrid.MaternParams.Jmat_eq_paper, @P3FoldModelAB.Γn_tau_eq, @MaternGrid.MaternParams.grid_count_tendsto,
    @MaternGrid.MaternParams.bound_two_div_n, @MaternGrid.MaternParams.matern_grid_a,
    @MaternGrid.MaternParams.matern_grid_lam, @MaternGrid.MaternParams.matern_grid_b,
    @MaternGrid.MaternParams.matern_grid_reml, @MaternGrid.MaternParams.matern_grid_prof,
    @MaternGrid.MaternParams.matern_onestep, @MaternGrid.MaternParams.matern_grid_jointmle_field,
    @MaternGrid.MaternParams.matern_d3_range_not_consistent_known, @MaternNuisD3.grid_paper_F_unified_matern_ML,
    @grid_paper_F_unified_matern_companion_paperD,
    @MaternNuisD3.maternNuis_info, @MaternNuisD3.matern_d3_onestep_U_51q, @MaternNuisD3.matern_d3_coverage_U_51q,
    @MaternNuisD3.matern_d3_companion5b_U_51q, @MaternNuisD3.matern_clause4_nuis_norm0,
    @MaternNuisD3.matern_d3_joint_ml_51q, @MaternNuisD3.matern_d3_joint_reml_51q,
    @MaternNuisD3.matern_d3_joint_prof_51q, @MaternNuisD3.matern_d3_joint_ml_coverage_51q,
    @MaternNuisD3.matern_d3_joint_reml_coverage_51q, @MaternNuisD3.matern_d3_joint_prof_coverage_51q,
    @MaternNuisD3.matern_d3_eta_field_51q, @MaternNuisD3.matern_d3_range_not_consistent_unknown,
    @MLEJets.Partials19b.Jh_bb_rate_d1, @raw_corr_tendsto, @MaternNuisD3.matern_d3_raw_corr,
    @matern_thm_grid_all_KKnuis,
    @MaternRange.RangeParams.J11_sharp_paper, @MaternRange.RangeParams.hC2_d4,
    @MaternRange.RangeParams.range_grid_a, @MaternRange.RangeParams.range_onestep_d4,
    @MaternRange.RangeParams.range_onestep_d4_companion, @MaternRange.RangeParams.range_mle_d4,
    @MaternRange.RangeParams.range_lam_d4,
    @MLEJets.Partials19b.gammaS_b_d4_full, @MaternD4U.matern_d4_infoLam_51q, @GaussianLean.gamma4_inv, @MaternD4U.matern_d4_alpha2_bound, @MaternD4U.matern_d4_onestep_U_51q,
    @MaternD4U.matern_d4_coverage_U_51q, @MaternD4U.matCentBandK, @MaternD4U.matern_d4_globalmle_51q,
    @MaternD4U.matern_d4_globalmle_reml_51q, @MaternD4U.matern_d4_globalmle_prof_51q,
    @MaternD4U.matern_assE_box, @MaternD4U.matern_assF_box, @MaternD4U.matCentAssKi_box, @MaternD4U.matCentBandK_box,
    @MaternD4U.matern_d4_globalmle_box_51q, @MaternD4U.matern_d4_globalmle_reml_box_51q,
    @MaternD4U.matern_d4_globalmle_prof_box_51q,
    @MaternInfoS.matern_infoS_limit_d4_all,
    @MaternRange.RangeParams.hC2_d5, @MaternRange.RangeParams.range_onestep_d5, @MaternRange.RangeParams.range_lam_d5,
    @MaternRange.RangeParams.range_onestep_d5_companion, @MLEJets.Partials19b.gammaS_b_d5_full,
    @MLEJets.Partials19b.Jh_aa_rate_d5, @MaternD4U.matern_d5_infoLam_51q, @MaternD4U.matern_d5_onestep_U_51q,
    @MaternD4U.matern_d5_coverage_U_51q, @MaternD4U.matern_d5_globalmle_51q,
    @MaternD4U.matern_d5_globalmle_reml_51q, @MaternD4U.matern_d5_globalmle_prof_51q,
    @MaternD4U.matern_d5_globalmle_box_51q, @MaternD4U.matern_d5_globalmle_reml_box_51q,
    @MaternD4U.matern_d5_globalmle_prof_box_51q, @MaternInfoS.matern_infoS_limit_d5_all⟩

end MLEJets.Bridge
