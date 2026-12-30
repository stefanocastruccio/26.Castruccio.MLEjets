import MLEJets.Bridge.GridCentNuisPaperNorm0_51h
import MLEJets.Bridge.GridCentNuisConsU_51h
import MLEJets.Bridge.GridCentNuisConsUR_51h
import MLEJets.Bridge.GridCentNuisBoxPaper_51h
import MLEJets.Bridge.GridCentNuisBoxG0R_51h
import MLEJets.Bridge.GridCentNuisBoxNorm0_51h
import MLEJets.Bridge.GridUnknownG0_51h
import MLEJets.Bridge.GridThmGridBundle51d
import MLEJets.Bridge.GridProjEtaML50f
import MLEJets.Bridge.GridProjEtaReml50f
import MLEJets.Bridge.GridInfoEquicontGrid50h
import MLEJets.Bridge.GridCompanion5bFallback
import MLEJets.Bridge.GridCentRemlNuis50c
import MLEJets.Bridge.GridCentProfNuis50e
import MLEJets.Bridge.GridThmGridRemlCov50c
import MLEJets.Bridge.GridThmGridBundle47
import MLEJets.Bridge.GridCentNuisTransferNorm0_51h
import MLEJets.Bridge.GridCentNuisLocalise_51h
import MLEJets.Bridge.GridCentNuisExists_51h

/-!
# Main-text `thm:grid`: the clauses proved at the paper's level, bundled

* **`thm_grid_partial_51h`** (NOT in `thm_grid_paper_all`; statements with inputs outside the paper):
  joint ML / REML / profile ML over `Θ × H₁` with the smoothness unknown (`thm:jointbeta`), Assumption G only at `η₀`
  (named input `hKunifEta`; the clipping domain of `centModel` for `Θ`, `Θ'`; for `η₀ ∉ H₁` also `hJpos`); the
  unknown-smoothness clauses at a nuisance value `η* ≠ η₀` with G derived from `η₀` (`hJpos`), including the one-step
  estimator in the paper's norming `Δ_h(η₀)`; the localisation of thm:jointbeta to the paper's box for the true
  likelihood (ML / REML / profile ML), given consistency only (`centNuis_jointbeta{,_reml,_prof}_unclipped_cons_51h`;
  existence of the maximisers proved: `exists_isMax_likU`, `_lremlU`, `_lprU`); the consistency is proved
  too for ML / REML / profile ML (`centNuisU_farBound`, `centNuisU_cons_51h`, `cons_of_farLik_51h`,
  `centNuisU_cons_{reml,prof}_51h`), giving `centNuis_jointbeta{,_reml,_prof}_unclipped_box_51h` on any box `Θb ⊆ U`
  with arbitrary `β`-range whose slab `{|β-β₀| ≤ δ}` lies in the small box; and
  `centNuis_jointbeta{,_reml,_prof}_box_paper_51h`, the same with hypotheses on `Θb` only (`Θb` a compact convex
  neighbourhood of `ϑ₀` in `U`, K(ii), K(iii) on `Θb`; not in the paper: `hball`, the slab `Θb ∩ {|β-β₀| ≤ δ}` lies
  in `B(ϑ₀,1)`, plus `hKunifEta`); for a closed `H₁ ∋ η*` not containing `η₀` (ML, REML):
  `centNuis_jointbeta{,_reml}_box_paper_G0_51h` (norming `Δ_h(η*)`) and `..._box_paper_norm0_51h` (paper's norming
  `Δ_h(η₀)`), also with `hJpos`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- Auxiliary statement. -/
theorem thm_grid_paper_all :
    -- known smoothness: (a), minimax, (b) any pilot, ML fixed / joint (any compact convex `H`)
    (type_of% @P3FoldModelABH.grid_paper_F_known_ML_conv) ∧
    -- known smoothness: REML and profile ML (unknown linear mean)
    (type_of% @P3FoldModelABH.grid_paper_F_known_ML_REML_conv) ∧
    -- known smoothness: (b) the companion spectral moment pilot (Castruccio 2026, Theorem 5(a))
    (type_of% @P3FoldModelABH.grid_paper_F_known_compPilot_ev) ∧
    -- known smoothness: standard errors and coverage (information at `(T, η*)`, and at the joint estimates)
    (type_of% @P3FoldModelABH.grid_paper_F_known_coverage) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_ML_coverage_est_paper) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_REML_prof_coverage_est_paper) ∧
    -- unknown smoothness: (c)(a) information, minimax, (c)(b) one-step from any pilot (G at the one-step value `η*`;
    -- for `η* = η₀` exactly the paper)
    (type_of% @grid_paper_F_unknown) ∧
    -- unknown smoothness: (c)(b) companion Theorem 5(b) pilot (fallback convention, no HB)
    (type_of% @grid_paper_F_unknown_companion5b_ev_FB) ∧
    -- unknown smoothness: coverage
    (type_of% @grid_paper_F_unknown_coverage) ∧
    -- unknown smoothness: ML / REML / profile ML with the nuisance held at `η*` (thm:globalmle), every true `η ∈ H`
    (type_of% @centNuis_globalmle_transfer) ∧
    (type_of% @centNuis_globalmle_transfer_norm0) ∧
    (type_of% @centNuis_globalmle_transfer_reml) ∧
    (type_of% @centNuis_globalmle_transfer_prof) ∧
    -- the same for REML / profile ML in the paper's norming `Δ_h(η₀)`
    (type_of% @centNuis_globalmle_transfer_reml_norm0_51h) ∧
    (type_of% @centNuis_globalmle_transfer_prof_norm0_51h) ∧
    -- `lem:pc-norm`: Assumption G at `η*` (and `Δ_h(η*)/Δ_h(η₀) → 1`) from Assumption G at `η₀`
    (type_of% @AssHS.whittle_eta_sub_tendsto) ∧
    (type_of% @AssHS.assG_eta_of_eta0) :=
  ⟨@P3FoldModelABH.grid_paper_F_known_ML_conv, @P3FoldModelABH.grid_paper_F_known_ML_REML_conv,
    @P3FoldModelABH.grid_paper_F_known_compPilot_ev, @P3FoldModelABH.grid_paper_F_known_coverage,
    @P3FoldModelABH.grid_paper_F_known_ML_coverage_est_paper,
    @P3FoldModelABH.grid_paper_F_known_REML_prof_coverage_est_paper, @grid_paper_F_unknown,
    @grid_paper_F_unknown_companion5b_ev_FB, @grid_paper_F_unknown_coverage, @centNuis_globalmle_transfer,
    @centNuis_globalmle_transfer_norm0, @centNuis_globalmle_transfer_reml, @centNuis_globalmle_transfer_prof,
    @centNuis_globalmle_transfer_reml_norm0_51h, @centNuis_globalmle_transfer_prof_norm0_51h,
    @AssHS.whittle_eta_sub_tendsto, @AssHS.assG_eta_of_eta0⟩

/-- **`thm:grid`, statements with inputs outside the paper**: `thm:jointbeta` / joint unknown-smoothness ML,
REML, profile ML, Assumption G only at `η₀`
(; not at the paper's level: `hKunifEta`, the clipping domain `hΘ`, `hΘ'`, and `hJpos` when `η₀ ∉ H₁`),
together with the unknown-smoothness clauses at a nuisance value `η* ≠ η₀` with G derived from `η₀` (`hJpos`), and
the localisation to the paper's box for the true likelihood given consistency (`centNuis_jointbeta_unclipped_51h`). -/
theorem thm_grid_partial_51h :
    (type_of% @centNuis_jointbeta_paper_eta0_51h) ∧
    (type_of% @centNuis_jointbeta_reml_paper_eta0_51h) ∧
    (type_of% @centNuis_jointbeta_prof_paper_eta0_51h) ∧
    (type_of% @centNuis_jointbeta_paper_G0_51h) ∧
    (type_of% @centNuis_jointbeta_reml_paper_G0_51h) ∧
    (type_of% @centNuis_jointbeta_prof_paper_G0_51h) ∧
    (type_of% @centNuis_jointbeta_paper_norm0_51h) ∧
    (type_of% @centNuis_jointbeta_reml_paper_norm0_51h) ∧
    (type_of% @centNuis_jointbeta_prof_paper_norm0_51h) ∧
    (type_of% @grid_paper_F_unknown_G0_51h) ∧
    (type_of% @grid_paper_F_unknown_companion5b_ev_FB_G0_51h) ∧
    (type_of% @grid_paper_F_unknown_coverage_G0_51h) ∧
    (type_of% @grid_paper_F_unknown_onestep_norm0_51h) ∧
    (type_of% @P3Model.expand_localise) ∧
    (type_of% @centNuis_jointbeta_unclipped_51h) ∧
    (type_of% @centNuis_jointbeta_reml_unclipped_51h) ∧
    (type_of% @centNuis_jointbeta_prof_unclipped_51h) ∧
    (type_of% @exists_isMax_likU) ∧
    (type_of% @centNuis_jointbeta_unclipped_cons_51h) ∧
    (type_of% @exists_isMax_lremlU) ∧
    (type_of% @exists_isMax_lprU) ∧
    (type_of% @centNuis_jointbeta_reml_unclipped_cons_51h) ∧
    (type_of% @centNuis_jointbeta_prof_unclipped_cons_51h) ∧
    (type_of% @centNuisU_farBound) ∧
    (type_of% @centNuisU_cons_51h) ∧
    (type_of% @centNuis_jointbeta_unclipped_box_51h) ∧
    (type_of% @cons_of_farLik_51h) ∧
    (type_of% @centNuisU_cons_reml_51h) ∧
    (type_of% @centNuisU_cons_prof_51h) ∧
    (type_of% @centNuis_jointbeta_reml_unclipped_box_51h) ∧
    (type_of% @centNuis_jointbeta_prof_unclipped_box_51h) ∧
    (type_of% @centNuis_jointbeta_box_paper_51h) ∧
    (type_of% @centNuis_jointbeta_reml_box_paper_51h) ∧
    (type_of% @centNuis_jointbeta_prof_box_paper_51h) ∧
    (type_of% @centNuis_jointbeta_box_paper_G0_51h) ∧
    (type_of% @centNuis_jointbeta_reml_box_paper_G0_51h) ∧
    (type_of% @centNuis_jointbeta_box_paper_norm0_51h) ∧
    (type_of% @centNuis_jointbeta_reml_box_paper_norm0_51h) :=
  ⟨@centNuis_jointbeta_paper_eta0_51h, @centNuis_jointbeta_reml_paper_eta0_51h,
    @centNuis_jointbeta_prof_paper_eta0_51h, @centNuis_jointbeta_paper_G0_51h,
    @centNuis_jointbeta_reml_paper_G0_51h, @centNuis_jointbeta_prof_paper_G0_51h,
    @centNuis_jointbeta_paper_norm0_51h, @centNuis_jointbeta_reml_paper_norm0_51h,
    @centNuis_jointbeta_prof_paper_norm0_51h, @grid_paper_F_unknown_G0_51h,
    @grid_paper_F_unknown_companion5b_ev_FB_G0_51h, @grid_paper_F_unknown_coverage_G0_51h,
    @grid_paper_F_unknown_onestep_norm0_51h, @P3Model.expand_localise, @centNuis_jointbeta_unclipped_51h,
    @centNuis_jointbeta_reml_unclipped_51h, @centNuis_jointbeta_prof_unclipped_51h, @exists_isMax_likU,
    @centNuis_jointbeta_unclipped_cons_51h, @exists_isMax_lremlU, @exists_isMax_lprU,
    @centNuis_jointbeta_reml_unclipped_cons_51h, @centNuis_jointbeta_prof_unclipped_cons_51h,
    @centNuisU_farBound, @centNuisU_cons_51h, @centNuis_jointbeta_unclipped_box_51h,
    @cons_of_farLik_51h, @centNuisU_cons_reml_51h, @centNuisU_cons_prof_51h,
    @centNuis_jointbeta_reml_unclipped_box_51h, @centNuis_jointbeta_prof_unclipped_box_51h,
    @centNuis_jointbeta_box_paper_51h, @centNuis_jointbeta_reml_box_paper_51h, @centNuis_jointbeta_prof_box_paper_51h,
    @centNuis_jointbeta_box_paper_G0_51h, @centNuis_jointbeta_reml_box_paper_G0_51h,
    @centNuis_jointbeta_box_paper_norm0_51h, @centNuis_jointbeta_reml_box_paper_norm0_51h⟩

end MLEJets.Bridge
