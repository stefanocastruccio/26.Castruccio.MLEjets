import MLEJets.Bridge.GridThmGridPaperAll_51h
import MLEJets.Bridge.GridCentNuisCoverageJoint_51j
import MLEJets.Bridge.GridUnknownOneStepEta_51j
import MLEJets.Bridge.GridCentNuisBoxG0P_51j
import MLEJets.Bridge.GridUnknownComp5bEta_51j

/-!
# Main-text `thm:grid`: the clauses proved at the paper's level, bundled

* **`thm_grid_paper_all_51j`**: `thm_grid_paper_all` (51h) and the clauses brought to the paper's level in - G5, standard errors from the information at the estimate with unknown smoothness, the nuisance argument any
    `H`-valued estimate `η̂ₙ` (in particular the nuisance part of a joint maximiser) and any estimator
    `Tₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}` (`grid_paper_F_unknown_coverage_est_51j`, with `InfoUnifOn H`
    `centNuis_infoUnifOn_51j` and `InfoEquicontOn H` `centNuis_infoEquicontOn_51j`);
  - the one-step estimator at any `η* ∈ H` (exact or Whittle information, any pilot or the companion 5(b) pilot)
    and coverage at `(Tₙ, η*)` in the paper's norming `Δ_h(η₀)`, Assumption G only at `η₀`, without the positivity
    hypothesis G3 (`grid_paper_F_unknown_onestep_eta_51j`, `grid_paper_F_unknown_onestep_eta_whittle_51j`,
    `grid_paper_F_unknown_companion5b_ev_FB_eta_51j`, `grid_paper_F_unknown_coverage_eta_51j`).
* **`thm_grid_partial_51j`** (NOT at the paper's level): `thm_grid_partial_51h` and the round-51j statements whose only
  non-paper inputs are G1' (`hball`) and G2 (`hKunifEta`): thm:jointbeta for ML / REML / profile ML over `Θb × H₁`,
  every closed nonempty `H₁ ⊆ H` (`η₀ ∉ H₁` allowed), paper's norming, no G3
  (`centNuis_jointbeta{,_reml,_prof}_box_paper_cmp_51j`); coverage at the joint estimates
  (`centNuis_jointbeta{,_reml,_prof}_box_paper_coverage_51j`); profile ML with `η₀ ∉ H₁` in the `Δ_h(η*)` form
  (`centNuis_jointbeta_prof_box_paper_{G0,norm0}_51j`, with G3); the reductions with a free comparison point
  (`centNuis_jointbeta{,_reml,_prof}_paper_51d_c51j`, clipped boxes).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`thm:grid`, every clause proved at the paper's level**. -/
theorem thm_grid_paper_all_51j :
    (type_of% @thm_grid_paper_all) ∧
    -- G5: coverage from the information at `(Tₙ, η̂ₙ)`, unknown smoothness
    (type_of% @grid_paper_F_unknown_coverage_est_51j) ∧
    (type_of% @centNuis_infoUnifOn_51j) ∧
    (type_of% @centNuis_infoEquicontOn_51j) ∧
    -- one step and coverage at `η* ≠ η₀`, paper's norming, no G3
    (type_of% @grid_paper_F_unknown_onestep_eta_51j) ∧
    (type_of% @grid_paper_F_unknown_coverage_eta_51j) ∧
    (type_of% @grid_paper_F_unknown_onestep_eta_whittle_51j) ∧
    (type_of% @grid_paper_F_unknown_companion5b_ev_FB_eta_51j) :=
  ⟨thm_grid_paper_all, @grid_paper_F_unknown_coverage_est_51j, @centNuis_infoUnifOn_51j,
    @centNuis_infoEquicontOn_51j, @grid_paper_F_unknown_onestep_eta_51j, @grid_paper_F_unknown_coverage_eta_51j,
    @grid_paper_F_unknown_onestep_eta_whittle_51j, @grid_paper_F_unknown_companion5b_ev_FB_eta_51j⟩

/-- **`thm:grid`, statements with inputs outside the paper**: thm:jointbeta (ML / REML / profile ML) on
the paper's box for every closed nonempty `H₁ ⊆ H`, paper's norming (non-paper: G1' `hball`, G2 `hKunifEta`), coverage
at the joint estimates (same inputs), and the round-51h partial statements. -/
theorem thm_grid_partial_51j :
    (type_of% @thm_grid_partial_51h) ∧
    (type_of% @centNuis_jointbeta_box_paper_cmp_51j) ∧
    (type_of% @centNuis_jointbeta_reml_box_paper_cmp_51j) ∧
    (type_of% @centNuis_jointbeta_prof_box_paper_cmp_51j) ∧
    (type_of% @centNuis_jointbeta_box_paper_coverage_51j) ∧
    (type_of% @centNuis_jointbeta_reml_box_paper_coverage_51j) ∧
    (type_of% @centNuis_jointbeta_prof_box_paper_coverage_51j) ∧
    (type_of% @centNuis_jointbeta_prof_box_paper_G0_51j) ∧
    (type_of% @centNuis_jointbeta_prof_box_paper_norm0_51j) ∧
    (type_of% @centNuis_jointbeta_paper_51d_c51j) ∧
    (type_of% @centNuis_jointbeta_reml_paper_51d_c51j) ∧
    (type_of% @centNuis_jointbeta_prof_paper_51d_c51j) :=
  ⟨thm_grid_partial_51h, @centNuis_jointbeta_box_paper_cmp_51j, @centNuis_jointbeta_reml_box_paper_cmp_51j,
    @centNuis_jointbeta_prof_box_paper_cmp_51j, @centNuis_jointbeta_box_paper_coverage_51j,
    @centNuis_jointbeta_reml_box_paper_coverage_51j, @centNuis_jointbeta_prof_box_paper_coverage_51j,
    @centNuis_jointbeta_prof_box_paper_G0_51j, @centNuis_jointbeta_prof_box_paper_norm0_51j,
    @centNuis_jointbeta_paper_51d_c51j, @centNuis_jointbeta_reml_paper_51d_c51j,
    @centNuis_jointbeta_prof_paper_51d_c51j⟩

end MLEJets.Bridge
