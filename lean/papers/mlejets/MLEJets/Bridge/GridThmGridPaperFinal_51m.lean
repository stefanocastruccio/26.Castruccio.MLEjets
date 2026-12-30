import MLEJets.Bridge.GridThmGridPaperFull_51l
import MLEJets.Bridge.GridUnknownOneStepU_51m
import MLEJets.Bridge.GridCentNuisCoverageU_51j

/-!
# Main-text `thm:grid`: final bundle after review gap G-1

**`thm_grid_paper_final_51m`** = `thm_grid_paper_full_51l` ∧ the unknown-smoothness one-step and coverage clauses
restated on the UNCLIPPED model `centNuisCovU` (review gap G-1, `GridUnknownOneStepU_51m.lean`):

* `grid_paper_F_unknown_onestep_U_51m` (any pilot, any `η* ∈ H`, any admissible `Î`) — supersedes
  `grid_paper_F_unknown` (b) and `grid_paper_F_unknown_onestep_eta_51j`;
* `grid_paper_F_unknown_onestep_U_exact_51m` (`Î = I_h(ũ,η*)`);
* `grid_paper_F_unknown_onestep_U_whittle_51m` (paper's norming `Δ_h(η₀)`, `Î` exact or the Whittle information of the
  true model) — supersedes `grid_paper_F_unknown_onestep_eta_whittle_51j`;
* `grid_paper_F_unknown_companion5b_U_51m` (one step from the Thm 5(b) companion pilot with fallback) — supersedes
  `grid_paper_F_unknown_companion5b_ev_FB` and `..._FB_eta_51j`;
* `grid_paper_F_unknown_coverage_U_51m` (standard errors from the true information at `(Tₙ, η*)`, every `η* ∈ H`) —
  supersedes `grid_paper_F_unknown_coverage` and `grid_paper_F_unknown_coverage_eta_51j`;
* `grid_paper_F_unknown_coverage_est_U_51j` — supersedes
  `grid_paper_F_unknown_coverage_est_51j`;
* `centNuisCovU_QM_eq`, `centPilot5bFB_OP_evU` (data law and pilot tightness are model-independent).

The clipped versions inside `thm_grid_paper_full_51l` are superseded (kept only because the bundle is reused).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`thm:grid`, final**: every clause at the paper's level, the unknown-smoothness one-step and
coverage clauses on the unclipped (true) model. -/
theorem thm_grid_paper_final_51m :
    (type_of% @thm_grid_paper_full_51l) ∧
    (type_of% @grid_paper_F_unknown_onestep_U_51m) ∧
    (type_of% @grid_paper_F_unknown_onestep_U_exact_51m) ∧
    (type_of% @grid_paper_F_unknown_onestep_U_whittle_51m) ∧
    (type_of% @grid_paper_F_unknown_companion5b_U_51m) ∧
    (type_of% @grid_paper_F_unknown_coverage_U_51m) ∧
    (type_of% @grid_paper_F_unknown_coverage_est_U_51j) ∧
    (type_of% @centNuisCovU_QM_eq) ∧
    (type_of% @centPilot5bFB_OP_evU) :=
  ⟨thm_grid_paper_full_51l, @grid_paper_F_unknown_onestep_U_51m, @grid_paper_F_unknown_onestep_U_exact_51m,
    @grid_paper_F_unknown_onestep_U_whittle_51m, @grid_paper_F_unknown_companion5b_U_51m,
    @grid_paper_F_unknown_coverage_U_51m, @grid_paper_F_unknown_coverage_est_U_51j, @centNuisCovU_QM_eq,
    @centPilot5bFB_OP_evU⟩

end MLEJets.Bridge
