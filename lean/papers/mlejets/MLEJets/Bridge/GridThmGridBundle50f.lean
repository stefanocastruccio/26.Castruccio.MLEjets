import MLEJets.Bridge.GridThmGridBundle50e
import MLEJets.Bridge.GridProjEtaReml50f
import MLEJets.Bridge.GridCoverageEstGrid50f
import MLEJets.Bridge.RemlBvmMainConv50f
import MLEJets.Bridge.GridPaperFUnifiedMLConv50f

/-!
# `thm:grid`: the bundle after 50f

**`thm_grid_general_bundle_50f`**: `thm_grid_general_bundle_50e` together with

* review gap 6 closed for every compact convex nuisance set (no interior point, e.g. a segment): the measurable
  derivative fields in the directions of `H` (`P3FoldModelAB.measurable_DfG_dir`), the projected density
  `P3AssNJHg.projEta` / `projEta_measD`, and known smoothness ML / REML / profile ML with only `Convex ℝ H`
  (`P3FoldModelABH.grid_paper_F_known_ML_conv`, `P3FoldModelABH.grid_paper_F_known_ML_REML_conv`), BvM for the full
  and the restricted likelihood (`P3FoldModelABH.P3_thm_bvm_H_conv`, `P3FoldModelABH.P3_thm_bvm_reml_H_conv`), the
  main-text no-noise REML/BvM statement (`reml_bvm_noNoise_main_conv`) and the one-family statements
  (`grid_paper_F_unified_ML_conv`, `grid_paper_F_unified_ML_global_conv`);
* standard errors from the information at an estimated nuisance `η̂ₙ ∈ H` (`P3Model.infoUnifOn_of_equicont`,
  `P3Model.studentized_coverage_est`) and, for known smoothness, at the joint ML estimate
  and the joint REML / profile-ML estimates (`P3FoldModelABH.grid_paper_F_known_ML_coverage_est`,
  `P3FoldModelABH.grid_paper_F_known_REML_prof_coverage_est`), with the equicontinuity input `InfoEquicontOn`, which
  is not in the paper.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`thm:grid`, bundle 50f**: see the module docstring. -/
theorem thm_grid_general_bundle_50f :
    (type_of% @thm_grid_general_bundle_50e) ∧
    (type_of% @P3FoldModelAB.measurable_DfG_dir) ∧
    (type_of% @P3AssNJHg.projEta) ∧
    (type_of% @P3AssNJHg.projEta_measD) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_ML_conv) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_ML_REML_conv) ∧
    (type_of% @P3FoldModelABH.P3_thm_bvm_H_conv) ∧
    (type_of% @P3FoldModelABH.P3_thm_bvm_reml_H_conv) ∧
    (type_of% @reml_bvm_noNoise_main_conv) ∧
    (type_of% @grid_paper_F_unified_ML_conv) ∧
    (type_of% @grid_paper_F_unified_ML_global_conv) ∧
    (type_of% @P3Model.infoUnifOn_of_equicont) ∧
    (type_of% @P3Model.studentized_coverage_est) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_ML_coverage_est) ∧
    (type_of% @P3FoldModelABH.grid_paper_F_known_REML_prof_coverage_est) :=
  ⟨thm_grid_general_bundle_50e, @P3FoldModelAB.measurable_DfG_dir, @P3AssNJHg.projEta, @P3AssNJHg.projEta_measD,
    @P3FoldModelABH.grid_paper_F_known_ML_conv, @P3FoldModelABH.grid_paper_F_known_ML_REML_conv,
    @P3FoldModelABH.P3_thm_bvm_H_conv, @P3FoldModelABH.P3_thm_bvm_reml_H_conv, @reml_bvm_noNoise_main_conv,
    @grid_paper_F_unified_ML_conv, @grid_paper_F_unified_ML_global_conv,
    @P3Model.infoUnifOn_of_equicont, @P3Model.studentized_coverage_est,
    @P3FoldModelABH.grid_paper_F_known_ML_coverage_est, @P3FoldModelABH.grid_paper_F_known_REML_prof_coverage_est⟩

end MLEJets.Bridge
