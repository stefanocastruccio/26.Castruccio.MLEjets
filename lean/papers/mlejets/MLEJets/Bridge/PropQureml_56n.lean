import MLEJets.Bridge.CorRemlPaper_55j

/-!
# `prop:qureml` (REML and profile likelihood with unknown smoothness), the bundle

Unknown mean `Mξ`, `M` of full rank; REML and profile likelihood; every `ξ`.

| clause | declaration |
|---|---|
| quasi-uniform designs, the expansion of `prop:qumle`, `H₁ ⊆ H` closed (`{η*}` and `H` included) | `prop_qureml_paper_51y`; limit law `prop_qureml_law_paper_51aa` |
| measurement error, the expansion of `prop:nlbeta`(c), both design classes, `H₁ = H` or `{η*}` | `nlbeta_reml_jointH_paper_55f`, `nlbeta_prof_jointH_paper_55f` |
| grids, `thm:globalmle`, no nuisance | `grid_paper_globalmle_unknown_box_reml`, `grid_paper_globalmle_unknown_box_prof` |
| grids, `thm:globalmle`, nuisance held at `η*`, under every `P_{ϑ₀,η}` | `GlobalMLER55j.centNuis_globalmle_reml_paper_55j`, `GlobalMLER55j.centNuis_globalmle_prof_paper_55j` |
| hypotheses with noise consistent | `R55b.famWP_reml_intercept_55b`, `R55f.famWP_stack_reml_intercept_55f` |
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MLEJets.NlBeta MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge.R55b MLEJets.Bridge.R55f

/-- **`prop:qureml`**; clause map in the module docstring. -/
theorem prop_qureml_bundle_56n :
    ((type_of% @prop_qureml_paper_51y) ∧ (type_of% @prop_qureml_law_paper_51aa)) ∧
    ((type_of% @nlbeta_reml_jointH_paper_55f) ∧ (type_of% @nlbeta_prof_jointH_paper_55f)) ∧
    ((type_of% @grid_paper_globalmle_unknown_box_reml) ∧ (type_of% @grid_paper_globalmle_unknown_box_prof) ∧
      (type_of% @GlobalMLER55j.centNuis_globalmle_reml_paper_55j) ∧
      (type_of% @GlobalMLER55j.centNuis_globalmle_prof_paper_55j)) ∧
    ((type_of% @famWP_reml_intercept_55b) ∧ (type_of% @famWP_stack_reml_intercept_55f)) :=
  ⟨⟨@prop_qureml_paper_51y, @prop_qureml_law_paper_51aa⟩,
    ⟨@nlbeta_reml_jointH_paper_55f, @nlbeta_prof_jointH_paper_55f⟩,
    ⟨@grid_paper_globalmle_unknown_box_reml, @grid_paper_globalmle_unknown_box_prof,
      @GlobalMLER55j.centNuis_globalmle_reml_paper_55j, @GlobalMLER55j.centNuis_globalmle_prof_paper_55j⟩,
    ⟨@famWP_reml_intercept_55b, @famWP_stack_reml_intercept_55f⟩⟩

end MLEJets.Bridge
