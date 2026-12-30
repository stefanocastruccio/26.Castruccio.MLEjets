import MLEJets.Bridge.GridGlobalMleXi51aa
import MLEJets.Bridge.QuRemlLaw51aa

/-!
# `cor:reml` summary

`MLEJets.Bridge.cor_reml_partial_51aa`: `cor_reml_partial_51y` together with

* `centNuis_globalmle_reml_xi_51aa`, `centNuis_globalmle_prof_xi_51aa`: grids, nuisance held at `η*` under
  `thm:globalmle`'s own conditions, norming `Δ_h(η₀)`, for every mean `ξ`;
* `NlBetaFamily.prop_qureml_law_paper_51aa`: the limit law `N(0,Γ⁻¹)` on quasi-uniform designs, every `ξ`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`cor:reml`**: `cor_reml_partial_51y`, the every-`ξ` grid theorems with the nuisance held at `η*`
under `thm:globalmle`'s own hypotheses (REML, profile), and the quasi-uniform limit law. -/
theorem cor_reml_partial_51aa :
    (type_of% @cor_reml_partial_51y) ∧
      (type_of% @centNuis_globalmle_reml_xi_51aa) ∧
      (type_of% @centNuis_globalmle_prof_xi_51aa) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qureml_law_paper_51aa) :=
  ⟨@cor_reml_partial_51y, @centNuis_globalmle_reml_xi_51aa, @centNuis_globalmle_prof_xi_51aa,
    @MLEJets.NlBeta.NlBetaFamily.prop_qureml_law_paper_51aa⟩

end MLEJets.Bridge
