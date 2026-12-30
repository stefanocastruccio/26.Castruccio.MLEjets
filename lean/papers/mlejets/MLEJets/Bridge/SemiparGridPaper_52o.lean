import MLEJets.Bridge.SemiparGridFinal_52e
import MLEJets.Bridge.SemiparGlobalWorking_52i
import MLEJets.Bridge.SemiparGlobalWorkingOS_52i
import MLEJets.Bridge.SemiparGridBvmWorking_52i
import MLEJets.Bridge.SemiparGridBvmProper_52o
import MLEJets.Bridge.SemiparGridPaper_52i

/-!
# `thm:semipar`, grid branches (v) and (vi) at paper level

`supp/semipar.tex`, `thm:semipar`, branches "Theorem `main1`(b) on grids" (v, known smoothness) and "Theorem
`globalmle`" (vi, unknown smoothness), with conclusions under `f_⋆` (the law of the augmented model at the truth
`(η₀,1)`; every statement holds under every `(η,t) ∈ H × [0,1]`, the truth included). Every estimator clause is stated
for the **working** family's own estimator (likelihood, score, information, guard, nuisance prior of the working
model). the same bundle as `semipar_grid_paper_52i`, with the posterior clause in the unconditional form
`BvMLik'` (`semipar_grid_working_bvm_52o`: properness of the posterior and its first moment are proved, not assumed).

Clause → declaration map (all in `MLEJets.Bridge.SemiparGrid52e.HStar`):

| clause | branch (v) (known smoothness) | branch (vi) (unknown smoothness) |
|---|---|---|
| (a) LAN, same `Δₙ`, `Γₙ` | `semipar_grid_lan_52e`, `semipar_grid_score_52e` | `semipar_globalmle_lan_52e` |
| (b) minimax bound `Γₙ⁻¹` | `semipar_grid_lam_truth_52e` (`semipar_grid_lan_52e`) | `semipar_globalmle_lan_52e`, `semipar_globalmle_gridF_52e` |
| (b) attained without `h_⋆` | the (c) rows | the (c) rows |
| (c) ML, nuisance fixed at `η*` | `semipar_grid_working_ML_conv_52e` (`H₁ = {η*}`) | `semipar_globalmle_working_52i` |
| (c) ML, nuisance maximised over `H` | `semipar_grid_working_ML_conv_52e` (`H₁ = H`), `semipar_grid_working_ML_52e` | `semipar_globalmle_working_joint_52i` |
| (c) one-step | `semipar_grid_working_onestep_52e` | `semipar_globalmle_working_onestep_52i` |
| (c) posterior (known smoothness only) | `semipar_grid_working_bvm_52o` (`BvMLik'`) | — (not claimed by the paper) |
| (c) example `Δₙ⁻¹(ϑ̂−ϑ₀) ⇒ N(0,Γ⁻¹)` | the second conjunct of each ML row | idem |

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

namespace SemiparGrid52e

namespace HStar

/-- **`thm:semipar`, grid branches (v) and (vi), paper level**: the clause map of the module docstring;
the posterior clause is unconditional (`BvMLik'`). -/
theorem semipar_grid_paper_52o :
    -- (v)(a)
    (type_of% @semipar_grid_lan_52e) ∧
    (type_of% @semipar_grid_score_52e) ∧
    -- (v)(b)
    (type_of% @semipar_grid_lam_truth_52e) ∧
    -- (v)(c) ML (working estimator; fixed or maximised nuisance)
    (type_of% @semipar_grid_working_ML_conv_52e) ∧
    (type_of% @semipar_grid_working_ML_52e) ∧
    -- (v)(c) one-step (working estimator)
    (type_of% @semipar_grid_working_onestep_52e) ∧
    -- (v)(c) posterior (working likelihood, working nuisance prior; proper, unconditional)
    (type_of% @semipar_grid_working_bvm_52o) ∧
    -- (vi)(a)–(b)
    (type_of% @semipar_globalmle_lan_52e) ∧
    (type_of% @semipar_globalmle_gridF_52e) ∧
    -- (vi)(c) ML (working estimator), nuisance fixed / maximised
    (type_of% @semipar_globalmle_working_52i) ∧
    (type_of% @semipar_globalmle_working_joint_52i) ∧
    -- (vi)(c) one-step (working estimator; pilot and `Î` under the truth)
    (type_of% @semipar_globalmle_working_onestep_52i) ∧
    (type_of% @semipar_globalmle_onestep_truth_52i) :=
  ⟨@semipar_grid_lan_52e, @semipar_grid_score_52e, @semipar_grid_lam_truth_52e,
    @semipar_grid_working_ML_conv_52e, @semipar_grid_working_ML_52e, @semipar_grid_working_onestep_52e,
    @semipar_grid_working_bvm_52o, @semipar_globalmle_lan_52e, @semipar_globalmle_gridF_52e,
    @semipar_globalmle_working_52i, @semipar_globalmle_working_joint_52i, @semipar_globalmle_working_onestep_52i,
    @semipar_globalmle_onestep_truth_52i⟩

end HStar

end SemiparGrid52e

end MLEJets.Bridge
