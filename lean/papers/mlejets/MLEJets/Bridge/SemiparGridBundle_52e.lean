import MLEJets.Bridge.SemiparGridConv_52e
import MLEJets.Bridge.SemiparGlobalJoint_52e

/-!
# `thm:semipar`, grid branches (v) and (vi): the bundle

`supp/semipar.tex`, `thm:semipar`, branches "Theorem `main1`(b) on grids" (v, known smoothness) and "Theorem
`globalmle`" (vi, unknown smoothness), through the augmented family `f_{ϑ,η}(1 + t h_⋆)` (`HStar.aug`, `augLS`).

**`semipar_grid_F_52e`**:

* (v)(a) LAN at every `(η,t) ∈ H × [0,1]` with the working norming and limit (`semipar_grid_lan_52e`) and the score /
  contiguity transfer (`semipar_grid_score_52e`);
* (v)(b) the local asymptotic minimax bound at the truth (`semipar_grid_lam_truth_52e`);
* (v)(c) the **working** ML with the nuisance in any closed `H₁ ⊆ H` (`{η*}`, `H`) under the truth
  (`semipar_grid_working_ML_conv_52e`; with `int H ≠ ∅`: `semipar_grid_working_ML_52e`), the **working** one-step
  estimator (`semipar_grid_working_onestep_52e`), the posterior with nuisance prior on `H₁ ⊆ H × [0,1]`
  (`semipar_grid_bvm_52e`);
* (vi)(c) ML with the nuisance fixed (`semipar_globalmle_52e`) or maximised over any closed `H₁ ⊆ H × [0,1]`
  (`semipar_globalmle_joint_52e`), and the one-step estimator (`semipar_globalmle_onestep_52e`), under every
  `(η,t)`, in particular the truth.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

namespace HStar

/-- **`thm:semipar`, grid branches (v) and (vi): the bundle**. -/
theorem semipar_grid_F_52e :
    (type_of% @semipar_grid_lan_52e) ∧
    (type_of% @semipar_grid_score_52e) ∧
    (type_of% @semipar_grid_lam_truth_52e) ∧
    (type_of% @semipar_grid_working_ML_conv_52e) ∧
    (type_of% @semipar_grid_working_ML_52e) ∧
    (type_of% @semipar_grid_working_onestep_52e) ∧
    (type_of% @semipar_grid_bvm_52e) ∧
    (type_of% @semipar_globalmle_52e) ∧
    (type_of% @semipar_globalmle_joint_52e) ∧
    (type_of% @semipar_globalmle_onestep_52e) :=
  ⟨@semipar_grid_lan_52e, @semipar_grid_score_52e, @semipar_grid_lam_truth_52e,
    @semipar_grid_working_ML_conv_52e, @semipar_grid_working_ML_52e, @semipar_grid_working_onestep_52e,
    @semipar_grid_bvm_52e, @semipar_globalmle_52e, @semipar_globalmle_joint_52e, @semipar_globalmle_onestep_52e⟩

end HStar

end SemiparGrid52e

end MLEJets.Bridge
