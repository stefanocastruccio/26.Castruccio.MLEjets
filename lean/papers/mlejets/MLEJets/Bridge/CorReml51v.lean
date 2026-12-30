import MLEJets.Bridge.CorReml51u
import MLEJets.Bridge.QuRemlL4_51v

/-!
# summary of `cor:reml` (supp/remlbvm.tex l.16-22), contrasts through the `L⁴` route

`cor_reml_partial_51v` = `cor_reml_partial_51u` and, new in this round (`prop:qureml` on quasi-uniform designs with
unknown smoothness, supp/part1.tex l.687-694):

* `MeanData.reml_conv_of_d3`, `MeanData.far_U_c_d3`: REML / profile likelihood (and `thm:far-U`(c)) from (d3) and the
  Hilbert–Schmidt far bound of the contrast data, with no envelope condition;
* `L2Rep.tailHSBody_contr_L4`, `L2Rep.hF4_contr_L4`: the far bound of the contrasts from the unbounded-envelope
  hypotheses of the full-data representation (`tailHSBody_nuis_L4` on the compression);
* `L2Rep.unifQuadApproxOn_contr_base_L4` (with `regL4_contr`, `hF2_contr_int`, `localM_contr_L4`): (d3) at `η₀` of
  the contrasts; `unifQuadApproxOn_of_base_rem`, `ContrNuisRem`, `contrNuisRem_singleton`: (d3) on `H₁`;
* `remlOpCond_of_l2_L4`: `lem:remlfin`'s matrix condition with unbounded envelopes;
* `klM_contr_lower`: (K) for the contrasts from (K) for the full data (`klPart_compress_ge`);
* `L2Rep.quad_Eη_sub_le_L4`, `MeanData.dAdm_Dpr_ev_L4`: admissibility of the profile correction from (F2) on `H`
  (no uniformly small envelopes); `L2Rep.intSymb_dr_of_localM`;
* **`NlBetaFamily.prop_qureml_qu_of_contrL4_51v`**: `prop:qureml` on quasi-uniform designs (REML and profile
  maximisers over `{ϑ(n,u) ∈ Θₙ} × H₁`, every `ξ`), far region derived, contiguity derived from `QuNuisSB`,
  `lem:remlfin` derived, `Dpr` admissibility derived, (d3) at `η₀` / far bound / KL of the contrasts derived from
  `L⁴` hypotheses of a full-data representation; `prop_qureml_qu_eta0_contrL4_51v`: the case `H₁ = {η₀}` (remainder
  discharged). Remaining inputs: those `L⁴` hypotheses for the concrete `repQ` at the paper's rates (verified inside
  the `prop:qumle` chain from `AllHyp`, not exported at paper level), the contrast nuisance remainder `ContrNuisRem`
  on `H₁` (general `H₁`), (K) of the full data on the near region × `H'`, `EigBdd`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`cor:reml`, tools and remaining branches** (see the module docstring). -/
theorem cor_reml_partial_51v :
    (type_of% @cor_reml_partial_51u) ∧
      (type_of% @MLEJets.MeanE.MeanData.reml_conv_of_d3) ∧
      (type_of% @MLEJets.MeanE.MeanData.far_U_c_d3) ∧
      (type_of% @L2Rep.tailHSBody_contr_L4) ∧
      (type_of% @L2Rep.unifQuadApproxOn_contr_base_L4) ∧
      (type_of% @unifQuadApproxOn_of_base_rem) ∧
      (type_of% @contrNuisRem_singleton) ∧
      (type_of% @remlOpCond_of_l2_L4) ∧
      (type_of% @klM_contr_lower) ∧
      (type_of% @L2Rep.quad_Eη_sub_le_L4) ∧
      (type_of% @MLEJets.MeanE.MeanData.dAdm_Dpr_ev_L4) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qureml_qu_of_contrL4_51v) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qureml_qu_eta0_contrL4_51v) :=
  ⟨@cor_reml_partial_51u, @MLEJets.MeanE.MeanData.reml_conv_of_d3, @MLEJets.MeanE.MeanData.far_U_c_d3,
    @L2Rep.tailHSBody_contr_L4, @L2Rep.unifQuadApproxOn_contr_base_L4, @unifQuadApproxOn_of_base_rem,
    @contrNuisRem_singleton, @remlOpCond_of_l2_L4, @klM_contr_lower, @L2Rep.quad_Eη_sub_le_L4,
    @MLEJets.MeanE.MeanData.dAdm_Dpr_ev_L4, @MLEJets.NlBeta.NlBetaFamily.prop_qureml_qu_of_contrL4_51v,
    @MLEJets.NlBeta.NlBetaFamily.prop_qureml_qu_eta0_contrL4_51v⟩

end MLEJets.Bridge
