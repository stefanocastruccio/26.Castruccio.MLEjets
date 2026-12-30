import MLEJets.Bridge.CorReml51v
import MLEJets.Bridge.QuRemlK51x
import MLEJets.Bridge.TraceNormCompress51x

/-!
# summary of `cor:reml` (supp/remlbvm.tex l.16-22), `prop:qureml` at paper level

`cor_reml_partial_51x` = `cor_reml_partial_51v` and, new in this round (`prop:qureml` on quasi-uniform designs with
unknown smoothness, supp/part1.tex l.687-694):

* `NlBetaFamily.repQL2_joint`: the joint-derivative inputs of `tailHSBody_nuis_L4` for `repQ`'s `L²` representation
  (exported from the body of `lkTailHS_repQ_nuis`);
* `NlBetaFamily.prop_qureml_qu_paper_51x_rem`: `prop:qureml` with `R := repQL2`, all `L⁴` hypotheses derived from
  the paper-level data of `nlbetaN_near_paper`; inputs (K) at `η₀` and `ContrNuisRem`;
* `NlBetaFamily.hK_qlow_51x`, `hK_ball_51x`, **`hK_repQ_paper_51x`**: (K) at `η₀` for `repQ` at paper level
  (`ass:F`(iii), `ass:nlbeta`(iv));
* **`NlBetaFamily.prop_qureml_eta0_paper_51x`**: `prop:qureml` for `H₁ = {η₀}` with no non-paper input;
* **`NlBetaFamily.prop_qureml_qu_paper_51x`**: general closed `H₁`, the one named input `ContrNuisRem` on `H₁`;
* `sum_abs_eigenvalues_compress_le` (with `colSq_le_one`): `tr|QMQᵀ| ≤ tr|M|` for `QQᵀ = 1` (the trace-norm step of
  the contrast nuisance remainder).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`cor:reml`, tools and remaining branches** (see the module docstring). -/
theorem cor_reml_partial_51x :
    (type_of% @cor_reml_partial_51v) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.repQL2_joint) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qureml_qu_paper_51x_rem) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qureml_eta0_paper_51x_K) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.hK_repQ_paper_51x) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qureml_eta0_paper_51x) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qureml_qu_paper_51x) ∧
      (type_of% @sum_abs_eigenvalues_compress_le) :=
  ⟨@cor_reml_partial_51v, @MLEJets.NlBeta.NlBetaFamily.repQL2_joint,
    @MLEJets.NlBeta.NlBetaFamily.prop_qureml_qu_paper_51x_rem,
    @MLEJets.NlBeta.NlBetaFamily.prop_qureml_eta0_paper_51x_K, @MLEJets.NlBeta.NlBetaFamily.hK_repQ_paper_51x,
    @MLEJets.NlBeta.NlBetaFamily.prop_qureml_eta0_paper_51x, @MLEJets.NlBeta.NlBetaFamily.prop_qureml_qu_paper_51x,
    @sum_abs_eigenvalues_compress_le⟩

end MLEJets.Bridge
