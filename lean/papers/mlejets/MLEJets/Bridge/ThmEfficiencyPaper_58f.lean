import MLEJets.Bridge.EfficiencyAbstract_58f
import MLEJets.Bridge.QumleLaw_58f
import MLEJets.Bridge.LkMainWitness_57e
import MLEJets.Bridge.CoverageBundle_57f
import MLEJets.Bridge.GridnoiseBundle_57n
import MLEJets.Bridge.CorRemlPaper_55j
import MLEJets.Bridge.GridThmGridPaperFinal_51m

/-!
# main-text `thm:efficiency` (Theorem 1), the bundle

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MLEJets.NlBeta MLEJets.NlBeta.NlBetaFamily

/-- **Main-text `thm:efficiency`** (`sections/efficiency.tex`; precise form `supp/tool_lik.tex`, `sec:lk-mainthm`).

**The theorem itself, one statement under (R1)-(R6)**: `thm_efficiency_abstract_58f` (hypotheses of `thm:lk-main`): the bound (a), mean squared
error included; one step (b) with `eq:clt`, attainment, standard errors and coverage; maximum likelihood (c) with the same; REML and profile
with an unknown linear mean. It composes `thm_lk_main_paper_57e` and `RvL2.lk_main_bounds`.

**The theorem in every setting of the paper, from the assumptions of that setting:**

| setting | (a) the bound | (b) one step, `eq:clt` | (b) standard errors, coverage | (c) maximum likelihood, nuisance fixed or joint |
|---|---|---|---|---|
| any design, smoothness known (`thm:main1`(b)) | `genlan_paper_LAM'`, `efficiency_paper_mse` | `genlan_paper_LAM'` | `genlan_secov_57f`, `genlan_onestep_secov_57f`, `genmle_secov_57f` | `genmle_paper_F5_attains` |
| any design, smoothness unknown (`thm:main1`(c)) | `main1c_secov_paper_57f` (field `minimax` of `Main1c_56p`) | the same (`onestep`, `onestepExact`) | the same (`SECov_57f`) | designs evenly spread (`prop:qumle`): expansion `prop_qumle_local_51s`; `eq:clt` and attainment `prop_qumle_law_58f`, `prop_qumle_local_law_58f` |
| grids, no noise, smoothness known or unknown (`thm:grid`) | `thm_grid_paper_final_51m` | the same | the same | the same |
| noise, smoothness known (`thm:part2`(b)) | `part2_b_lamMin_lin_55i` | `part2_b_onestep_lin_55i` | `part2_b_secov_57f` | `part2_b_ml_lin_55i` |
| grids, noise, smoothness known (`thm:gridnoise`) | `RvK2.thm_gridnoise_bundle` | the same | the same | the same |
| noise, smoothness unknown (`thm:part2`(c)) | `thm_part2_c_paper_55i` | the same (`EffAt_55a`) | `eff_coverage_56n` | `thm_part2_c_paper_55i` |

* Non-vacuity of the abstract form: `lkFull_witness_57e`; each setting has the witness of its own row.
* (a), "mean squared error of any combination": `LamMinimaxAt.mse` turns each `LamMinimaxAt` of the table into that form.
* (c), last sentence, unknown linear mean, REML and profile likelihood, every setting: `cor_reml_paper_55j`.
* "suppose `Γ_n` converges to a nonsingular `Γ`": the limit laws are stated along every subsequence with `Γ_n → Γ`; such subsequences exist
  (first conjunct of `thm_efficiency_abstract_58f`).
* `prop:qumle`: `P₀` is the law at the true `(ϑ₀,η₀)`; `H₁` is any closed nonempty subset of `H`: `{η*}` is the nuisance fixed, `H` the nuisance
  maximised jointly. In the no-noise setting with the smoothness unknown the first coordinate is the leading coefficient at the design
  frequency; the raw coordinates are `rawParam`.
* The condition "parameter values far from the truth fit clearly worse" ((R6), `ass:ident`, `ass:identeps`) is a hypothesis of (c) when the
  smoothness is known, as in the paper, and is derived when it is unknown (`prop:qumle`, `thm:part2`(c)). -/
theorem thm_efficiency_paper_58f :
    -- the theorem under (R1)-(R6)
    ((type_of% @thm_efficiency_abstract_58f) ∧ (type_of% @thm_lk_main_paper_57e) ∧ (type_of% @RvL2.lk_main_bounds) ∧
      (type_of% @LamMinimaxAt.mse) ∧ (type_of% @MLEJets.Bridge.Wit57e.lkFull_witness_57e)) ∧
    -- any design, smoothness known
    ((type_of% @genlan_paper_LAM') ∧ (type_of% @efficiency_paper_mse) ∧ (type_of% @genmle_paper_F5_attains)) ∧
    -- any design, smoothness unknown
    ((type_of% @MLEJets.NlBeta.RevS.main1c_secov_paper_57f) ∧ (type_of% @NlBetaLocal.prop_qumle_local_51s) ∧
      (type_of% @NlBetaFamily.prop_qumle_law_58f) ∧ (type_of% @NlBetaLocal.prop_qumle_local_law_58f)) ∧
    -- grids
    (type_of% @thm_grid_paper_final_51m) ∧
    -- noise, smoothness known; noisy grids
    ((type_of% @P1ScoreFamily.part2_b_lamMin_lin_55i) ∧ (type_of% @P1ScoreFamily.part2_b_onestep_lin_55i) ∧
      (type_of% @P1ScoreFamily.part2_b_ml_lin_55i) ∧ (type_of% @RvK2.thm_gridnoise_bundle)) ∧
    -- noise, smoothness unknown
    ((type_of% @NlBetaFamily.thm_part2_c_paper_55i) ∧ (type_of% @NlBetaFamily.eff_coverage_56n)) ∧
    -- standard errors and coverage on general designs, and with noise and known smoothness
    (type_of% @efficiency_b_coverage_paper_57f) ∧
    -- unknown mean
    (type_of% @cor_reml_paper_55j) :=
  ⟨⟨@thm_efficiency_abstract_58f, @thm_lk_main_paper_57e, @RvL2.lk_main_bounds, @LamMinimaxAt.mse, @MLEJets.Bridge.Wit57e.lkFull_witness_57e⟩,
    ⟨@genlan_paper_LAM', @efficiency_paper_mse, @genmle_paper_F5_attains⟩,
    ⟨@MLEJets.NlBeta.RevS.main1c_secov_paper_57f, @NlBetaLocal.prop_qumle_local_51s, @NlBetaFamily.prop_qumle_law_58f,
      @NlBetaLocal.prop_qumle_local_law_58f⟩,
    @thm_grid_paper_final_51m,
    ⟨@P1ScoreFamily.part2_b_lamMin_lin_55i, @P1ScoreFamily.part2_b_onestep_lin_55i, @P1ScoreFamily.part2_b_ml_lin_55i,
      @RvK2.thm_gridnoise_bundle⟩,
    ⟨@NlBetaFamily.thm_part2_c_paper_55i, @NlBetaFamily.eff_coverage_56n⟩, @efficiency_b_coverage_paper_57f, @cor_reml_paper_55j⟩

end MLEJets.Bridge
