import MLEJets.Bridge.CoverageModels_57f
import MLEJets.Bridge.CoverageNoisy_57f

/-!
# last sentence of `thm:efficiency`(b), the settings that were missing

"Standard errors from the Fisher information at the estimate are asymptotically correct, so the confidence intervals have the nominal
coverage" (`sections/efficiency.tex`). Every clause is `SECov_57f`:

* `consistent`: the information at the estimate minus the information at the truth tends to zero in probability;
* `se`: for every `b_n ≠ 0`, estimated standard error of `b_n·ϑ` over the one from `Γ_n` tends to one in probability;
* `cover`: `P(|b_n·T_n| ≤ z ŝe) → N(0,1)([-z,z])`;
* `coord`: the same for each coordinate of `ϑ = ϑ₀ + B_n u`, `B_n` invertible for large `n` (the original scale).

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

/-- **`thm:efficiency`(b), standard errors and coverage.** Data under any `P_{ϑ₀,η}`, nuisance in the standard errors held at any `η*`.

| setting | estimator | declaration |
|---|---|---|
| (i) any design, no noise, smoothness known (`thm:genlan`) | any efficient estimator, original scale included | `genlan_secov_57f` |
| (i) | one step | `genlan_onestep_secov_57f` |
| (i) (`thm:genmle`) | maximum likelihood, nuisance fixed or joint | `genmle_secov_57f` |
| (ii) any design, no noise, smoothness unknown (`thm:main1`(c)) | any efficient estimator, raw coordinates included | `main1c_secov_paper_57f` |
| (iii) measurement error, smoothness known (`thm:part2`(b)) | any efficient estimator (one step, ML), original scale included | `part2_b_secov_57f` |

The generic step: `coverage_lin_57f`, `coverage_reparam_57f`, `se_ratio_57f`. The remaining settings (grids; noise with unknown smoothness)
have their own coverage theorems, see the bundle of `thm:efficiency`. -/
theorem efficiency_b_coverage_paper_57f :
    (type_of% @genlan_secov_57f) ∧ (type_of% @genlan_onestep_secov_57f) ∧ (type_of% @genmle_secov_57f) ∧
    (type_of% @MLEJets.NlBeta.RevS.main1c_secov_paper_57f) ∧ (type_of% @P1ScoreFamily.part2_b_secov_57f) :=
  ⟨@genlan_secov_57f, @genlan_onestep_secov_57f, @genmle_secov_57f, @MLEJets.NlBeta.RevS.main1c_secov_paper_57f,
    @P1ScoreFamily.part2_b_secov_57f⟩

end MLEJets.Bridge
