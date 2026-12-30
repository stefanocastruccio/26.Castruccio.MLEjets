import MLEJets.Bridge.CorRemlLaw51t
import MLEJets.Bridge.CorRemlGridXi51t
import MLEJets.Bridge.RemlConvL2_51t
import MLEJets.Bridge.FarUMean
import MLEJets.Bridge.NoisyReml51t

/-!
# summary of `cor:reml` (supp/remlbvm.tex l.16-22)

`cor_reml_paper_51t` (clauses proved from the paper's hypotheses):

* **no measurement error, known smoothness, any design** (`thm:main1`(b) with `ass:ident`):
  - `cor_reml_paper_F2`: the REML and the profile maximisers, nuisance fixed at `η* ∈ H` or maximised over `H`,
    satisfy `Δₙ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ(η₀)(y - Mξ) + o_P(1)` under every `P_ξ`;
  - `cor_reml_law_paper_51t`: hence, along every subsequence with `Γ_{φk} → Γ ≻ 0`, `Δ⁻¹(ϑ̂-ϑ₀) ⇒ N(0,Γ⁻¹)` under
    every `P_ξ` (measurable `ϑ`-component; regularity not claimed, as in the paper);
* **measurement error, known smoothness** (`thm:part2`(b), `ass:identeps`), on the noisy model with the natural
  norming and the paper's parameter set, on every design whose information is as large as the model allows
  (`JetInfoLower`, the hypotheses of `part2_b_infoeps_51m`):
  - `P1ScoreFamily.noisy_reml_fixed_paper_IE` (nuisance fixed at the truth `η₀`), `noisy_reml_joint_paper_IE`
    (maximised jointly over a compact convex `H ∋ η₀`): REML and profile, expansion under every `P_ξ`;
  - `noisy_reml_law_fixed_paper_IE`, `noisy_reml_law_joint_paper_IE`: limit `N(0,Γ⁻¹)` under every `P_ξ`;
  (quasi-uniform versions without `_IE`;
  (general reduction `MeanData.reml_conv_of_l2`, compression of `noisyRepM` with `P2CovData.l2Rep_intSymb`);
* **unknown smoothness on grids** (`thm:globalmle`, `thm:jointbeta` at the level of `thm:grid`):
  `centNuis_jointbeta_{reml,prof}_box_paper_xi_51t`: REML / profile maximisers over `Θb × H₁` (`H₁ = {η*}` or any
  closed nonempty `H₁ ⊆ H`, in particular `H`), computed from the data `ω + Xξ` for every `ξ`: expansion centred at
  the known-mean score of the noise `ω`, and limit `N(0,Γ⁻¹)` if measurable.

`cor_reml_partial_51t` (the remaining branches, with what is proved and the non-paper inputs left):

* **measurement error, nuisance fixed at a value `η* ≠ η₀`**: `MeanData.reml_conv_of_l2` applies with `H₁ = {η*}`
  given contiguity of the noisy laws at `η*` (the image of (c3) for the noisy model), not available for the noisy
  model (also absent from the noisy ML results, which fix the nuisance at the truth).
* **unknown smoothness on quasi-uniform designs** (`prop:qureml`): skeleton `prop_qureml` (inputs `LikThmMeanCentred`,
  `AllHyp` on the near region, the far bound of the restricted/profile criterion) and the concrete far reduction
  `MeanData.far_U_c_concrete`; the contrast version of the `prop:qumle` chain (51k-51o) is not done.
* **unknown smoothness with measurement error** (`thm:part2`(c)): not formalised beyond `thm:part2`(c) itself (example
  family only).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`cor:reml`, the clauses proved at paper level** (see the module docstring). -/
theorem cor_reml_paper_51t :
    (type_of% @cor_reml_paper_F2) ∧
      (type_of% @cor_reml_law_paper_51t) ∧
      (type_of% @P1ScoreFamily.noisy_reml_fixed_paper_IE) ∧
      (type_of% @P1ScoreFamily.noisy_reml_joint_paper_IE) ∧
      (type_of% @P1ScoreFamily.noisy_reml_law_fixed_paper_IE) ∧
      (type_of% @P1ScoreFamily.noisy_reml_law_joint_paper_IE) ∧
      (type_of% @centNuis_jointbeta_reml_box_paper_xi_51t) ∧
      (type_of% @centNuis_jointbeta_prof_box_paper_xi_51t) :=
  ⟨@cor_reml_paper_F2, @cor_reml_law_paper_51t, @P1ScoreFamily.noisy_reml_fixed_paper_IE,
    @P1ScoreFamily.noisy_reml_joint_paper_IE, @P1ScoreFamily.noisy_reml_law_fixed_paper_IE,
    @P1ScoreFamily.noisy_reml_law_joint_paper_IE, @centNuis_jointbeta_reml_box_paper_xi_51t,
    @centNuis_jointbeta_prof_box_paper_xi_51t⟩

/-- **`cor:reml`, the remaining branches** (see the module docstring): the general REML/profile reduction for
covariance data with an `L²` representation of the contrasts (needs contiguity at `η*` for the noisy branch with the
nuisance fixed away from the truth), the skeleton `prop:qureml` and the concrete far reduction (quasi-uniform
branch). -/
theorem cor_reml_partial_51t :
    (type_of% @MLEJets.MeanE.MeanData.reml_conv_of_l2) ∧
      (type_of% @MLEJets.MeanE.MeanData.hrate_of_contrBounds) ∧
      (type_of% @GaussianLean.Skeleton.LK.prop_qureml) ∧
      (type_of% @MLEJets.MeanE.MeanData.far_U_c_concrete) :=
  ⟨@MLEJets.MeanE.MeanData.reml_conv_of_l2, @MLEJets.MeanE.MeanData.hrate_of_contrBounds,
    @GaussianLean.Skeleton.LK.prop_qureml, @MLEJets.MeanE.MeanData.far_U_c_concrete⟩

end MLEJets.Bridge
