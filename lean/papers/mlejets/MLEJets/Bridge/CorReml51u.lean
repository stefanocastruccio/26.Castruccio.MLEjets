import MLEJets.Bridge.CorReml51t
import MLEJets.Bridge.NoisyRemlStar51u
import MLEJets.Bridge.FarURemlL2_51u
import MLEJets.Bridge.QuRemlFar51u
import MLEJets.Bridge.QuRemlNear51u

/-!
# summary of `cor:reml` (supp/remlbvm.tex l.16-22)

`cor_reml_paper_51u` = `cor_reml_paper_51t` and, new in this round (paper level):

* **measurement error, nuisance fixed at `η* ≠ η₀`** (`thm:part2`(b), `ass:identeps`; remlbvm.tex l.19-21), on every
  design whose information is as large as the model allows (`JetInfoLower`):
  `P1ScoreFamily.noisy_reml_fixed_star_paper_51u` (REML and profile maximisers over `Θ × {η*}`, expansion under every
  `P_ξ`) and `noisy_reml_law_star_paper_51u` (limit `N(0,Γ⁻¹)` under every `P_ξ`). Contiguity at `η*`
  (`thm:lk-main`(c3) for the noisy model) is derived (`mutContig_of_l2_specOn`: spectral and HS fields only), and
  `ass:identeps` is needed only at `η₀`, as in the paper.
* **measurement error, joint nuisance, `ass:identeps` at `η₀` only**: `noisy_reml_joint_eta0_paper_51u`,
  `noisy_reml_law_joint_eta0_paper_51u` (the 51t versions assumed the KL bound on `Θ × H`).
* **quasi-uniform designs, unknown smoothness, far region** (`prop:qureml` via `thm:far-U`(c)):
  `NlBetaFamily.qureml_far_reml_51u`, `qureml_far_prof_51u`: the far half of (U2) for the restricted and the profile
  likelihood (every `ξ`, every level `M`), from the far-region hypotheses of `prop:qumle`; `quSig_bracket` (the
  eigenvalue bracket `[n^{-C}, n^C]` by separation); `qureml_far_data_51u` (all far-region inputs of `thm:far-U`(c):
  far bound of the contrasts, eigenvalue bracket on the far set and at the truth, growth `κₙ/2 - (r₀/2)log(bₙ/aₙ) → ∞`).

`cor_reml_partial_51u` (tools and what remains):

* `MeanData.far_U_c_l2`, `far_U_c_l2_blocks`: `thm:far-U`(c) with (U1) in `L²` form (the reduction for the
  quasi-uniform and noisy branches); `mutContig_of_l2_specOn`; `P1ScoreFamily.noisy_reml_star` (generic norming).
* `NlBetaFamily.prop_qureml_qu_of_nearL2_51u`: `prop:qureml` on quasi-uniform designs (REML and profile, every `ξ`),
  with the far region derived and (U1) for the contrasts as the only input not at paper level.
* Remaining for `prop:qureml` on quasi-uniform designs: (U1) for the contrasts, i.e. the near-region hypotheses of
  `far_U_c_l2` for the compressed contrast representation of `repQ`; the bounded-envelope route of
  `reml_conv_of_l2` fails with unknown smoothness (log envelopes), so an `L⁴` version (as `unifQuadApproxOn_base_L4`
  for the full data) of `lkSupMatWithin_l2`/`lkTailHS_l2` for the contrasts is needed.
* Unknown smoothness with measurement error (`thm:part2`(c)): as in 51t.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`cor:reml`, the clauses proved at paper level** (see the module docstring). -/
theorem cor_reml_paper_51u :
    (type_of% @cor_reml_paper_51t) ∧
      (type_of% @P1ScoreFamily.noisy_reml_fixed_star_paper_51u) ∧
      (type_of% @P1ScoreFamily.noisy_reml_law_star_paper_51u) ∧
      (type_of% @P1ScoreFamily.noisy_reml_joint_eta0_paper_51u) ∧
      (type_of% @P1ScoreFamily.noisy_reml_law_joint_eta0_paper_51u) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.qureml_far_reml_51u) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.qureml_far_prof_51u) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.quSig_bracket) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.qureml_far_data_51u) :=
  ⟨@cor_reml_paper_51t, @P1ScoreFamily.noisy_reml_fixed_star_paper_51u,
    @P1ScoreFamily.noisy_reml_law_star_paper_51u, @P1ScoreFamily.noisy_reml_joint_eta0_paper_51u,
    @P1ScoreFamily.noisy_reml_law_joint_eta0_paper_51u, @MLEJets.NlBeta.NlBetaFamily.qureml_far_reml_51u,
    @MLEJets.NlBeta.NlBetaFamily.qureml_far_prof_51u, @MLEJets.NlBeta.NlBetaFamily.quSig_bracket,
    @MLEJets.NlBeta.NlBetaFamily.qureml_far_data_51u⟩

/-- **`cor:reml`, tools and remaining branches** (see the module docstring). -/
theorem cor_reml_partial_51u :
    (type_of% @cor_reml_partial_51t) ∧
      (type_of% @MLEJets.MeanE.MeanData.far_U_c_l2) ∧
      (type_of% @MLEJets.MeanE.MeanData.far_U_c_l2_blocks) ∧
      (type_of% @MLEJets.MeanE.MeanData.bddBelowP_LA_of_contig) ∧
      (type_of% @mutContig_of_l2_specOn) ∧
      (type_of% @P1ScoreFamily.noisy_reml_star) ∧
      (type_of% @P1ScoreFamily.noisy_reml_joint_eta0) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qureml_qu_of_nearL2_51u) :=
  ⟨@cor_reml_partial_51t, @MLEJets.MeanE.MeanData.far_U_c_l2, @MLEJets.MeanE.MeanData.far_U_c_l2_blocks,
    @MLEJets.MeanE.MeanData.bddBelowP_LA_of_contig, @mutContig_of_l2_specOn, @P1ScoreFamily.noisy_reml_star,
    @P1ScoreFamily.noisy_reml_joint_eta0, @MLEJets.NlBeta.NlBetaFamily.prop_qureml_qu_of_nearL2_51u⟩

end MLEJets.Bridge
