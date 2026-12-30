import MLEJets.Bridge.CorRemlPartial52b
import MLEJets.Bridge.RemlAffKFix0_53f
import MLEJets.Bridge.RemlAffKFix0Paper_53f
import MLEJets.Bridge.RemlAffKJoint_53f

/-!
# `cor:reml` summary (clause F, affine-link Matérn model)

`MLEJets.Bridge.R53f.cor_reml_partial_53f` = `cor_reml_partial_52b` ∧ the clause-F results for the
affine-link Matérn model `affModelK` (unknown smoothness, measurement error, `σ_ε²` over the paper's compact `S`
through the raw parameter set `Θr`).

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge.R53f

open MLEJets.NlBetaW

/-- **`cor:reml`**: `cor_reml_partial_52b` together with the clause-F statements (unknown smoothness with
measurement error) for the affine-link Matérn model `MLEJets.NlBetaW.affModelK`:

1. **`affK_reml_fix0_full_53f`, `affK_reml_law_fix0_full_53f`**: REML and profile with the nuisance fixed at the
   truth, every `ξ`, expansion and limit law `N(0,Γ⁻¹)`, maximisation over the paper's raw `Θ × S` (`σ_ε²` over a
   compact `S`), `d ≤ 3`, prop:nlorders designs, `a` `C¹` near `η₀`, regressors of full rank, contrasts spanning
   `ker Xᵀ`. **No named input**: (d3) of the contrasts at `η₀`, `lem:remlfin`, (K) of the contrasts, `EigBdd`,
   `TailHSBody` of the contrasts (from the 52j covariance-level data by the compression `trace_compress_53f`),
   admissibility of the profile term, and the far region of the contrasts (block data of 53a with
   `farDensProb_contrast_tendsto_of_blocks`, eigenvalue bracket `[slo, KₙC + shi]`) are all derived.
   `affK_reml_fix0_paper_s_53f`, `affK_reml_law_fix0_paper_s_53f`: the same with the envelope constant `s` (a Lean
   device) only required to be large.
2. **`affK_reml_jointH_53f`, `affK_reml_law_jointH_53f`**: the nuisance maximised jointly over a compact convex
   `H ∋ η₀` (`a` `C¹` on an open `O ⊇ H`, `d ≤ 3`), every `ξ`, expansion and law; derived: (d3) at `η₀`,
   `lem:remlfin`, (K) of the contrasts over `H` (`affK_contr_kl_H_53f`), `TailHSBody` of the contrasts over `H`,
   `EigBdd`, the far region of the contrasts over `H` (`affK_contr_far_H_53f`), contiguity. **Two named inputs**:
   `ContrNuisRem` of the contrasts over `H` and the admissibility of `Dpr` on near × `H`.
3. `affK_reml_red_53f`, `affK_reml_red_eta0_53f`, `affK_reml_law_red_53f`: the reduction for a general nuisance
   set `H₁ ⊆ H` (nuisance fixed at `η* ∈ H` or maximised jointly over `H`); named there: `ContrNuisRem` of the
   contrasts on `H₁`, `TailHSBody` and (K) of the contrasts on near × `H` (`TailHSBody` over `H` IS available:
   `affK_contr_tailHSBody_raw_53f`), admissibility of `Dpr` on near × `H`, `EigBdd` (available:
   `affK_eigBdd_53f`), contiguity at `η₁` (automatic when `η₀ ∈ H₁`), the far data of the contrasts over `H`.
4. Tools: `affK_contr_d3_eta0_53f`, `affK_remlOpCond_53f`, `affK_nuisCondEigen_53f`, `affK_eigBdd_53f`,
   `affK_contr_kl_fix0_53f`, `affK_dadm_fix0_53f`, `affK_contr_tailHSBody_raw_53f`, `affK_sigTailData_H_53f`,
   `affK_contr_far_fix0_53f`, `affK_sig_bracket_53f`, `affK_blocksCev_H_53f`, and the general
   `specOn_of_bracket_53f`, `trace_compress_53f`, `tailHSBody_of_sigData_53f`, `tailHSBody_contr_of_sigData_53f`,
   `contr_far_of_P2blocks_53f`, `quad_specCov_le_53f`, `growth_53f`.

**What of clause F remains.** (i) This model, nuisance maximised jointly over a compact convex `H` (item 2) or fixed
at `η* ≠ η₀`: `ContrNuisRem` of the contrasts over `H` (resp. `{η*}`; the 51y compression of the 52j
`𝒦`-Lipschitz/chaos-equicontinuity chain and of the pointwise remainder `affModelK_nuisRem_pt_52c`), admissibility of
`Dpr` over near × `H` (needs (E), (F1), (F2) of a representation whose symbol derivatives depend on `η`; the
representation `affL2RepNat` has `η₀`-only derivatives), and for `η*` contiguity at `η*`.
(ii) `d ≥ 4` (the `TailHSBody` bounds use `d ≤ 3`). (iii) The general family of
thm:part2(c) (`NlBetaFamily`, "models that include the Matérn family in every dimension"): no REML statement. The
paper's clause F ("unknown smoothness … with measurement error, under the conditions of Theorem thm:part2(c)") is
claimed for that general class, so this instance plus the general-family ML result would NOT complete the row: the
REML/profile version for the general family (and `d ≥ 4`, and the joint/`η*` nuisance cases) is also needed. -/
theorem cor_reml_partial_53f :
    (type_of% @cor_reml_partial_52b) ∧
      (type_of% @affK_reml_fix0_full_53f) ∧ (type_of% @affK_reml_law_fix0_full_53f) ∧
      (type_of% @affK_reml_fix0_paper_s_53f) ∧ (type_of% @affK_reml_law_fix0_paper_s_53f) ∧
      (type_of% @affK_reml_jointH_53f) ∧ (type_of% @affK_reml_law_jointH_53f) ∧
      (type_of% @affK_reml_red_53f) ∧ (type_of% @affK_reml_red_eta0_53f) ∧ (type_of% @affK_reml_law_red_53f) ∧
      (type_of% @affK_contr_tailHSBody_raw_53f) ∧ (type_of% @affK_dadm_fix0_53f) ∧
      (type_of% @affK_contr_far_fix0_53f) ∧ (type_of% @affK_contr_kl_fix0_53f) ∧ (type_of% @affK_eigBdd_53f) ∧
      (type_of% @tailHSBody_contr_of_sigData_53f) ∧ (type_of% @contr_far_of_P2blocks_53f) ∧
      (type_of% @trace_compress_53f) :=
  ⟨@cor_reml_partial_52b, @affK_reml_fix0_full_53f, @affK_reml_law_fix0_full_53f, @affK_reml_fix0_paper_s_53f,
    @affK_reml_law_fix0_paper_s_53f, @affK_reml_jointH_53f, @affK_reml_law_jointH_53f, @affK_reml_red_53f,
    @affK_reml_red_eta0_53f, @affK_reml_law_red_53f, @affK_contr_tailHSBody_raw_53f, @affK_dadm_fix0_53f,
    @affK_contr_far_fix0_53f, @affK_contr_kl_fix0_53f, @affK_eigBdd_53f, @tailHSBody_contr_of_sigData_53f,
    @contr_far_of_P2blocks_53f, @trace_compress_53f⟩

end MLEJets.Bridge.R53f
