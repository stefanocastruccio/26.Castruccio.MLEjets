import MLEJets.Bridge.P1CorVerifyAll51iEnd
import MLEJets.Bridge.P1CorVerifyDQumle51k
import MLEJets.Bridge.P1CorVerifyDQumleWitnessFar
import MLEJets.Bridge.P1CorVerifyDQumlePaper51k
import MLEJets.Bridge.P1CorVerifyDQumleWitnessGrad51k
import MLEJets.Bridge.P1CorVerifyDQumlePaper51kW
import MLEJets.Bridge.P1CorVerifyDQumleWitnessF3w
import MLEJets.Bridge.P1PropQumle51k
import MLEJets.NlBetaQuGradWOfF3
import MLEJets.Bridge.P1PropQumle51kWitness
import MLEJets.Bridge.P1PropQumle51kNear
import MLEJets.Bridge.P1PropQumle51kD1

/-!
# summary of `cor:verify` (a)–(d) at paper level

`cor_verify_all_51k`: `cor_verify_all_51i_end` (which contains `cor_verify_all_51g`: (a) leading and boundary
coefficients, (b) periodic designs, (c) grids, (d) quasi-uniform designs with known and unknown smoothness, and the
round-51i results on `prop:qumle`) ∧ `quFar_blocks` (`cor:far`(b) for the noiseless model: the far-region block data
built from `ass:nlbeta`(i),(iii), F(i), the separation of `ass:quasi` and `lem:nlsparse`(b) (`QuFR2`)) ∧
`cor_verify_d_qumle_51k` (the ML expansion of `prop:qumle` with the far region constructed) ∧
`qumle_far_claim_51k` (its second claim) ∧ the general far-region tools of the round (`farFR1_sep`: (FR1) on
separated designs without noise, the eigenvalue bound proved; `far_sep_grad`: (FR3) from the `ω`-gradient bound) ∧ `w2_QuFarF` (the far-region hypotheses `QuFarF` hold for the witness `w2fam`) ∧ `quFR2S_of_paper` (`lem:nlsparse`(b)
for the model, proved) ∧ **`cor_verify_d_qumle_paper_51k`** and **`qumle_far_claim_paper_51k`** (both claims of
`prop:qumle` with the far region fully constructed: no far-region input remains) ∧ `w2_far_inputs_51k` (the new
inputs `QuFarF` and the gradient clause at every `ω` hold for the witness `w2fam`) ∧ `quNearG_of_F3w` (`QuNearG`
from F(iii) at every point without joint `C²` regularity) ∧ **`cor_verify_d_qumle_paper_51k_F3w`** (`prop:qumle`,
ML expansion, with neither far-region inputs nor the joint `C²` clause; only `LikThm` remains named) ∧
`w2_QuNearF3w` (the witness satisfies `QuNearF3w`) ∧ **`prop_qumle_paper_51k`** (both claims of `prop:qumle` in one
statement) ∧ `QuNearF3.toW` (the 51i hypothesis `QuNearF3` implies `QuNearF3w`) ∧ **`prop_qumle_paper_51k'`** (the same with the
gradient clause of `ass:nlbeta`(i) stated once: `QuFarB` + `hgradAll`) ∧ `w2_inputs_51k` (its new inputs hold for the witness) ∧ `LikThm.toNear` ∧ **`prop_qumle_paper_51k'_LN`** (the same
with only `thm:lk-main`(c3),(d1) as named input, `LikNear`) ∧ `LikThm.toD1` ∧ **`prop_qumle_paper_51k'_D1`** (when
`η₀ ∈ H₁`, e.g. `H₁ = H`: only `thm:lk-main`(d1), `LikD1`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **summary** (see the module docstring). -/
theorem cor_verify_all_51k.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51i_end.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.quFar_blocks) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_51k) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.qumle_far_claim_51k) ∧
      (type_of% @MLEJets.QuFar.farFR1_sep) ∧
      (type_of% @MLEJets.QuFar.far_sep_grad) ∧
      (type_of% @MLEJets.NlBeta.Witness.w2_QuFarF) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.quFR2S_of_paper) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_paper_51k) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.qumle_far_claim_paper_51k) ∧
      (type_of% @MLEJets.NlBeta.Witness.w2_far_inputs_51k) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.quNearG_of_F3w) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_paper_51k_F3w) ∧
      (type_of% @MLEJets.NlBeta.Witness.w2_QuNearF3w) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51k) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.QuNearF3.toW) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51k') ∧
      (type_of% @MLEJets.NlBeta.Witness.w2_inputs_51k) ∧
      (type_of% @GaussianLean.Skeleton.LK.LikThm.toNear) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51k'_LN) ∧
      (type_of% @GaussianLean.Skeleton.LK.LikThm.toD1) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51k'_D1) :=
  ⟨@cor_verify_all_51i_end, @MLEJets.NlBeta.NlBetaFamily.quFar_blocks,
    @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_51k, @MLEJets.NlBeta.NlBetaFamily.qumle_far_claim_51k,
    @MLEJets.QuFar.farFR1_sep, @MLEJets.QuFar.far_sep_grad, MLEJets.NlBeta.Witness.w2_QuFarF,
    @MLEJets.NlBeta.NlBetaFamily.quFR2S_of_paper, @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_paper_51k,
    @MLEJets.NlBeta.NlBetaFamily.qumle_far_claim_paper_51k, MLEJets.NlBeta.Witness.w2_far_inputs_51k,
    @MLEJets.NlBeta.NlBetaFamily.quNearG_of_F3w, @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_paper_51k_F3w,
    MLEJets.NlBeta.Witness.w2_QuNearF3w, @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51k,
    @MLEJets.NlBeta.NlBetaFamily.QuNearF3.toW, @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51k',
    MLEJets.NlBeta.Witness.w2_inputs_51k, @GaussianLean.Skeleton.LK.LikThm.toNear,
    @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51k'_LN, @GaussianLean.Skeleton.LK.LikThm.toD1,
    @MLEJets.NlBeta.NlBetaFamily.prop_qumle_paper_51k'_D1⟩

end MLEJets.Bridge
