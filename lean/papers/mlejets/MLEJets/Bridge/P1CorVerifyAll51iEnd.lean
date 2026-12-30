import MLEJets.Bridge.P1CorVerifyDQumleFarClaim
import MLEJets.Bridge.P1CorVerifyDQumleWitnessIV

/-!
# final summary

`cor_verify_all_51i_end`: `cor_verify_all_51i_F3` (51g ∧ the near region of `prop:qumle` ∧ every ML version of this
round, the last being `cor_verify_d_qumle_F3` ∧ `quNearG_of_F3` ∧ the witness inputs `w2_near_inputs_F3`) ∧
`qumle_far_claim` (second claim of `prop:qumle`, conditional on the far blocks) ∧ `w2_model_inputs` (every model
input of `cor_verify_d_qumle_F3`, `ass:nlbeta`(iv) included, holds for the witness `w2fam`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **final summary** (see the module docstring). -/
theorem cor_verify_all_51i_end.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51i_F3.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.qumle_far_claim) ∧
      (type_of% @MLEJets.NlBeta.Witness.w2_model_inputs) :=
  ⟨@cor_verify_all_51i_F3, @MLEJets.NlBeta.NlBetaFamily.qumle_far_claim,
    @MLEJets.NlBeta.Witness.w2_model_inputs⟩

end MLEJets.Bridge
