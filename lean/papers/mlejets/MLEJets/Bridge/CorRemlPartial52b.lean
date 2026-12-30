import MLEJets.Bridge.CorRemlPartial51aa
import MLEJets.Bridge.NoisyRemlSPaper_52b

/-!
# `cor:reml` summary

`MLEJets.Bridge.cor_reml_partial_52b`: `cor_reml_partial_51aa` together with the measurement-error branch (known
smoothness) with `σ_ε²` ranging over an arbitrary compact `S ⊂ (0,∞)` with `σ₀²` in its interior (paper form,
supp/part2.tex l.168, l.538), nuisance fixed at the truth, fixed at `η* ∈ H`, or maximised jointly over `H`;
expansion and limit law, for every mean `ξ`; `JetInfoLower` only at the truth.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open P1ScoreFamily in
/-- **`cor:reml`**: `cor_reml_partial_51aa` and the six measurement-error statements with
`σ_ε² ∈ S`, `S` compact in `(0,∞)`, `σ₀² ∈ interior S`. -/
theorem cor_reml_partial_52b :
    (type_of% @cor_reml_partial_51aa) ∧
      (type_of% @noisy_reml_fixed_Sc_paper_52b) ∧ (type_of% @noisy_reml_law_fixed_Sc_paper_52b) ∧
      (type_of% @noisy_reml_star_Sc_paper_52b) ∧ (type_of% @noisy_reml_law_star_Sc_paper_52b) ∧
      (type_of% @noisy_reml_joint_Sc_paper_52b) ∧ (type_of% @noisy_reml_law_joint_Sc_paper_52b) :=
  ⟨@cor_reml_partial_51aa, @noisy_reml_fixed_Sc_paper_52b, @noisy_reml_law_fixed_Sc_paper_52b,
    @noisy_reml_star_Sc_paper_52b, @noisy_reml_law_star_Sc_paper_52b, @noisy_reml_joint_Sc_paper_52b,
    @noisy_reml_law_joint_Sc_paper_52b⟩

end MLEJets.Bridge
