import MLEJets.Bridge.P1CorVerifyPeriodicUnifHOut
import MLEJets.Bridge.P1CorVerifyWitness
import MLEJets.Bridge.P1CorVerifyGridWitnessFull
import MLEJets.Bridge.P1CorVerifyDWitness

/-!
# `cor:verify`: all four parts

Paper: `supp/part1.tex`, `cor:verify` (a)-(d). The conjunction of the witnesses of (a), (c), (d)
(`cor_verify_a_witness`, `cor_verify_c_witness_full`, `cor_verify_d_witness`) and of the periodic-design theorem (b)
(`cor_verify_b_periodic_full_paper_B2`, from the paper's hypotheses, without `hLow`/`hOut`), each with its own
quantifiers (the statements are those of the four theorems, verbatim).

* **`cor_verify_all`**.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`cor:verify`, parts (a)-(d).** -/
theorem cor_verify_all.{u} :
    (type_of% @cor_verify_a_witness) ∧ (type_of% @P1ScoreFamily.cor_verify_b_periodic_full_paper_B2.{u}) ∧
      (type_of% @cor_verify_c_witness_full) ∧ (type_of% @cor_verify_d_witness) :=
  ⟨@cor_verify_a_witness, @P1ScoreFamily.cor_verify_b_periodic_full_paper_B2.{u}, @cor_verify_c_witness_full,
    @cor_verify_d_witness⟩

end MLEJets.Bridge
