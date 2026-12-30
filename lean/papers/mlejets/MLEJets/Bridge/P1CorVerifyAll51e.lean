import MLEJets.Bridge.P1CorVerifyAll51c
import MLEJets.Bridge.P1CorVerifyDPaper
import MLEJets.Bridge.P1CorVerifyDPaperWitness

/-!
# `cor:verify`: the four parts with (a), (c) and (d) (known smoothness) general

Paper: `supp/part1.tex`, `cor:verify` (a)-(d) (l.243-268). `cor_verify_all_51c` with the (d) theorem
`cor_verify_d_bessel_ident` (which took Construction 3 `QuPbInputs` and step (b) of `prop:quident` as named inputs)
replaced by `P1ScoreLocal'.cor_verify_d_paper`: quasi-uniform designs, smoothness known, any `q`, nuisance, from
`ass:ellip`, `ass:score`(a), `ass:nlnondeg`, `ass:nlglobal` and the first part of `ass:quasi` only, concluding
`ass:info`, the full `ass:ident` and both clauses of `thm:main1`(b); with its non-vacuity witness
`cor_verify_d_paper_witness`. The old (d) witness `cor_verify_d_witness_ident` is kept.

 `prop:qumle`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`cor:verify`, parts (a)-(d)**, each conjunct the statement of the named theorem verbatim. -/
theorem cor_verify_all_51e.{u, v, w, y, z} :
    (type_of% @P1ScoreLocal'.cor_verify_a_paper.{u}) ∧ (type_of% @P1ScoreLocal'.cor_verify_a_tau_only.{v}) ∧
      (type_of% @cor_verify_a_paper_witness) ∧ (type_of% @cor_verify_a_tau_only_witness) ∧
      (type_of% @P1ScoreFamily.cor_verify_b_periodic_paper_ident.{w}) ∧
      (type_of% @P1ScoreLocal'.cor_verify_c_paper.{y}) ∧ (type_of% @P1ScoreLocal'.cor_verify_c_paper_B2.{y}) ∧
      (type_of% @cor_verify_c_paper_witness) ∧ (type_of% @cor_verify_c_witness_full) ∧
      (type_of% @P1ScoreLocal'.cor_verify_d_paper.{z}) ∧ (type_of% @cor_verify_d_paper_witness) ∧
      (type_of% @cor_verify_d_witness_ident) :=
  ⟨@P1ScoreLocal'.cor_verify_a_paper, @P1ScoreLocal'.cor_verify_a_tau_only, @cor_verify_a_paper_witness,
    @cor_verify_a_tau_only_witness, @P1ScoreFamily.cor_verify_b_periodic_paper_ident,
    @P1ScoreLocal'.cor_verify_c_paper, @P1ScoreLocal'.cor_verify_c_paper_B2, @cor_verify_c_paper_witness,
    @cor_verify_c_witness_full,
    @P1ScoreLocal'.cor_verify_d_paper, @cor_verify_d_paper_witness, @cor_verify_d_witness_ident⟩

end MLEJets.Bridge
