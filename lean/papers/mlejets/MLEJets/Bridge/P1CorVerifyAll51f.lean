import MLEJets.Bridge.P1CorVerifyAll51e
import MLEJets.Bridge.P1CorVerifyBPaper
import MLEJets.Bridge.P1CorVerifyBPaperWitness

/-!
# `cor:verify`: the four parts with (a), (b), (c) and (d) (known smoothness) general

Paper: `supp/part1.tex`, `cor:verify` (a)-(d) (l.243-260). `cor_verify_all_51e` with the (b) theorem
`P1ScoreFamily.cor_verify_b_periodic_paper_ident` (Whittle limit, `ass:info`, `ass:ident`; no maximum-likelihood
clause, no nuisance in the model of `thm:main1`(b)) replaced by `P1ScoreLocal'.cor_verify_b_paper` and
`P1ScoreLocal'.cor_verify_b_paper_B2`: periodic designs, any `q`, nuisance, under the nondegeneracy (Assumption C
for `Ĩ^per_h`) and identifiability (the analogue of Assumption D) conditions of `thm:gdperiodic`, concluding
`Δ_h(Iₙ-Ĩ^per_h)Δ_h → 0`, the limit `Γ^per` of `Γₙ = ΔₙIₙΔₙ`, `ass:info`, the full `ass:ident` and both clauses of
`thm:main1`(b); with the non-vacuity witness `cor_verify_b_paper_witness` (`p = 2` pattern, `d = 1`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`cor:verify`, parts (a)-(d)**, each conjunct the statement of the named theorem verbatim. -/
theorem cor_verify_all_51f.{u, v, w, y, z} :
    (type_of% @P1ScoreLocal'.cor_verify_a_paper.{u}) ∧ (type_of% @P1ScoreLocal'.cor_verify_a_tau_only.{v}) ∧
      (type_of% @cor_verify_a_paper_witness) ∧ (type_of% @cor_verify_a_tau_only_witness) ∧
      (type_of% @P1ScoreLocal'.cor_verify_b_paper.{w}) ∧ (type_of% @P1ScoreLocal'.cor_verify_b_paper_B2.{w}) ∧
      (type_of% @cor_verify_b_paper_witness) ∧
      (type_of% @P1ScoreLocal'.cor_verify_c_paper.{y}) ∧ (type_of% @P1ScoreLocal'.cor_verify_c_paper_B2.{y}) ∧
      (type_of% @cor_verify_c_paper_witness) ∧ (type_of% @cor_verify_c_witness_full) ∧
      (type_of% @P1ScoreLocal'.cor_verify_d_paper.{z}) ∧ (type_of% @cor_verify_d_paper_witness) ∧
      (type_of% @cor_verify_d_witness_ident) :=
  ⟨@P1ScoreLocal'.cor_verify_a_paper, @P1ScoreLocal'.cor_verify_a_tau_only, @cor_verify_a_paper_witness,
    @cor_verify_a_tau_only_witness, @P1ScoreLocal'.cor_verify_b_paper, @P1ScoreLocal'.cor_verify_b_paper_B2,
    @cor_verify_b_paper_witness,
    @P1ScoreLocal'.cor_verify_c_paper, @P1ScoreLocal'.cor_verify_c_paper_B2, @cor_verify_c_paper_witness,
    @cor_verify_c_witness_full,
    @P1ScoreLocal'.cor_verify_d_paper, @cor_verify_d_paper_witness, @cor_verify_d_witness_ident⟩

end MLEJets.Bridge
