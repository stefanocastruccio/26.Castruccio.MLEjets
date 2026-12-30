import MLEJets.Bridge.P1CorVerifyAll51a
import MLEJets.Bridge.P1CorVerifyCPaper
import MLEJets.Bridge.P1CorVerifyCPaperB2
import MLEJets.Bridge.P1CorVerifyCPaperWitness

/-!
# `cor:verify`: the four parts with (a) and (c) general

Paper: `supp/part1.tex`, `cor:verify` (a)-(d) (l.243-268). `cor_verify_all_51a` with the (c) witness replaced by
the general grid theorem `P1ScoreLocal'.cor_verify_c_paper` (any `q`, nuisance, `ass:global` in the paper's form;
conclusions `thm:grid`(a) `Δ_h(Iₙ - Ĩ_h)Δ_h → 0`, `Δ_hIₙΔ_h → Γ`, `Γₙ → Γ` with `Δₙ = diag(Iₙ)^{-1/2}`, `ass:info`,
`IdentAss`, `thm:main1`(b)), its variant `P1ScoreLocal'.cor_verify_c_paper_B2` with the `ω`-gradient bounds of
`ass:global` in the paper's pointwise form, and the non-vacuity witness `cor_verify_c_paper_witness` (q = 1). The old
(c) witness `cor_verify_c_witness_full` is kept.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`cor:verify`, parts (a)-(d)**, each conjunct the statement of the named theorem verbatim. -/
theorem cor_verify_all_51c.{u, v, w, y, z} :
    (type_of% @P1ScoreLocal'.cor_verify_a_paper.{u}) ∧ (type_of% @P1ScoreLocal'.cor_verify_a_tau_only.{v}) ∧
      (type_of% @cor_verify_a_paper_witness) ∧ (type_of% @cor_verify_a_tau_only_witness) ∧
      (type_of% @P1ScoreFamily.cor_verify_b_periodic_paper_ident.{w}) ∧
      (type_of% @P1ScoreLocal'.cor_verify_c_paper.{y}) ∧ (type_of% @P1ScoreLocal'.cor_verify_c_paper_B2.{y}) ∧
      (type_of% @cor_verify_c_paper_witness) ∧ (type_of% @cor_verify_c_witness_full) ∧
      (type_of% @cor_verify_d_bessel_ident.{z}) ∧ (type_of% @cor_verify_d_witness_ident) :=
  ⟨@P1ScoreLocal'.cor_verify_a_paper, @P1ScoreLocal'.cor_verify_a_tau_only, @cor_verify_a_paper_witness,
    @cor_verify_a_tau_only_witness, @P1ScoreFamily.cor_verify_b_periodic_paper_ident,
    @P1ScoreLocal'.cor_verify_c_paper, @P1ScoreLocal'.cor_verify_c_paper_B2, @cor_verify_c_paper_witness,
    @cor_verify_c_witness_full,
    @cor_verify_d_bessel_ident, @cor_verify_d_witness_ident⟩

end MLEJets.Bridge
