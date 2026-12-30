import MLEJets.Bridge.P1CorVerifyAll
import MLEJets.Bridge.P1CorVerifyAPaperWitness
import MLEJets.Bridge.P1CorVerifyIdentFull

/-!
# `cor:verify`: the four parts with (a) general and the full `ass:ident`

Paper: `supp/part1.tex`, `cor:verify` (a)-(d) (l.243-268). Replaces the (a) witness of `cor_verify_all` by the general
statements and upgrades (K) to the full `ass:ident` in (b) and (d):
* (a) `P1ScoreLocal'.cor_verify_a_paper` (any `q`, direction-dependent `σ_j`, `𝒜 ≻ 0`, `Γₙ → Γ` with the paper's
  `Δₙ`, `ass:info`, `ass:ident`, `thm:main1`(b)) and `P1ScoreLocal'.cor_verify_a_tau_only` (no design condition,
  `Iₙ = n/2`, divergence `(n/2)(e^t−1−t)`), with their non-vacuity witnesses;
* (b) `P1ScoreFamily.cor_verify_b_periodic_paper_ident` (`ass:info` and `IdentAss`);
* (c) `cor_verify_c_witness_full` (unchanged: a witness, not the general statement);
* (d) `cor_verify_d_bessel_ident` (general, with the named inputs `QuPbInputs` and step (b) of `prop:quident` still
  open) and `cor_verify_d_witness_ident` (the (d) witness with `IdentAss`).

* **`cor_verify_all_51a`**.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`cor:verify`, parts (a)-(d)**, each conjunct the statement of the named theorem verbatim. -/
theorem cor_verify_all_51a.{u, v, w, z} :
    (type_of% @P1ScoreLocal'.cor_verify_a_paper.{u}) ∧ (type_of% @P1ScoreLocal'.cor_verify_a_tau_only.{v}) ∧
      (type_of% @cor_verify_a_paper_witness) ∧ (type_of% @cor_verify_a_tau_only_witness) ∧
      (type_of% @P1ScoreFamily.cor_verify_b_periodic_paper_ident.{w}) ∧
      (type_of% @cor_verify_c_witness_full) ∧
      (type_of% @cor_verify_d_bessel_ident.{z}) ∧ (type_of% @cor_verify_d_witness_ident) :=
  ⟨@P1ScoreLocal'.cor_verify_a_paper, @P1ScoreLocal'.cor_verify_a_tau_only, @cor_verify_a_paper_witness,
    @cor_verify_a_tau_only_witness, @P1ScoreFamily.cor_verify_b_periodic_paper_ident, @cor_verify_c_witness_full,
    @cor_verify_d_bessel_ident, @cor_verify_d_witness_ident⟩

end MLEJets.Bridge
