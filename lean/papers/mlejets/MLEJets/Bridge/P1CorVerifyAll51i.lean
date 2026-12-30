import MLEJets.Bridge.P1CorVerifyDQumleConcrete
import MLEJets.Bridge.P1CorVerifyDQumleWitness
import MLEJets.Constr3TrGen

/-!
# `cor:verify`, all parts, with the unknown-smoothness ML clause of (d): what is proved

Paper: `supp/part1.tex`, `cor:verify`(d) (l.254-259) and `prop:qumle` (l.656-680).

**`cor_verify_all_51i_final`** collects:
* `cor_verify_all_51g` (51g: `cor:verify`(a)–(d), `ass:info` with unknown smoothness and its witness);
* `nlbetaN_near_paper`: the near region of `prop:qumle` ((P), (F1)–(F5), (E), (N), (B), nuisance values included) at
  paper level, and its non-vacuity witness `nlbetaN_near_paper_witness`;
* `cor_verify_d_qumle_concrete`: `prop:qumle`'s expansion of every maximiser on the concrete Gaussian experiment,
  **conditional** on (ID1) for the truncated symbol, (U2) of `thm:far-U` and `thm:lk-main` (`LikThm`);
* `constr3_tr_lower_mixed`: the Construction-3 trace lower bound for mixed (power + logarithmic) nonlinear symbols, the
  Construction-3 step of (ID1).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- ** summary** (see the module docstring). -/
theorem cor_verify_all_51i_final.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51i_concrete.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.NlBeta.Witness.nlbetaN_near_paper_witness) ∧
      (type_of% @MLEJets.Part1Lower.constr3_tr_lower_mixed) :=
  ⟨@cor_verify_all_51i_concrete, @MLEJets.NlBeta.Witness.nlbetaN_near_paper_witness,
    @MLEJets.Part1Lower.constr3_tr_lower_mixed⟩

end MLEJets.Bridge
