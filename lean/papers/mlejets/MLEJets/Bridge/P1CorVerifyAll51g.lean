import MLEJets.Bridge.P1CorVerifyAll51f
import MLEJets.Bridge.P1CorVerifyDUnknown
import MLEJets.Bridge.P1CorVerifyDUnknownWitness

/-!
# `cor:verify`: the four parts, with the unknown-smoothness clause of (d) (Assumption `ass:info`)

Paper: `supp/part1.tex`, `cor:verify` (a)-(d) (l.243-260). `cor_verify_all_51f` together with
`NlBetaFamily.cor_verify_d_paper_unknown`: with unknown smoothness, Assumption `ass:info` holds on quasi-uniform
designs whose points are at least `cn^{-1/d}` apart, under `ass:nlbeta`(i)–(ii), for the noiseless model of a general
family with the smoothness as a coordinate, in centred coordinates (`prop:quorders`, smoothness unknown: Construction 3
with the logarithmic envelope, the centred lower bound, the upper bounds and the moment/separation clause), and its
non-vacuity witness `cor_verify_d_paper_unknown_witness` (`d = 1`, `log f = τ − b(β)log(1+ω²)`, centred grid).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

/-- **`cor:verify`, parts (a)-(d), with the unknown-smoothness `ass:info` clause of (d)**, each conjunct the
statement of the named theorem verbatim. -/
theorem cor_verify_all_51g.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51f.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_paper_unknown) ∧
      (type_of% @MLEJets.NlBeta.Witness.cor_verify_d_paper_unknown_witness) :=
  ⟨@cor_verify_all_51f, @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_paper_unknown,
    @MLEJets.NlBeta.Witness.cor_verify_d_paper_unknown_witness⟩

end MLEJets.Bridge
