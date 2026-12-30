import MLEJets.Bridge.SemiparLanID_55n

/-! `thm:semipar`, the bundle `semipar_paper_55m` (reviewed: F) with clause (a) of branch (i) also stated on the
working family's scale. Clause map: `SemiparRowBundle_55m`. -/

namespace MLEJets.Bridge

/-- **`thm:semipar`, all six branches.** -/
theorem semipar_paper_55n : (type_of% @semipar_paper_55m) ∧ (type_of% @semipar_lan_i_working_55n) :=
  ⟨@semipar_paper_55m, @semipar_lan_i_working_55n⟩

end MLEJets.Bridge
