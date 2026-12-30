import MLEJets.Bridge.PcSymbHi_56n

/-!
# `lem:pc-symb`, final bundle

(a), (b), (c) with the smoothness known, and (c) with the smoothness unknown under H(i) and E-F at `η₀` only
(`RevU.pc_symb_c_unknown_Hi`; `lem_pc_symb_paper_56a` asked E-F at every `η ∈ H`).
-/

namespace MLEJets.Bridge

/-- **`lem:pc-symb`**, all parts, both smoothness settings. -/
theorem lem_pc_symb_paper_56n : (type_of% @pc_symb_a_56a) ∧ (type_of% @pc_symb_b_56a) ∧ (type_of% @pc_symb_c_known_56a) ∧
    (type_of% @RevU.pc_symb_c_unknown_Hi) :=
  ⟨@pc_symb_a_56a, @pc_symb_b_56a, @pc_symb_c_known_56a, @RevU.pc_symb_c_unknown_Hi⟩

end MLEJets.Bridge
