import MLEJets.Bridge.SemiparGlobalLan_52e

/-!
# `thm:semipar`, grid branches (v) and (vi): final bundle

`semipar_grid_final_52e` = `semipar_grid_F_52e` (branch (v) (a)–(c); branch (vi) (c)) ∧ branch (vi) (a)–(b) at the
truth (`semipar_globalmle_lan_52e`) ∧ `thm:grid`(c) for the augmented family (`semipar_globalmle_gridF_52e`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

namespace HStar

/-- **`thm:semipar`, grid branches (v) and (vi): final bundle**. -/
theorem semipar_grid_final_52e :
    (type_of% @semipar_grid_F_52e) ∧
    (type_of% @semipar_globalmle_lan_52e) ∧
    (type_of% @semipar_globalmle_gridF_52e) :=
  ⟨semipar_grid_F_52e, @semipar_globalmle_lan_52e, @semipar_globalmle_gridF_52e⟩

end HStar

end SemiparGrid52e

end MLEJets.Bridge
