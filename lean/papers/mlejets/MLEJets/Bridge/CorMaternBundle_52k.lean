import MLEJets.Bridge.CorMaternBundle_52a
import MLEJets.Bridge.CorMaternC5bD4Inst_52k

/-!
# `cor:matern` (Matérn model on grids): the final bundle

**`cor_matern_paper_52k`** = `cor_matern_paper_52a` (the 51q bundle with the auto-bound conjunct instantiated by
the real theorem `MaternNuisD3.grid_paper_F_unified_matern_companion_paperD`, `matKiiiBox_d4/d5`, the six paper-box
ML/REML/profile clauses and the six `mU4` clauses without `ass:K`(iii), the three unclipped information/minimax
clauses) ∧ **`matern_d4_companion5b_U_52k`** (gap R3: `d = 4`, `ν` unknown, one step from the spectral moment
(companion Theorem 5(b)) pilot with the `J = 1` basis about a reference range `a_r`).

Every conjunct is the `type_of%` of a proved theorem whose hypotheses are the paper's assumptions (or data: atoms,
tuning constants, the reference range of the spectral moment basis). This file sets `autoImplicit false`, so no
identifier below can become an auto-bound variable.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

/-- **`cor:matern`, all clauses** (`ν` known or unknown; `d ≤ 3`, `d = 4`, `d ≥ 5`). -/
theorem cor_matern_paper_52k :
    (type_of% @cor_matern_paper_52a) ∧
    (type_of% @MaternC5bD4R52k.matern_d4_companion5b_U_52k) :=
  ⟨@cor_matern_paper_52a, @MaternC5bD4R52k.matern_d4_companion5b_U_52k⟩

end MLEJets.Bridge
