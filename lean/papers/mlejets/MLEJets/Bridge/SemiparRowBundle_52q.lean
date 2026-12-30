import MLEJets.Bridge.SemiparBvm
import MLEJets.Bridge.SemiparGridPaper_52i
import MLEJets.Bridge.SemiparNoiseBundle_52q

/-!
# `thm:semipar`, the whole row except branch (iv)

`semipar_paper_partial_52q` collects the paper-level statements of `thm:semipar` (supp/semipar.tex l.19–31) for the
branches that are done.

Clause → declaration map (branches of the hypothesis of `thm:semipar`):

| branch | hypotheses | (a), (b), (c) | declaration |
|---|---|---|---|
| (i) | `thm:main1`(b), `ass:info` at the truth and `ass:ident` for `ϑ ↦ f_{ϑ,η₀}(1+h*)` | all clauses, posterior included | `semipar_paper_F_full` |
| (ii) | `thm:part2`(b), `ass:identeps` for that model | all clauses; posterior of the working family (known and unknown mean) on the working scale | `semipar_noise_paper_52q` (conjuncts marked (ii)) |
| (iii) | first part of `thm:part2`(a)(iii), `ass:identeps` for that model | as (ii) | `semipar_noise_paper_52q` (conjuncts marked (iii)) |
| (iv) | `thm:part2`(c) (unknown smoothness, measurement error) | **OPEN**: no declaration. Blocked by P2-a (`thm:part2`(c) for the general noisy family `NlBetaFamily`; in Lean `thm:part2`(c) exists only for the affine-link Matérn family `affModelK`, and `affModelK·(1+th*)` is not an `affModelK`). The paper claims no posterior here. | — |
| (v) | `thm:main1`(b) on grids | all clauses, posterior of the working family | `SemiparGrid52e.HStar.semipar_grid_paper_52i` |
| (vi) | `thm:globalmle` | (a), (b), (c) ML and one-step (no posterior claimed) | `SemiparGrid52e.HStar.semipar_grid_paper_52i` |

The posterior of branch (v) in `semipar_grid_paper_52i` is in the `BvMLik` form (posterior properness and first moment
as premises); produces the unconditional form `semipar_grid_paper_52o`, which was not in this work copy.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

/-- **`thm:semipar`, paper level, branches (i), (ii), (iii), (v), (vi)** (branch (iv) open): branch (i)
`semipar_paper_F_full`; branches (ii), (iii) `semipar_noise_paper_52q`; branches (v), (vi)
`SemiparGrid52e.HStar.semipar_grid_paper_52i`. -/
theorem semipar_paper_partial_52q :
    (type_of% @semipar_paper_F_full) ∧
    (type_of% @semipar_noise_paper_52q) ∧
    (type_of% @SemiparGrid52e.HStar.semipar_grid_paper_52i) :=
  ⟨@semipar_paper_F_full, @semipar_noise_paper_52q, @SemiparGrid52e.HStar.semipar_grid_paper_52i⟩

end MLEJets.Bridge
