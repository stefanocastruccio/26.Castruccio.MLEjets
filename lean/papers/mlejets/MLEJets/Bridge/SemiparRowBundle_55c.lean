import MLEJets.Bridge.SemiparIvDesign_55c
import MLEJets.Bridge.SemiparIvWitnessH_55c

/-!
# `thm:semipar`, the whole row, with the working ML at any `η* ∈ H` and maximised over `H` in branch (iv)

Paper: `supp/semipar.tex`, `thm:semipar`. This closes item 1 of `semipar_paper_full_53p` (review 53l, D1, ML part). At
most ONE named hypothesis is left, for general jets of branch (iv) only: `NlBetaInfoEpsFromDesign_53p` (`ass:infoeps`
from the design, `prop:nlbeta`(a)). `(τ,β)` jets and all the other branches have none.

## The whole row: `semipar_paper_55c`

| branch | hypotheses of | declaration |
|---|---|---|
| (i) | `thm:main1`(b) | `semipar_paper_F_full` |
| (ii), (iii) | `thm:part2`(b); `thm:part2`(a)(iii) | `semipar_noise_paper_53p` |
| (iv) | `thm:part2`(c) | `semipar_iv_paper_55c` (below) |
| (v), (vi) | `thm:main1`(b) on grids; `thm:globalmle` | `SemiparGrid52e.HStar.semipar_grid_paper_52o` |

## Branch (iv): clause → declaration (namespace `MLEJets.NlBeta.NlBetaFamily`)

The "general jets" column takes `hD3 : NlBetaInfoEpsFromDesign_53p`; the `(τ,β)` column takes nothing in its place.

| clause | `(τ,β)` jets | general jets | package |
|---|---|---|---|
| lem:semiaug (`ass:nlbeta`; `ass:scorebounds` on `Θ'×H'`) | `NlBetaAss_52m.aug_53l`, `QuNearF3w.aug_53l`, `NlBetaAssH2_53o.aug_55c` | same | – |
| (a) LAN at `f_⋆`, working `Δₙ`, `Γ⋆ₙ − Γₙ → 0` | `semipar_iv_lan_same_53l` | `semipar_iv_lan_same_D_55c` | 52m |
| (a) (c1)–(c3) | `augW_stab_TB_55c` | `augW_stab_D_55c` | 52m |
| (b) local asymptotic minimax bound `Γₙ⁻¹` on the scale `Δₙ` | `semipar_iv_lamMin_same_53p` | `semipar_iv_lamMin_same_D_55c` | 52m |
| (b) attained, `h_⋆` known | `semipar_iv_truth_53l` | `semipar_iv_truth_D_55c` | 52m |
| (b) attained without `h_⋆` | the (c) rows | the (c) rows | |
| **(c) working ML, nuisance fixed at any `η* ∈ H` (`H₁ = {η*}`) or maximised over `H` (`H₁ = H`)**: `Γₙ⁻¹Zₙ`, `Γₙ⁻¹Z⋆ₙ`, limit law | **`semipar_iv_ml_H1_lin_55c`** | **`semipar_iv_ml_H1_lin_D_55c`**, `semiparIvMLStarH_55c` | 53o |
| (c) one-step, nuisance at any `η* ∈ H`: same three conclusions | `semipar_iv_onestep_star_lin_53p` | `semipar_iv_onestep_star_lin_D_55c` | 52m |
| existence of the ML (at every `n`, from the stage data) | `NlBetaAssH2_53o.exists_isMax_55c` | same | 53o |
| non-vacuity, genuine nuisance, `h_⋆ ≠ 0`, `H₁ ∈ {{η*}, H}` | `MLEJets.Bridge.SemiparIvR55c.famWP_ml_star_55c` (three jet coordinates, no named input) | | |

The ML and the one-step are in the paper's coordinate `Δₙ⁻¹(ϑ̂ − ϑ₀)` (`linU_53p`: `σ_ε²` linear). The paper claims no
posterior in (iv).

## Packages

"52m" is `NlBetaAss_52m`: `ass:nlbeta` with the nuisance score bounded at `ϑ₀` only. "53o" is `NlBetaAssH2_53o`:
`ass:nlbeta` with `ass:scorebounds` for the nuisance on all of `Θ' × H'`, `H'` open, `log f` `C²` in the parameters. The
second is what the paper assumes (`ass:nlbeta`(i): "the nuisance satisfies the bounds of Section `sec:nuggetlan`
uniformly"). It is attached only to the ML clauses, which use it. For this reason the ML clause proved here,
`SemiparIvMLStarH_55c`, has the 53o package where `SemiparIvMLStarH_53p` had the 52m one; `SemiparIvMLStarH_53p` itself is
NOT proved (its hypotheses say nothing about the nuisance score away from `ϑ₀`).

## Design

Branch (iv) is stated on `prop:nlorders` designs (fill distance `≤ C_h Kₙ^{-1/d}` on a set with nonempty interior), as in
all earlier rounds. The paper's alternative `ass:nlregular` for `prop:nlbeta` is not covered by the ML clauses.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MLEJets.NlBeta

/-- **`thm:semipar`, branch (iv), paper level** (clause map in the module docstring). The `(τ,β)` clauses
have no named premise; the `_D_55c` (general-jet) clauses have `NlBetaInfoEpsFromDesign_53p`. `SemiparIvMLStarH_55c` and
the two tools `nlbeta_c_H1_paper_55c`, `semipar_iv_aug_H1_55c` are stated with `ass:infoeps` itself as a premise. -/
theorem semipar_iv_paper_55c :
    -- lem:semiaug
    (type_of% @NlBetaFamily.NlBetaAss_52m.aug_53l) ∧
    (type_of% @NlBetaFamily.QuNearF3w.aug_53l) ∧
    (type_of% @NlBetaFamily.NlBetaAssH2_53o.aug_55c) ∧
    (type_of% @NlBetaFamily.augW_L_53l) ∧
    (type_of% @NlBetaFamily.augW_natΔ_53l) ∧
    -- (a) LAN at the truth with the working Δ, same Γ to first order; (c1)–(c3)
    (type_of% @NlBetaFamily.semipar_iv_lan_same_53l) ∧
    (type_of% @NlBetaFamily.semipar_iv_lan_same_D_55c) ∧
    (type_of% @NlBetaFamily.augW_stab_TB_55c) ∧
    (type_of% @NlBetaFamily.augW_stab_D_55c) ∧
    (type_of% @NlBetaFamily.augW_mutContig_53l) ∧
    -- (b) the local asymptotic minimax bound on the working scale
    (type_of% @NlBetaFamily.semipar_iv_lamMin_same_53p) ∧
    (type_of% @NlBetaFamily.semipar_iv_lamMin_same_D_55c) ∧
    -- (b) attained when h⋆ is known
    (type_of% @NlBetaFamily.semipar_iv_truth_53l) ∧
    (type_of% @NlBetaFamily.semipar_iv_truth_D_55c) ∧
    -- (c) the working ML, nuisance fixed at any η* ∈ H or maximised over H, paper's coordinate
    (type_of% @NlBetaFamily.semipar_iv_ml_H1_lin_55c) ∧
    (type_of% @NlBetaFamily.semipar_iv_ml_H1_lin_D_55c) ∧
    SemiparIvMLStarH_55c ∧
    -- (c) the paper's one-step, nuisance at any η* ∈ H, paper's coordinate
    (type_of% @NlBetaFamily.semipar_iv_onestep_star_lin_53p) ∧
    (type_of% @NlBetaFamily.semipar_iv_onestep_star_lin_D_55c) ∧
    -- existence of the ML
    (type_of% @NlBetaFamily.NlBetaAssH2_53o.exists_isMax_55c) ∧
    -- tools: prop:nlbeta(c) over any H₁ ⊆ H, for a general family and for the augmented family
    (type_of% @NlBetaFamily.nlbeta_c_H1_paper_55c) ∧
    (type_of% @NlBetaFamily.semipar_iv_aug_H1_55c) ∧
    -- non-vacuity
    (type_of% @SemiparIvR55c.famWP_ml_star_55c) ∧
    (type_of% @SemiparIvR53l.semipar_iv_witness_53l) ∧
    (type_of% @SemiparIvR53l.semipar_iv_witness_onestep_53l) :=
  ⟨@NlBetaFamily.NlBetaAss_52m.aug_53l, @NlBetaFamily.QuNearF3w.aug_53l, @NlBetaFamily.NlBetaAssH2_53o.aug_55c,
    @NlBetaFamily.augW_L_53l, @NlBetaFamily.augW_natΔ_53l, @NlBetaFamily.semipar_iv_lan_same_53l,
    @NlBetaFamily.semipar_iv_lan_same_D_55c, @NlBetaFamily.augW_stab_TB_55c, @NlBetaFamily.augW_stab_D_55c,
    @NlBetaFamily.augW_mutContig_53l, @NlBetaFamily.semipar_iv_lamMin_same_53p,
    @NlBetaFamily.semipar_iv_lamMin_same_D_55c, @NlBetaFamily.semipar_iv_truth_53l,
    @NlBetaFamily.semipar_iv_truth_D_55c, @NlBetaFamily.semipar_iv_ml_H1_lin_55c,
    @NlBetaFamily.semipar_iv_ml_H1_lin_D_55c, @semiparIvMLStarH_55c, @NlBetaFamily.semipar_iv_onestep_star_lin_53p,
    @NlBetaFamily.semipar_iv_onestep_star_lin_D_55c, @NlBetaFamily.NlBetaAssH2_53o.exists_isMax_55c,
    @NlBetaFamily.nlbeta_c_H1_paper_55c, @NlBetaFamily.semipar_iv_aug_H1_55c, @SemiparIvR55c.famWP_ml_star_55c,
    @SemiparIvR53l.semipar_iv_witness_53l, @SemiparIvR53l.semipar_iv_witness_onestep_53l⟩

/-- **`thm:semipar`, paper level, all six branches.** Clause map in the module docstring. The only named
hypothesis in any conjunct is `NlBetaInfoEpsFromDesign_53p`, a premise of the general-jet (`_D_55c`) clauses of
branch (iv). -/
theorem semipar_paper_55c :
    (type_of% @semipar_paper_F_full) ∧
    (type_of% @semipar_noise_paper_53p) ∧
    (type_of% @semipar_iv_paper_55c) ∧
    (type_of% @SemiparGrid52e.HStar.semipar_grid_paper_52o) :=
  ⟨@semipar_paper_F_full, @semipar_noise_paper_53p, @semipar_iv_paper_55c,
    @SemiparGrid52e.HStar.semipar_grid_paper_52o⟩

end MLEJets.Bridge
