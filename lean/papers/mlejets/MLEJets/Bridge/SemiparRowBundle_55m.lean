import MLEJets.Bridge.SemiparLan_55m
import MLEJets.Bridge.InfoEpsFromDesign_55h

/-!
# `thm:semipar`, the bundle after the review of 55k and the second reading of 55l

Paper: `supp/semipar.tex`, `thm:semipar`. No named hypothesis is left in any clause of `semipar_paper_55m`.

| branch | hypotheses of | declaration |
|---|---|---|
| (i) | `thm:main1`(b) | `semipar_paper_F_full`; LAN with the score limit: `semipar_lan_i_55m`; posterior with no premise on it: `semipar_bvm_uncond_55l` |
| (ii) | `thm:part2`(b) | `semipar_noise_paper_53p`, conjuncts (ii); LAN, minimax bound and attainment in the paper's coordinate: `semipar_lan_lin_55m`, `semipar_ii_lamMin_lin_55i`, `semipar_ml_attains_lin_55k` |
| (iii) | first part of `thm:part2`(a)(iii) | designs without large gaps: `semipar_noise_paper_53p`, conjuncts (iii), `semipar_iii_lamMin_lin_55i`, `infoEpsJet_of_nlNondeg_52v` with `semipar_ml_attains_lin_55k`; `ass:nlregular` designs: `infoEpsJet_locreg_55i` gives the design input `InfoEpsJet` of every (ii) theorem |
| (iv) | `thm:part2`(c) | `semipar_iv_paper_55m`, both design classes |
| (v), (vi) | `thm:main1`(b) on grids; `thm:globalmle` | `SemiparGrid52e.HStar.semipar_grid_paper_55m`: as `semipar_grid_paper_52o`, with the working ML at `η*` in (vi) under `thm:globalmle`'s own hypotheses (`semipar_globalmle_working_55l`) and the score limit in (vi) (`semipar_globalmle_score_55m`) |

The LAN, minimax and attainment conjuncts of `semipar_noise_paper_53p` inherited from 52l use the logarithm of the noise variance
as local coordinate; the statements in the paper's coordinate are the `_lin_` ones.

## Branch (iv), clause → declaration

| clause | declaration |
|---|---|
| lem:semiaug | `NlBetaAss_52m.aug_53l`, `QuNearF3w.aug_53l`, `NlBetaAssH2_53o.aug_55c` |
| (a) LAN at `f_⋆`, working `Δₙ`, `Γ⋆ₙ − Γₙ → 0`; (c1)–(c3); contiguity | `semipar_iv_lan_same_55k`, `augW_stab_55k`, `augW_mutContig_53l` |
| (a) LAN, `σ_ε²` itself | `semipar_iv_lan_lin_55l` |
| (b) minimax bound, `σ_ε²` itself | `semipar_iv_lamMin_lin_55k` |
| (b) attained with `h_⋆` known; without it: the (c) rows | `semipar_iv_truth_55k` |
| (c) working ML, nuisance at any `η* ∈ H` or over any `H₁ ⊆ H` | `semipar_iv_ml_H1_lin_55f` |
| (c) one-step, nuisance at any `η* ∈ H` | `semipar_iv_onestep_star_lin_55k` |
| existence of the ML | `NlBetaAssH2_53o.exists_isMax_55c` |
| non-vacuity, genuine nuisance, `h_⋆ ≠ 0` | `SemiparIvR55c.famWP_ml_star_55c` |
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MLEJets.NlBeta

namespace SemiparGrid52e.HStar

/-- **`thm:semipar`, branches (v), (vi), grids**: `semipar_grid_paper_52o` with the working ML at `η*` in (vi) under
`thm:globalmle`'s own hypotheses. -/
theorem semipar_grid_paper_55m :
    -- (v)(a)
    (type_of% @semipar_grid_lan_52e) ∧
    (type_of% @semipar_grid_score_52e) ∧
    -- (v)(b)
    (type_of% @semipar_grid_lam_truth_52e) ∧
    -- (v)(c) ML (working estimator; fixed or maximised nuisance)
    (type_of% @semipar_grid_working_ML_conv_52e) ∧
    (type_of% @semipar_grid_working_ML_52e) ∧
    -- (v)(c) one-step (working estimator)
    (type_of% @semipar_grid_working_onestep_52e) ∧
    -- (v)(c) posterior (working likelihood, working nuisance prior; proper, unconditional)
    (type_of% @semipar_grid_working_bvm_52o) ∧
    -- (vi)(a)–(b)
    (type_of% @semipar_globalmle_lan_52e) ∧
    (type_of% @semipar_globalmle_score_55m) ∧
    (type_of% @semipar_globalmle_gridF_52e) ∧
    -- (vi)(c) ML (working estimator), nuisance fixed / maximised
    (type_of% @semipar_globalmle_working_55l) ∧
    (type_of% @semipar_globalmle_working_joint_52i) ∧
    -- (vi)(c) one-step (working estimator; pilot and `Î` under the truth)
    (type_of% @semipar_globalmle_working_onestep_52i) ∧
    (type_of% @semipar_globalmle_onestep_truth_52i) :=
  ⟨@semipar_grid_lan_52e, @semipar_grid_score_52e, @semipar_grid_lam_truth_52e,
    @semipar_grid_working_ML_conv_52e, @semipar_grid_working_ML_52e, @semipar_grid_working_onestep_52e,
    @semipar_grid_working_bvm_52o, @semipar_globalmle_lan_52e, @semipar_globalmle_score_55m, @semipar_globalmle_gridF_52e,
    @semipar_globalmle_working_55l, @semipar_globalmle_working_joint_52i, @semipar_globalmle_working_onestep_52i,
    @semipar_globalmle_onestep_truth_52i⟩

end SemiparGrid52e.HStar

/-- **`thm:semipar`, branch (iv)**, both design classes of `prop:nlbeta`; clause map in the module docstring. -/
theorem semipar_iv_paper_55m :
    (type_of% @NlBetaFamily.NlBetaAss_52m.aug_53l) ∧
    (type_of% @NlBetaFamily.QuNearF3w.aug_53l) ∧
    (type_of% @NlBetaFamily.NlBetaAssH2_53o.aug_55c) ∧
    (type_of% @NlBetaFamily.semipar_iv_lan_same_55k) ∧
    (type_of% @NlBetaFamily.semipar_iv_lan_lin_55l) ∧
    (type_of% @NlBetaFamily.augW_stab_55k) ∧
    (type_of% @NlBetaFamily.augW_mutContig_53l) ∧
    (type_of% @NlBetaFamily.semipar_iv_lamMin_lin_55k) ∧
    (type_of% @NlBetaFamily.semipar_iv_truth_55k) ∧
    (type_of% @NlBetaFamily.semipar_iv_ml_H1_lin_55f) ∧
    (type_of% @NlBetaFamily.semipar_iv_onestep_star_lin_55k) ∧
    (type_of% @NlBetaFamily.NlBetaAssH2_53o.exists_isMax_55c) ∧
    (type_of% @SemiparIvR55c.famWP_ml_star_55c) :=
  ⟨@NlBetaFamily.NlBetaAss_52m.aug_53l, @NlBetaFamily.QuNearF3w.aug_53l, @NlBetaFamily.NlBetaAssH2_53o.aug_55c,
    @NlBetaFamily.semipar_iv_lan_same_55k, @NlBetaFamily.semipar_iv_lan_lin_55l, @NlBetaFamily.augW_stab_55k, @NlBetaFamily.augW_mutContig_53l,
    @NlBetaFamily.semipar_iv_lamMin_lin_55k, @NlBetaFamily.semipar_iv_truth_55k,
    @NlBetaFamily.semipar_iv_ml_H1_lin_55f, @NlBetaFamily.semipar_iv_onestep_star_lin_55k,
    @NlBetaFamily.NlBetaAssH2_53o.exists_isMax_55c, @SemiparIvR55c.famWP_ml_star_55c⟩

/-- **`thm:semipar`, all six branches.** Clause map in the module docstring; no named hypothesis. -/
theorem semipar_paper_55m :
    -- (i)
    (type_of% @semipar_paper_F_full) ∧
    (type_of% @semipar_lan_i_55m) ∧
    (type_of% @semipar_bvm_uncond_55l) ∧
    -- (ii), (iii)
    (type_of% @semipar_noise_paper_53p) ∧
    (type_of% @P1ScoreFamily.semipar_lan_lin_55m) ∧
    (type_of% @P1ScoreFamily.semipar_ii_lamMin_lin_55i) ∧
    (type_of% @P1ScoreFamily.semipar_iii_lamMin_lin_55i) ∧
    (type_of% @P1ScoreFamily.semipar_ml_attains_lin_55k) ∧
    (type_of% @NoisyScaleR52v.infoEpsJet_of_nlNondeg_52v) ∧
    (type_of% @P1ScoreFamily.infoEpsJet_locreg_55i) ∧
    -- (iv)
    (type_of% @semipar_iv_paper_55m) ∧
    -- (v), (vi)
    (type_of% @SemiparGrid52e.HStar.semipar_grid_paper_55m) :=
  ⟨@semipar_paper_F_full, @semipar_lan_i_55m, @semipar_bvm_uncond_55l, @semipar_noise_paper_53p, @P1ScoreFamily.semipar_lan_lin_55m,
    @P1ScoreFamily.semipar_ii_lamMin_lin_55i,
    @P1ScoreFamily.semipar_iii_lamMin_lin_55i, @P1ScoreFamily.semipar_ml_attains_lin_55k,
    @NoisyScaleR52v.infoEpsJet_of_nlNondeg_52v, @P1ScoreFamily.infoEpsJet_locreg_55i, @semipar_iv_paper_55m,
    @SemiparGrid52e.HStar.semipar_grid_paper_55m⟩

end MLEJets.Bridge
