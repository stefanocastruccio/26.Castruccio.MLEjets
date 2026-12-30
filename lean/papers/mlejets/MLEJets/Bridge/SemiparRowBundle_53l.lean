import MLEJets.Bridge.SemiparRowBundle_52q
import MLEJets.Bridge.SemiparGridPaper_52o
import MLEJets.Bridge.SemiparIvWitnessLaw_53l
import MLEJets.Bridge.SemiparIvWitnessOS_53l

/-!
# `thm:semipar`, the whole row (branches (i)–(vi))

`semipar_iv_paper_53l` collects branch (iv) (`thm:part2`(c): unknown smoothness, measurement error) and
`semipar_paper_53l` the whole row of `thm:semipar` (supp/semipar.tex l.19–31).

## Branch (iv): clause → declaration map (all in `MLEJets.NlBeta.NlBetaFamily` unless noted)

Hypotheses (paper: "those of Theorem `thm:part2`(c)"): the working family's `ass:nlbeta`+`ass:F` package
`NlBetaAss_52m`, `ass:F`(iii) on `Θ'` (`QuNearF3w`), `Lₙ = log N_n`, `Kₙ → ∞`, locations in a bounded set, a
quasi-uniform design (fill distance `≤ C_h·Kₙ^{-1/d}` on a set with interior, LPR degree `m`), the noise set `S`;
the Setting's `h_⋆ : HStar d γ'` with `|∇_ω h_⋆| ≤ C_g w_{γ'}w₁` (`hg`).

| clause | `(τ,β)` jets | general jets (`ass:infoeps` of the working family as input) |
|---|---|---|
| `lem:semiaug`: `ass:nlbeta`/`ass:F`(iii) for the augmented family | `NlBetaAss_52m.aug_53l`, `QuNearF3w.aug_53l` | same |
| slice `t = 0` = working model (likelihood, score, information, norming, laws, raw set) | `augW_L_53l`, `augW_score_53l`, `augW_Info_53l`, `augW_Γn_53l`, `augW_QM_53l`, `augW_natΔ_53l`, `augW_rawSet_53l` | same; `augW_infoEps_53l` |
| (a) LAN at the truth of `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)` WITH THE WORKING `Δₙ`, and its `Γ⋆ₙ − Γₙ → 0` | `semipar_iv_lan_same_53l` | `semipar_iv_lan_same_J_53l` |
| (a) LAN at the truth (model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)`, its own natural norming) | `semipar_iv_lan_truth_53l` | `semipar_iv_lan_truth_J_53l` (`ass:infoeps` of the h⋆-model as input) |
| (a) same `Γₙ` to first order (c1), working score − `Z⋆ₙ` = `o_P(1)` under `f_⋆` (c2), contiguity (c3) | `semipar_iv_working_star_53l` (2nd conjunct, `AugStabConcl_53l`), `augW_stab_53l`, `augW_mutContig_53l` | `semipar_iv_working_star_J_53l`, `augW_stab_53l` |
| (b) minimax bound `Γₙ⁻¹` with `h_⋆` known | LAN above (Hájek–Le Cam consequence, not formalised in the library: `P2Model.LAN` docstring) | same |
| (b) attained at the truth by the ML of the `h_⋆`-model | `semipar_iv_truth_53l` (`semipar_iv_aug_53l`, `t₀ = 1`) | `semipar_iv_aug_J_53l` (`t₀ = 1`) |
| (b)/(c) attained by the WORKING ML (does not use `h_⋆`), nuisance fixed at `η₀`: `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and `= Γₙ⁻¹Z⋆ₙ + o_P(1)` under `f_⋆` | `semipar_iv_working_53l`, `semipar_iv_working_star_53l` | `semipar_iv_working_J_53l`, `semipar_iv_working_star_J_53l` |
| (c) the one-step estimator of the working family (nuisance at `η₀`; pilot `O_P(1)` and `Î` admissible under `f_⋆`): `= Γₙ⁻¹Zₙ + o_P(1)` and `= Γₙ⁻¹Z⋆ₙ + o_P(1)` under `f_⋆` | `semipar_iv_onestep_53l` | `semipar_iv_onestep_J_53l` |
| tool: prop:nlbeta(b), one-step at `η₀`, general `NlBetaFamily` | `nlbeta_onestep_gen_53l` | same |
| (c) example: `Δₙ⁻¹(ϑ̂−ϑ₀) ⇒ N(0,Γ⁻¹)` under `f_⋆` along every subsequence with `Γₙ → Γ` (working ML, measurable) | `semipar_iv_working_law_53l` | `semipar_iv_working_law_J_53l` |
| tool: LAN at `(ϑ₀,η₀)` for a general `NlBetaFamily` (prop:nlbeta(b), LAN part), any norming | `nlbeta_lan_53l`, `nlbeta_lan_gen_53l` | same |
| non-vacuity (non-Matérn truth `h_⋆ = (1+|ω|²)^{-d}`, Matérn `(τ,β)`, `d ≥ 4`, cube design) | `MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness_53l`, `…semipar_iv_witness_law_53l`, `…semipar_iv_witness_onestep_53l` | — |

 (2) for general jets with
power coordinates, `ass:infoeps` of the working family (and of the h⋆-model for LAN on its own scale) is an input, as
in `nlbeta_c_paper_J_53h`; (3) the limit law takes `Γ ≻ 0` as a premise (as `P2Model.asN_of_expand`), automatic from
the eigenvalue bound; (4) the minimax bound is the Hájek–Le Cam consequence of LAN, not formalised in the library.
The paper claims no posterior in (iv).

## The whole row (`semipar_paper_53l`)

| branch | declaration |
|---|---|
| (i) `thm:main1`(b) | `semipar_paper_F_full` |
| (ii), (iii) `thm:part2`(b), first part of (a)(iii) | `semipar_noise_paper_52q` |
| (iv) `thm:part2`(c) | `semipar_iv_paper_53l` |
| (v), (vi) grids, `thm:globalmle` | `SemiparGrid52e.HStar.semipar_grid_paper_52o` |

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

/-- **`thm:semipar`, branch (iv), paper level** (clause map in the module docstring). -/
theorem semipar_iv_paper_53l :
    -- lem:semiaug for the general noisy family
    (type_of% @MLEJets.NlBeta.NlBetaFamily.NlBetaAss_52m.aug_53l) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.QuNearF3w.aug_53l) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.augW_L_53l) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.augW_natΔ_53l) ∧
    -- (a) LAN at the truth, same Δ, same Γ to first order
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_lan_same_53l) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_lan_same_J_53l) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_lan_truth_53l) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_lan_truth_J_53l) ∧
    -- (a) (c1)–(c3)
    (type_of% @MLEJets.NlBeta.NlBetaFamily.augW_stab_53l) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.augW_mutContig_53l) ∧
    -- (b) efficient ML of the h⋆-model at the truth
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_truth_53l) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_aug_J_53l) ∧
    -- (c) the working ML, nuisance fixed at η₀, under f⋆
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_working_53l) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_working_star_53l) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_working_J_53l) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_working_star_J_53l) ∧
    -- (c) the one-step estimator of the working family under f⋆
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_onestep_53l) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_onestep_J_53l) ∧
    -- (c) the limit law of the working ML under f⋆
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_working_law_53l) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.semipar_iv_working_law_J_53l) ∧
    -- non-vacuity
    (type_of% @MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness_53l) ∧
    (type_of% @MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness_law_53l) ∧
    (type_of% @MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness_onestep_53l) :=
  ⟨@MLEJets.NlBeta.NlBetaFamily.NlBetaAss_52m.aug_53l, @MLEJets.NlBeta.NlBetaFamily.QuNearF3w.aug_53l,
    @MLEJets.NlBeta.NlBetaFamily.augW_L_53l, @MLEJets.NlBeta.NlBetaFamily.augW_natΔ_53l,
    @MLEJets.NlBeta.NlBetaFamily.semipar_iv_lan_same_53l, @MLEJets.NlBeta.NlBetaFamily.semipar_iv_lan_same_J_53l,
    @MLEJets.NlBeta.NlBetaFamily.semipar_iv_lan_truth_53l, @MLEJets.NlBeta.NlBetaFamily.semipar_iv_lan_truth_J_53l,
    @MLEJets.NlBeta.NlBetaFamily.augW_stab_53l, @MLEJets.NlBeta.NlBetaFamily.augW_mutContig_53l,
    @MLEJets.NlBeta.NlBetaFamily.semipar_iv_truth_53l, @MLEJets.NlBeta.NlBetaFamily.semipar_iv_aug_J_53l,
    @MLEJets.NlBeta.NlBetaFamily.semipar_iv_working_53l, @MLEJets.NlBeta.NlBetaFamily.semipar_iv_working_star_53l,
    @MLEJets.NlBeta.NlBetaFamily.semipar_iv_working_J_53l,
    @MLEJets.NlBeta.NlBetaFamily.semipar_iv_working_star_J_53l,
    @MLEJets.NlBeta.NlBetaFamily.semipar_iv_onestep_53l, @MLEJets.NlBeta.NlBetaFamily.semipar_iv_onestep_J_53l,
    @MLEJets.NlBeta.NlBetaFamily.semipar_iv_working_law_53l, @MLEJets.NlBeta.NlBetaFamily.semipar_iv_working_law_J_53l,
    @MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness_53l, @MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness_law_53l,
    @MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness_onestep_53l⟩

/-- **`thm:semipar`, paper level, all six branches**: (i) `semipar_paper_F_full`; (ii), (iii)
`semipar_noise_paper_52q`; (iv) `semipar_iv_paper_53l`; (v), (vi) `SemiparGrid52e.HStar.semipar_grid_paper_52o`. -/
theorem semipar_paper_53l :
    (type_of% @semipar_paper_F_full) ∧
    (type_of% @semipar_noise_paper_52q) ∧
    (type_of% @semipar_iv_paper_53l) ∧
    (type_of% @SemiparGrid52e.HStar.semipar_grid_paper_52o) :=
  ⟨@semipar_paper_F_full, @semipar_noise_paper_52q, @semipar_iv_paper_53l,
    @SemiparGrid52e.HStar.semipar_grid_paper_52o⟩

end MLEJets.Bridge
