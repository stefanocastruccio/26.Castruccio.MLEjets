import MLEJets.Bridge.SemiparNoiseBundle_52l
import MLEJets.Bridge.SemiparNoisyCentre_52q
import MLEJets.Bridge.SemiparNoisyPostWorking_52q
import MLEJets.Bridge.SemiparNoisyLaw_52q
import MLEJets.Bridge.SemiparNoisyPostWorkingReml_52q
import MLEJets.Bridge.SemiparNoisyMLWorking_52q
import MLEJets.Bridge.SemiparNoisyOneStepWorking_52q

/-!
# `thm:semipar`, measurement-error branches (ii), (iii): paper-level bundle

`semipar_noise_paper_52q` collects the clauses of `thm:semipar` (supp/semipar.tex l.19–31, proof l.77–91) for branch (ii)
(the hypotheses of `thm:part2`(b), `ass:identeps` for the model `ϑ ↦ f_{ϑ,η₀}(1+h*)`) and branch (iii) (the first part of
`thm:part2`(a)(iii), designs without large gaps, `ass:identeps` for that model). Every clause in which `ass:identeps`
enters takes it in the paper's direction `KL(P_ϑ ‖ P⋆)` in the paper's local parameter. Unlike `semipar_noise_paper_52l`
it does not contain the 52f ML clauses with the `klM` direction (`semipar_noise_paper_full_52f`), nor the 52f limit law
with that direction, nor the 52l posteriors of the augmented experiment on the `h*`-model's scale, nor the 52l ML
expansion centred at `Γ⋆⁻¹Z⋆`, nor the 52f one-step clause for the augmented experiment (all superseded below).

Clause map (`thm:semipar`) → conjunct:

| clause | (ii) | (iii) |
|---|---|---|
| `lem:semiaug` (slice = working family, truth = `f⋆`, `JointC2`, `ass:nlnondeg` transfer) | `augN_ℓ_slice`, `augN_exp_truth`, `augN_noisyCov_Sig_slice`, `augN_jointC2`, `augN_nlNondegAt` | same |
| `ass:infoeps` of the `h*`-model at the truth (derived) | `augN_jetInfoLower_of_c1_52f` | `augN_jetInfoLower_52f` |
| (a) LAN at the truth; `Γ(ι(η*,0)) − Γ → 0`; contiguity; (b) minimax; (c) working ML (`η*` fixed / max over `H`): expansion on the `h*`-scale, attainment, law | `semipar_noisy_ii_klfwd_52l` | `semipar_noisy_iii_klfwd_52l` |
| (a) score of the working family at `(ϑ₀,η*)` vs `Z⋆` (`o_P(1)` under `P⋆` and the working law) | `semipar_noisy_score_ii_52l` | `semipar_noisy_score_iii_52l` |
| (a) "the same `Δₙ`, the same `Γₙ` to first order" | `augN_natΔ_ratio_52f`, `augN_c1_raw_52f` | same |
| (a)/(c) `Γₙ⁻¹Zₙ − Γ⋆ₙ⁻¹Z⋆ₙ → 0` (working vs `h*`-model centring) | `working_centre_52q` | same |
| (c) ML of the WORKING experiment (its likelihood, its scale `Δₙ`, `η*` fixed or max over `H`): `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)` and `⇒ N(0,Γ⁻¹)` along subsequences with the working `Γₙ → Γ`, all working quantities | `semipar_noisy_ml_working_ii_52q` | `semipar_noisy_ml_working_iii_52q` |
| (c) same, for the maximiser written in the augmented experiment's coordinates (`H₁ = {ι(η*,0)}`, `ι(H × {0})`) | `semipar_noisy_expand_centred_ii_52q`, `semipar_noisy_law_working_ii_52q` | `semipar_noisy_expand_centred_iii_52q`, `semipar_noisy_law_working_iii_52q` |
| (c) one-step estimator of the WORKING experiment (working score field at `η*`, working scale, `Î` admissible for the working information field, pilot and `Î` under `P⋆`): measurable, `= Γₙ⁻¹Zₙ + o_P(1)` | `semipar_noisy_onestep_working_ii_52q` | `semipar_noisy_onestep_working_iii_52q` |
| (c) posterior of the working family (known mean): working likelihood, nuisance prior on `H₁ ⊆ H`, prior on the working scale, `N(Γₙ⁻¹Zₙ, Γₙ⁻¹)` | `semipar_noisy_post_working_ii_52q` | `semipar_noisy_post_working_iii_52q` |
| (c) posterior of the working family, unknown mean (restricted likelihood and flat prior on `ξ`, every `ξ`), same form | `semipar_noisy_post_working_reml_ii_52q` | `semipar_noisy_post_working_reml_iii_52q` |
| admissible prior densities exist (bounded, continuous, positive at `ϑ₀`) | `bvmPrior_noisy_52h` | same |

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

/-- **`thm:semipar`, measurement-error branches (ii) and (iii), paper level**; clause map in
the module docstring. -/
theorem semipar_noise_paper_52q :
    -- `lem:semiaug`
    (type_of% @P1ScoreFamily.augN_ℓ_slice) ∧
    (type_of% @P1ScoreFamily.augN_exp_truth) ∧
    (type_of% @P1ScoreFamily.augN_noisyCov_Sig_slice) ∧
    (type_of% @P1ScoreFamily.augN_jointC2) ∧
    (type_of% @P1ScoreFamily.augN_nlNondegAt) ∧
    -- `ass:infoeps` of the `h*`-model at the truth
    (type_of% @P1ScoreFamily.augN_jetInfoLower_of_c1_52f) ∧
    (type_of% @P1ScoreFamily.augN_jetInfoLower_52f) ∧
    -- (a), (b), (c)-ML, `ass:identeps` in the paper's form
    (type_of% @P1ScoreFamily.semipar_noisy_ii_klfwd_52l) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_iii_klfwd_52l) ∧
    -- (a) score
    (type_of% @P1ScoreFamily.semipar_noisy_score_ii_52l) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_score_iii_52l) ∧
    -- (a) the same `Δₙ`, `Γₙ` to first order
    (type_of% @P1ScoreFamily.augN_natΔ_ratio_52f) ∧
    (type_of% @P1ScoreFamily.augN_c1_raw_52f) ∧
    (type_of% @P1ScoreFamily.working_centre_52q) ∧
    -- (c) working ML, working centring and scale
    (type_of% @P1ScoreFamily.semipar_noisy_ml_working_ii_52q) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_ml_working_iii_52q) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_expand_centred_ii_52q) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_expand_centred_iii_52q) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_law_working_ii_52q) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_law_working_iii_52q) ∧
    -- (c) one-step
    (type_of% @P1ScoreFamily.semipar_noisy_onestep_working_ii_52q) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_onestep_working_iii_52q) ∧
    -- (c) posterior of the working family
    (type_of% @P1ScoreFamily.semipar_noisy_post_working_ii_52q) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_post_working_iii_52q) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_post_working_reml_ii_52q) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_post_working_reml_iii_52q) ∧
    (type_of% @bvmPrior_noisy_52h) :=
  ⟨@P1ScoreFamily.augN_ℓ_slice, @P1ScoreFamily.augN_exp_truth, @P1ScoreFamily.augN_noisyCov_Sig_slice,
    @P1ScoreFamily.augN_jointC2, @P1ScoreFamily.augN_nlNondegAt, @P1ScoreFamily.augN_jetInfoLower_of_c1_52f,
    @P1ScoreFamily.augN_jetInfoLower_52f, @P1ScoreFamily.semipar_noisy_ii_klfwd_52l,
    @P1ScoreFamily.semipar_noisy_iii_klfwd_52l, @P1ScoreFamily.semipar_noisy_score_ii_52l,
    @P1ScoreFamily.semipar_noisy_score_iii_52l, @P1ScoreFamily.augN_natΔ_ratio_52f, @P1ScoreFamily.augN_c1_raw_52f,
    @P1ScoreFamily.working_centre_52q, @P1ScoreFamily.semipar_noisy_ml_working_ii_52q,
    @P1ScoreFamily.semipar_noisy_ml_working_iii_52q, @P1ScoreFamily.semipar_noisy_expand_centred_ii_52q,
    @P1ScoreFamily.semipar_noisy_expand_centred_iii_52q, @P1ScoreFamily.semipar_noisy_law_working_ii_52q,
    @P1ScoreFamily.semipar_noisy_law_working_iii_52q, @P1ScoreFamily.semipar_noisy_onestep_working_ii_52q,
    @P1ScoreFamily.semipar_noisy_onestep_working_iii_52q, @P1ScoreFamily.semipar_noisy_post_working_ii_52q,
    @P1ScoreFamily.semipar_noisy_post_working_iii_52q, @P1ScoreFamily.semipar_noisy_post_working_reml_ii_52q,
    @P1ScoreFamily.semipar_noisy_post_working_reml_iii_52q, @bvmPrior_noisy_52h⟩

end MLEJets.Bridge
