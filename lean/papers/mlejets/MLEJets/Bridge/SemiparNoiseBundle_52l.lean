import MLEJets.Bridge.SemiparNoisyNorming_52f
import MLEJets.Bridge.SemiparNoisyPost_52l
import MLEJets.Bridge.SemiparNoisyPostReml_52l
import MLEJets.Bridge.SemiparNoisyScore_52l
import MLEJets.Bridge.SemiparNoisyKL_52l
import MLEJets.Bridge.SemiparNoisyWorkingScale_52l
import MLEJets.Bridge.BvmPrior_52h

/-!
# `thm:semipar`, measurement-error branches (ii), (iii): final bundle

`semipar_noise_paper_52l` collects, for the working family `P` (noisy, known smoothness), the deviation `h*`
(`HStar`) and the augmented family `P.augN A hs` (`lem:semiaug`, nuisance `ι(η,t)`, truth `ι(η₀,1)`):

Clause map (supp/semipar.tex, `thm:semipar`, branches (ii) `thm:part2`(b) and (iii) first part of `thm:part2`(a)(iii)):

* `lem:semiaug`, `ass:infoeps` of the `h*`-model at the truth, (a)-(c) ML (`ass:identeps` as a `klM` bound),
  one-step, (c1) against the working family, `Δ⋆/Δ → 1`, limit law on the working scale:
  `semipar_noise_paper_full_52f`;
* (a) score clause for the experiment's own score `X.Z` (`ConvP` under `P⋆` and under the working law at `η*`):
  `semipar_noisy_score_ii_52l`, `semipar_noisy_score_iii_52l` (transfer: `P2CovData.convP_score_sub_of_model_52l`);
* (a), (b), (c)-ML with `ass:identeps` for the `h*`-model in the paper's form (`KL(P_ϑ ‖ P⋆)`, paper's local
  parameter): `semipar_noisy_ii_klfwd_52l`, `semipar_noisy_iii_klfwd_52l` (conversion
  `hkl_locS_of_klFwd_lin_52l`);
* (c) ML expansion on the working family's scale `Δₙ`: `semipar_noisy_expand_working_ii_52l`,
  `semipar_noisy_expand_working_iii_52l`;
* (c) posterior ("`thm:lk-main`(f) with `π_H` the image of the nuisance prior on `H × {0}`"), known mean:
  `semipar_noisy_post_ii_52l`, `semipar_noisy_post_iii_52l`; unknown mean (restricted likelihood, flat prior on `ξ`):
  `semipar_noisy_post_reml_ii_52l`, `semipar_noisy_post_reml_iii_52l`; the slice `ι(H × {0}) ⊆ ι(H × [0,1])`:
  `slice_sub_semiparHA_52l`, `slice_mem_semiparHA_52l`; admissibility of a prior density (bounded, continuous and
  positive at `ϑ₀`): `bvmPrior_noisy_52h`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

/-- **`thm:semipar`, measurement-error branches (ii) and (iii), all clauses**. -/
theorem semipar_noise_paper_52l :
    (type_of% @semipar_noise_paper_full_52f) ∧
    (type_of% @P2CovData.convP_score_sub_of_model_52l) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_score_ii_52l) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_score_iii_52l) ∧
    (type_of% @P1ScoreFamily.hkl_locS_of_klFwd_lin_52l) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_ii_klfwd_52l) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_iii_klfwd_52l) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_expand_working_ii_52l) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_expand_working_iii_52l) ∧
    (type_of% @P1ScoreFamily.slice_sub_semiparHA_52l) ∧
    (type_of% @P1ScoreFamily.slice_mem_semiparHA_52l) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_post_ii_52l) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_post_iii_52l) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_post_reml_ii_52l) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_post_reml_iii_52l) ∧
    (type_of% @bvmPrior_noisy_52h) :=
  ⟨@semipar_noise_paper_full_52f, @P2CovData.convP_score_sub_of_model_52l,
    @P1ScoreFamily.semipar_noisy_score_ii_52l, @P1ScoreFamily.semipar_noisy_score_iii_52l,
    @P1ScoreFamily.hkl_locS_of_klFwd_lin_52l, @P1ScoreFamily.semipar_noisy_ii_klfwd_52l,
    @P1ScoreFamily.semipar_noisy_iii_klfwd_52l, @P1ScoreFamily.semipar_noisy_expand_working_ii_52l,
    @P1ScoreFamily.semipar_noisy_expand_working_iii_52l, @P1ScoreFamily.slice_sub_semiparHA_52l,
    @P1ScoreFamily.slice_mem_semiparHA_52l, @P1ScoreFamily.semipar_noisy_post_ii_52l,
    @P1ScoreFamily.semipar_noisy_post_iii_52l, @P1ScoreFamily.semipar_noisy_post_reml_ii_52l,
    @P1ScoreFamily.semipar_noisy_post_reml_iii_52l, @bvmPrior_noisy_52h⟩

end MLEJets.Bridge
