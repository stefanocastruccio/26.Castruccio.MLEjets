import MLEJets.Bridge.SemiparNoisyOneStep_52f
import MLEJets.Bridge.ThmPart2BTruth_52f

/-!
# `thm:semipar`, measurement-error branches (ii) and (iii): bundle

* **`semipar_noise_paper_52f`**: for the working family `P` (noisy, known smoothness), the deviation `h*`
  (`HStar`), the augmented family `P.augN A hs` (`lem:semiaug`):
  - `lem:semiaug`: the slice `t = 0` is the working family (`augN_ℓ_slice`, `augN_noisyCov_Sig_slice`), the truth is
    `f_{ϑ,η₀}(1+h*)` (`augN_exp_truth`), `ass:score`(a) transfers (`augN_jointC2`), `ass:nlnondeg` transfers
    (`augN_nlNondegAt`);
  - `ass:infoeps` at the truth of the `h*`-model, from the working family (`augN_jetInfoLower_of_c1_52f`, branch
    (ii)) or from `ass:nlnondeg` on designs without large gaps (`augN_jetInfoLower_52f`, branch (iii));
  - (a), (b), (c) for ML: `semipar_noisy_ii_paper_52f`, `semipar_noisy_iii_paper_52f`;
  - (c) for the one-step estimator: `semipar_noisy_onestep_ii_52f`, `semipar_noisy_onestep_iii_52f`.
  The posterior clause of (c) is not included.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

/-- **`thm:semipar`, measurement-error branches (ii) and (iii)**, all clauses but the posterior. -/
theorem semipar_noise_paper_52f :
    (type_of% @P1ScoreFamily.augN_ℓ_slice) ∧
    (type_of% @P1ScoreFamily.augN_exp_truth) ∧
    (type_of% @P1ScoreFamily.augN_noisyCov_Sig_slice) ∧
    (type_of% @P1ScoreFamily.augN_jointC2) ∧
    (type_of% @P1ScoreFamily.augN_nlNondegAt) ∧
    (type_of% @P1ScoreFamily.augN_jetInfoLower_of_c1_52f) ∧
    (type_of% @P1ScoreFamily.augN_jetInfoLower_52f) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_ii_paper_52f) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_iii_paper_52f) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_onestep_ii_52f) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_onestep_iii_52f) :=
  ⟨@P1ScoreFamily.augN_ℓ_slice, @P1ScoreFamily.augN_exp_truth, @P1ScoreFamily.augN_noisyCov_Sig_slice,
    @P1ScoreFamily.augN_jointC2, @P1ScoreFamily.augN_nlNondegAt, @P1ScoreFamily.augN_jetInfoLower_of_c1_52f,
    @P1ScoreFamily.augN_jetInfoLower_52f, @P1ScoreFamily.semipar_noisy_ii_paper_52f,
    @P1ScoreFamily.semipar_noisy_iii_paper_52f, @P1ScoreFamily.semipar_noisy_onestep_ii_52f,
    @P1ScoreFamily.semipar_noisy_onestep_iii_52f⟩

end MLEJets.Bridge
