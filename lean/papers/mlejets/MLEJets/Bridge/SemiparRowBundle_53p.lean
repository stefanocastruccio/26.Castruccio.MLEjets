import MLEJets.Bridge.SemiparRowBundle_53l
import MLEJets.Bridge.SemiparIvMinimax_53p
import MLEJets.Bridge.SemiparIvOneStepLin_53p

/-!
# `thm:semipar`, the whole row, with review 53l's D2, D4 and the `η*` one-step fixed

Paper: supp/semipar.tex. Review: `review_thm_semipar_53l` (defects D1–D4, minor points m1–m8).

## What changed relative to `semipar_paper_53l`

* **D2 (branch (iv)(b), the local asymptotic minimax bound).** The bound is now stated, in the sense of
  `thm:efficiency`(a) (`LamMinimaxAt`). It holds for the model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)` at its truth `f_⋆`, ON THE
  WORKING SCALE `Δₙ`, together with `Γ⋆ₙ − Γₙ → 0`, so the bound is the working `Γₙ⁻¹`:
  `semipar_iv_lamMin_same_53p` (`(τ,β)` jets) and `semipar_iv_lamMin_same_J_53p` (general jets, `ass:infoeps` as
  input). The tools are `lamMin_of_rep_53p` and `nlbeta_lamMin_gen_53p`. Correction (review m2): the 53l statement
  "the minimax bound is not formalised in the library" was wrong; `LamMinimaxAt` exists (Bridge/LamMinimax.lean).
* **D1, one-step part (branch (iv)(c)).** The one-step estimator now has its nuisance held at ANY `η* ∈ H`, not
  only at `η₀`. Tools:
  * `nlbeta_onestep_star_53p`: `prop:nlbeta`(b), one-step at `η*`, for a general `NlBetaFamily`. Its proof uses the
    family rebased at `η*` with the SAME norming, local ingredients only, (c1)–(c3) at `η*`
    (`nlbeta_stab_eta_nat_ev_52u`), contiguity, and `expand_of_rebased`.
  * Transfer to `f_⋆`: `semipar_iv_onestep_star_{J_,}53p`, in the logarithmic chart, with the limit law (review m4).
* **D4 (noise coordinate, branches (ii), (iii), (iv)).** The ML and one-step conclusions are restated in the
  paper's coordinate `Δₙ⁻¹(ϑ̂ − ϑ₀)`, with `σ_ε²` linear.
  * Lemma (i), `convP_noisyLinH_53p`: if `uₙ = O_P(1)` and `Δₙ,ε → 0`, then
    `noisyLinH uₙ − uₙ = o_P(1)`. `noisyLinH_noise_53p` and `linU_noise_53p` show that `noisyLinH` IS the paper's
    coordinate.
  * Lemma (ii): the paper's one-step `ṽ + Î_lin⁻¹sc_lin(ṽ,η*)` (`oneStepLin_53p`, `oneStepLinP_53p`) is compared
    with the log-chart one-step at pilot `noisyLinG ṽ` and `Î = diag(k)Î_lin diag(k)` by
    `inv_diag_conj_mulVec_53p`, `linH_step_sub_le_53p` and `convP_onestep_lin_53p`. The score in the paper's
    coordinate is identified by the chain rule (`hasDerivAt_linG_ray_53p`, `noisyLinG_add_single_castSucc_53p`).
    Admissibility is transferred by `convP_admissible_lin_53p`.
  * Restatements:
    * (ii), (iii) ML: `semipar_noisy_ml_working_lin_{ii,iii}_53p`;
    * (ii), (iii) one-step: `semipar_noisy_onestep_working_lin_{ii,iii}_53p`;
    * (iv) ML: `semipar_iv_working_lin_{J_,}53p`;
    * (iv) one-step at any `η* ∈ H`: `semipar_iv_onestep_star_lin_{J_,}53p`.

    No hypothesis is added beyond those of the log-chart statements. The pilot and `Î` are now hypothesised in
    the paper's coordinate.
* m1: the new (iv) statements carry no abstract `P2Design` parameters; they are instantiated inside the proofs
  (`trivDesign`).
* m3: `semipar_iv_lan_truth_J_53l` (LAN on the h⋆-model's own scale, with `ass:infoeps` of the h⋆-model as input) is
  dropped from the bundle. The paper's (a) is the same-`Δ` form `semipar_iv_lan_same_{J_,}53l`.
* m5: `IsOneStep`'s guard. The paper-coordinate one-step `oneStepLinP_53p` has none. In the proof, the auxiliary
  log-chart one-step is taken with `𝒰ₙ = ℝ^{q+1}`; when `det Î = 0` both estimators coincide.

## Branch (iv): clause → declaration map (namespace `MLEJets.NlBeta.NlBetaFamily` unless noted)

| clause | `(τ,β)` jets | general jets (`ass:infoeps` of the working family as input, D3) |
|---|---|---|
| lem:semiaug | `NlBetaAss_52m.aug_53l`, `QuNearF3w.aug_53l`, `augW_L_53l`, `augW_natΔ_53l` | same |
| (a) LAN at `f_⋆` with the working `Δₙ`, `Γ⋆ₙ − Γₙ → 0` | `semipar_iv_lan_same_53l` | `semipar_iv_lan_same_J_53l` |
| (a) (c1)–(c3), contiguity | `augW_stab_53l`, `augW_mutContig_53l` | same |
| (b) local asymptotic minimax bound `Γₙ⁻¹` on the scale `Δₙ` | `semipar_iv_lamMin_same_53p` | `semipar_iv_lamMin_same_J_53p` |
| (b) attained when `h_⋆` is known | `semipar_iv_truth_53l` | `semipar_iv_aug_J_53l` |
| (c) working ML, nuisance at `η₀`, paper's coordinate: `Γₙ⁻¹Zₙ`, `Γₙ⁻¹Z⋆ₙ`, limit law | `semipar_iv_working_lin_53p` | `semipar_iv_working_lin_J_53p` |
| (c) paper's one-step, nuisance at ANY `η* ∈ H`: `Γₙ⁻¹Zₙ`, `Γₙ⁻¹Z⋆ₙ`, limit law | `semipar_iv_onestep_star_lin_53p` | `semipar_iv_onestep_star_lin_J_53p` |
| tool: one-step at `η*` (log chart), under `P₀` and under `f_⋆` | `nlbeta_onestep_star_53p`, `semipar_iv_onestep_star_53p` | `semipar_iv_onestep_star_J_53p` |
| non-vacuity (`η* = η₀`, log chart, same hypotheses) | `MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness{,_law,_onestep}_53l` | — |

The paper claims no posterior in (iv).

## Exactly two items remain (named hypotheses of `semipar_paper_full_53p`)

1. **D1, ML part**, `SemiparIvMLStarH_53p`. The working ML with the nuisance fixed at `η* ∈ H`, or maximised
   over `H`, expands under `f_⋆` as `Γₙ⁻¹Zₙ + o_P(1)` in the paper's coordinate. This needs prop:nlbeta(c) /
   far-U(b) over `H₁ = {(η*,0)}` or `H×{0}` for the augmented family. Above, the ML is at `η₀`
   (`H₁ = {η₀}`).
2. **D3**, `NlBetaInfoEpsFromDesign_53p`. `ass:infoeps` of the working family for general (power-coordinate) jets,
   derived from `NlBetaAss_52m`, `QuNearF3w` and the quasi-uniform design. This is `infoEps_TB_53l` without the
   restriction `h2 : ∀ b, b = iτ ∨ b = iβ`. With it, every `_J_` clause above loses its `hIE` premise.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton
open MLEJets.NlBeta
open MLEJets.Bridge.SemiparGrid52e (augJ)

/-- **Remaining item 1 (D1, ML part), as a named hypothesis.** For a general `NlBetaFamily` under the hypotheses
of `semipar_iv_working_lin_J_53p`, take any `η* ∈ H` and `H₁ ∈ {{η*}, H}`. Every exact maximiser of the WORKING
likelihood over `noisyRawSet × H₁` that is a stage statistic then satisfies, under `f_⋆`,
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`, in the paper's coordinate (`linU_53p`). -/
def SemiparIvMLStarH_53p : Prop :=
  ∀ {d q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) {γ' : ℝ} (hs : HStar d γ')
    (hγ : 0 ≤ γ')
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {c C : ℝ},
    P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C →
    ∀ {Cg : ℝ}, 0 ≤ Cg →
    (∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹)) →
    ∀ {CG : ℝ}, P.QuNearF3w Θ' γ CG →
    ∀ {S : Set ℝ}, S ∈ 𝓝 σ0sq → ∀ {κ0 : ℝ}, (∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0) →
    (∀ n, L n = Lsc P.β0 (K n)) → Tendsto K atTop atTop →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K), 1 ≤ d →
    ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    ∀ ηs ∈ H, ∀ H₁ ∈ ({{ηs}, H} : Set (Set (P2Vec r))),
    ∀ (uh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)) (eh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec r),
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).IsMax
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).L
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh →
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh →
      TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω) -
          P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
            P.η0)⁻¹
          (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Z n P.η0 ω))
        atTop 0

/-- **Remaining item 2 (D3), as a named hypothesis.** `ass:infoeps` of a general `NlBetaFamily`, with power
coordinates allowed, follows from `NlBetaAss_52m`, `QuNearF3w` and a quasi-uniform design. This is
`NlBetaAss_52m.infoEps_TB_53l` without its restriction to `(τ,β)` jets. -/
def NlBetaInfoEpsFromDesign_53p : Prop :=
  ∀ {d q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ), 0 < σ0sq →
    ∀ {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ},
    P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C →
    ∀ {CG : ℝ}, P.QuNearF3w Θ' γ CG →
    (∀ n, L n = Lsc P.β0 (K n)) → Tendsto K atTop atTop →
    ∀ (A : P2Atoms (q + 1) r K), 1 ≤ d →
    ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j))

/-- **`thm:semipar`, branches (ii), (iii), with the noise coordinate fixed (D4)**: the 52q bundle plus the ML and
the paper's one-step of the working family in the paper's coordinate (`σ_ε²` linear), and the bridging lemmas. -/
theorem semipar_noise_paper_53p :
    (type_of% @semipar_noise_paper_52q) ∧
    -- (c) ML of the working family, paper's coordinate
    (type_of% @P1ScoreFamily.semipar_noisy_ml_working_lin_ii_53p) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_ml_working_lin_iii_53p) ∧
    -- (c) the paper's one-step of the working family (nuisance at `η*`), paper's coordinate
    (type_of% @P1ScoreFamily.semipar_noisy_onestep_working_lin_ii_53p) ∧
    (type_of% @P1ScoreFamily.semipar_noisy_onestep_working_lin_iii_53p) ∧
    -- bridging lemmas (review D4 (i), (ii)) and the chain rule identifying the paper's score
    (type_of% @noisyLinH_noise_53p) ∧
    (type_of% @convP_noisyLinH_53p) ∧
    (type_of% @convP_onestep_lin_53p) ∧
    (type_of% @hasDerivAt_linG_ray_53p) ∧
    (type_of% @noisyLinG_add_single_castSucc_53p) :=
  ⟨@semipar_noise_paper_52q, @P1ScoreFamily.semipar_noisy_ml_working_lin_ii_53p,
    @P1ScoreFamily.semipar_noisy_ml_working_lin_iii_53p, @P1ScoreFamily.semipar_noisy_onestep_working_lin_ii_53p,
    @P1ScoreFamily.semipar_noisy_onestep_working_lin_iii_53p, @noisyLinH_noise_53p, @convP_noisyLinH_53p,
    @convP_onestep_lin_53p, @hasDerivAt_linG_ray_53p, @noisyLinG_add_single_castSucc_53p⟩

/-- **`thm:semipar`, branch (iv), paper level, with D2, D4 and the `η*` one-step fixed** (clause map in the module
docstring). -/
theorem semipar_iv_paper_53p :
    -- lem:semiaug
    (type_of% @NlBetaFamily.NlBetaAss_52m.aug_53l) ∧
    (type_of% @NlBetaFamily.QuNearF3w.aug_53l) ∧
    (type_of% @NlBetaFamily.augW_L_53l) ∧
    (type_of% @NlBetaFamily.augW_natΔ_53l) ∧
    -- (a) LAN at the truth with the working Δ, same Γ to first order; (c1)–(c3)
    (type_of% @NlBetaFamily.semipar_iv_lan_same_53l) ∧
    (type_of% @NlBetaFamily.semipar_iv_lan_same_J_53l) ∧
    (type_of% @NlBetaFamily.augW_stab_53l) ∧
    (type_of% @NlBetaFamily.augW_mutContig_53l) ∧
    -- (b) the local asymptotic minimax bound on the working scale (D2)
    (type_of% @NlBetaFamily.semipar_iv_lamMin_same_53p) ∧
    (type_of% @NlBetaFamily.semipar_iv_lamMin_same_J_53p) ∧
    -- (b) attained when h⋆ is known
    (type_of% @NlBetaFamily.semipar_iv_truth_53l) ∧
    (type_of% @NlBetaFamily.semipar_iv_aug_J_53l) ∧
    -- (c) the working ML (nuisance at η₀), paper's coordinate (D4)
    (type_of% @NlBetaFamily.semipar_iv_working_lin_53p) ∧
    (type_of% @NlBetaFamily.semipar_iv_working_lin_J_53p) ∧
    -- (c) the paper's one-step, nuisance at any η* ∈ H, paper's coordinate (D1 one-step, D4)
    (type_of% @NlBetaFamily.semipar_iv_onestep_star_lin_53p) ∧
    (type_of% @NlBetaFamily.semipar_iv_onestep_star_lin_J_53p) ∧
    -- tools: prop:nlbeta(b) one-step at η* and minimax for a general family
    (type_of% @NlBetaFamily.nlbeta_onestep_star_53p) ∧
    (type_of% @NlBetaFamily.nlbeta_lamMin_gen_53p) ∧
    -- non-vacuity (53l witnesses)
    (type_of% @MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness_53l) ∧
    (type_of% @MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness_law_53l) ∧
    (type_of% @MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness_onestep_53l) :=
  ⟨@NlBetaFamily.NlBetaAss_52m.aug_53l, @NlBetaFamily.QuNearF3w.aug_53l, @NlBetaFamily.augW_L_53l,
    @NlBetaFamily.augW_natΔ_53l, @NlBetaFamily.semipar_iv_lan_same_53l, @NlBetaFamily.semipar_iv_lan_same_J_53l,
    @NlBetaFamily.augW_stab_53l, @NlBetaFamily.augW_mutContig_53l, @NlBetaFamily.semipar_iv_lamMin_same_53p,
    @NlBetaFamily.semipar_iv_lamMin_same_J_53p, @NlBetaFamily.semipar_iv_truth_53l,
    @NlBetaFamily.semipar_iv_aug_J_53l, @NlBetaFamily.semipar_iv_working_lin_53p,
    @NlBetaFamily.semipar_iv_working_lin_J_53p, @NlBetaFamily.semipar_iv_onestep_star_lin_53p,
    @NlBetaFamily.semipar_iv_onestep_star_lin_J_53p, @NlBetaFamily.nlbeta_onestep_star_53p,
    @NlBetaFamily.nlbeta_lamMin_gen_53p, @MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness_53l,
    @MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness_law_53l,
    @MLEJets.Bridge.SemiparIvR53l.semipar_iv_witness_onestep_53l⟩

/-- **`thm:semipar`, paper level, all six branches.**
* (i) `semipar_paper_F_full`;
* (ii), (iii) `semipar_noise_paper_53p`;
* (iv) `semipar_iv_paper_53p`;
* (v), (vi) `SemiparGrid52e.HStar.semipar_grid_paper_52o`.

Exactly two items remain open, both in branch (iv); they are the named hypotheses of `semipar_paper_full_53p`:
1. `SemiparIvMLStarH_53p` (D1, ML part): the working ML with the nuisance fixed at `η* ∈ H` or maximised over `H`;
2. `NlBetaInfoEpsFromDesign_53p` (D3): `ass:infoeps` for power-coordinate jets.
-/
theorem semipar_paper_53p :
    (type_of% @semipar_paper_F_full) ∧
    (type_of% @semipar_noise_paper_53p) ∧
    (type_of% @semipar_iv_paper_53p) ∧
    (type_of% @SemiparGrid52e.HStar.semipar_grid_paper_52o) :=
  ⟨@semipar_paper_F_full, @semipar_noise_paper_53p, @semipar_iv_paper_53p,
    @SemiparGrid52e.HStar.semipar_grid_paper_52o⟩

/-- **The row with the two remaining items plugged in as named hypotheses.**
* With `hD3 : NlBetaInfoEpsFromDesign_53p`, the `hIE` premise of every `_J_` clause of `semipar_iv_paper_53p`
  becomes a consequence of the package, `QuNearF3w` and the design (`infoEps_of_design_53p`).
* With `hML : SemiparIvMLStarH_53p`, the ML clause holds at every `η* ∈ H` and maximised over `H`. -/
theorem semipar_paper_full_53p (hML : SemiparIvMLStarH_53p) (hD3 : NlBetaInfoEpsFromDesign_53p) :
    (type_of% @semipar_paper_53p) ∧ SemiparIvMLStarH_53p ∧ NlBetaInfoEpsFromDesign_53p :=
  ⟨semipar_paper_53p, hML, hD3⟩

/-- How D3 plugs in: under `NlBetaInfoEpsFromDesign_53p`, `ass:infoeps` of the working family is available from
the hypotheses that the `(τ,β)` clauses already use (package, `QuNearF3w`, quasi-uniform design). -/
theorem infoEps_of_design_53p (hD3 : NlBetaInfoEpsFromDesign_53p) {d q r : ℕ} (P : NlBetaFamily q r d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
    (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) (m : ℕ)
    (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2) (hm : closeExp d m < 1 - d / (2 * P.β0)) {Ch : ℝ}
    (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) :
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) :=
  hD3 P L K xd D2ℓ σ0sq hσ h hF3 hLn hK A hd hD hxD hD₂ m hmd hβm hm hCh hfill

end MLEJets.Bridge
