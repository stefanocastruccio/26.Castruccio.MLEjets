import MLEJets.Bridge.NlBetaRemlPaper_55f
import MLEJets.Bridge.SemiparIvML_55f
import MLEJets.Bridge.NlRegularWitness_55f
import MLEJets.Bridge.CorRemlPaper_55b

/-!
# non-vacuity on a design outside `prop:nlorders`, and the bundles `cor_reml_paper_55f`, `thm_part2_paper_55f`

* **`famWP_stack_reml_intercept_55f`**, **`famWP_stack_part2_c_55f`**: `cor:reml` and `thm:part2`(c) for 53v's Matérn family
  with a genuine nuisance (`d ≥ 4`), on the stacked grid `stackPt_55f` (`ass:nlregular` holds, repeated locations, the
  hypothesis of `prop:nlorders` fails); no hypothesis left;
* **`cor_reml_paper_55f`**: all clauses of `cor:reml`, E on both design classes without named hypothesis;
* **`thm_part2_paper_55f`**: all clauses of `thm:part2`, (c) complete on both design classes;
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R55f

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.NlBeta
open MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge MLEJets.MeanE MLEJets.Bridge.R53r MLEJets.Bridge.R55b
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53c MLEJets.Bridge.MaternNlBetaR53h
  MLEJets.Bridge.MaternNlBetaR53m MLEJets.Part1Lower MLEJets.Bridge.R53v
open scoped Matrix

variable {d : ℕ}

/-- The intercept on the stacked grid. -/
def interceptS_55f (d n : ℕ) : Matrix (Fin (stackK_55f d n)) (Fin 1) ℝ := fun _ _ => 1

lemma interceptS_inj_55f (d n : ℕ) : Function.Injective (interceptS_55f d n).mulVec := by
  intro v w h
  have h0 := congrFun h ⟨0, by unfold stackK_55f; positivity⟩
  simp only [interceptS_55f, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, one_mul] at h0
  funext i
  rw [Subsingleton.elim i default]
  exact h0

/-- **The stacked grid is a design of `prop:nlbeta` only through `ass:nlregular`**: the paper's hypothesis holds for every
smoothness range, `ass:nlregular` holds, the hypothesis of `prop:nlorders` fails, and locations repeat. -/
theorem stack_design_55f (hd : 1 ≤ d) {β₀ : ℝ} (βhi : ℝ) (hβ : (d : ℝ) < 2 * β₀) :
    AssNlRegular_55f β₀ βhi (unitCube d) (stackK_55f d) (stackPt_55f d) ∧
      (∀ D, ¬ P1ScoreFamily.QuasiUnifK2 D (stackK_55f d) (stackPt_55f d)) ∧
      (∀ n, 1 ≤ n → ¬ Function.Injective (stackPt_55f d n)) ∧ Tendsto (stackK_55f d) atTop atTop :=
  ⟨stack_nlRegular_55f hd βhi hβ, stack_not_quasiUnif_55f hd, fun _ hn => stack_not_injective_55f hn,
    stackK_tendsto_55f d⟩

set_option maxHeartbeats 4000000 in
/-- **`cor:reml`, unknown smoothness with noise, no hypothesis left, on a design satisfying `ass:nlregular` but not the
hypothesis of `prop:nlorders`**: `famWP` (genuine nuisance, `d ≥ 4`), stacked grid, unknown constant mean, jointly over
`H = B̄(0,1)` and at every `η* ∈ H`. -/
theorem famWP_stack_reml_intercept_55f (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    (∀ D, ¬ P1ScoreFamily.QuasiUnifK2 D (stackK_55f d) (stackPt_55f d)) ∧
    ∃ (k : ℕ → ℕ) (Ac : ∀ n, Matrix (Fin (stackK_55f d n)) (Fin (k n)) ℝ)
      (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (interceptS_55f d n)ᵀ.mulVecLin)
      (hk : ∀ n, k n + 1 = stackK_55f d n),
      let L : ℕ → ℝ := fun n => Lsc (famWP hd).β0 (stackK_55f d n)
      let U := (famWP hd).remlU_55b L (stackK_55f d) (stackPt_55f d) σ0sq (thWb d) (Icc (σ0sq / 2) (2 * σ0sq))
      let Dm := meanDataOfSpan ((famWP hd).remlCov_55b L (stackK_55f d) (stackPt_55f d) σ0sq hσ) (interceptS_55f d)
        (interceptS_inj_55f d) Ac hspan hk
      ∀ H₁ : Set (P2Vec 1), (H₁ = closedBall 0 1 ∨ ∃ ηs ∈ closedBall (0 : P2Vec 1) 1, H₁ = {ηs}) →
        RemlStmt_53r Dm U H₁ ∧
        RemlLinStmt_55b Dm ((famWP hd).natΔ L (stackK_55f d) (stackPt_55f d) σ0sq) σ0sq U H₁ := by
  refine ⟨stack_not_quasiUnif_55f hd, ?_⟩
  choose k Ac hspan hk using fun n => exists_contrasts_55b (interceptS_55f d n) (interceptS_inj_55f d n)
  obtain ⟨c, C, CG, h, hF3, -⟩ := famWP_inputs_53v hd4 hd σ0sq hσ
  obtain ⟨hS1, hS2, hS3⟩ := noiseRange_55b hσ
  exact ⟨k, Ac, hspan, hk, (famWP hd).nlbeta_reml_jointH_paper_55f (fun n => Lsc (famWP hd).β0 (stackK_55f d n)) (stackK_55f d)
    (stackPt_55f d) σ0sq hσ hd h hF3 hS1 hS2 hS3 (fun n => rfl) (stackK_tendsto_55f d) unitCube_bounded
    (Or.inr (stack_nlRegular_55f hd _ (famWP hd).dim_lt)) (interceptS_55f d) (interceptS_inj_55f d) Ac hspan hk⟩

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), no hypothesis left, on the stacked grid**: for `famWP` a joint maximiser over `Θ × H × S` exists
that is efficient at every `η ∈ H` (one of the conclusions of `thm_part2_c_paper_55f`). -/
theorem famWP_stack_part2_c_55f (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    let L : ℕ → ℝ := fun n => Lsc (famWP hd).β0 (stackK_55f d n)
    let M := (famWP hd).nlModel_55a L (stackK_55f d) (stackPt_55f d) σ0sq hσ (P2Atoms.triv (3 + 1) 1 (stackK_55f d))
    ∃ uh eh, M.IsMax M.L ((famWP hd).noisyRawSet_52m L ((famWP hd).natΔ L (stackK_55f d) (stackPt_55f d) σ0sq) σ0sq (thWb d)
        (Icc (σ0sq / 2) (2 * σ0sq))) (closedBall 0 1) uh eh ∧
      ∀ η ∈ closedBall (0 : P2Vec 1) 1, (famWP hd).EffAt_55a L (stackK_55f d) (stackPt_55f d) σ0sq hσ
        (fun n ω => linU_53p ((famWP hd).natΔ L (stackK_55f d) (stackPt_55f d) σ0sq) σ0sq n (uh n ω)) η := by
  intro L M
  obtain ⟨c, C, CG, h, hF3, -⟩ := famWP_inputs_53v hd4 hd σ0sq hσ
  obtain ⟨hS1, hS2, hS3⟩ := noiseRange_55b hσ
  have hML := ((famWP hd).thm_part2_c_paper_55f L (stackK_55f d) (stackPt_55f d) σ0sq hσ h hF3 hS1 hS2 hS3 (fun n => rfl)
    (stackK_tendsto_55f d) hd unitCube_bounded
    (Or.inr (stack_nlRegular_55f hd _ (famWP hd).dim_lt))).2.2.2.2.1 _ subset_rfl ⟨_, h.base.η0mem⟩
  obtain ⟨uh, eh, hmax, hs, -⟩ := hML.1 h.base.Hcpt
  exact ⟨uh, eh, hmax, (hML.2 uh eh hmax).2 hs⟩

end MLEJets.Bridge.R55f

namespace MLEJets.Bridge

open MLEJets.NlBeta MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge.R55b MLEJets.Bridge.R55f

/-- **`cor:reml`, all clauses** (`supp/remlbvm.tex` l.16–22). Data `Mξ + Y` (+ noise), `M` of full rank `r₀`;
REML (likelihood of the contrasts annihilating `M`) and profile likelihood; every `ξ`; the expansion
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)` and the limit `N(0,Γ⁻¹)` along every subsequence with `Γₙ → Γ`.

**Clause → declaration**

* **A. Known smoothness, no noise** (`thm:main1`(b), `ass:ident`), nuisance at `η*` or over `H`:
  `cor_reml_paper_F2` (expansion), `cor_reml_law_paper_51t` (law).
* **B. Known smoothness, measurement error** (`thm:part2`(b), `ass:identeps` as `KL(P_ϑ ‖ P₀)`, linear `σ_ε²`, any compact
  `S`), nuisance at `η*` or over `H`: `noisy_reml_lin_paper_53x` (expansion and law); non-vacuity `maternNoisy_reml_53x`.
* **C. Unknown smoothness, grids**: nuisance held at `η*` under `thm:globalmle`'s own conditions:
  `centNuis_globalmle_reml_xi_51aa`, `centNuis_globalmle_prof_xi_51aa`; over any closed `H₁ ⊆ H` under `thm:jointbeta`'s:
  `centNuis_jointbeta_reml_box_paper_xi_51t`, `centNuis_jointbeta_prof_box_paper_xi_51t` (expansion and law).
* **D. Unknown smoothness, quasi-uniform designs** (`thm:main1`(c), `prop:qureml`), any closed `H₁ ⊆ H`:
  `prop_qureml_paper_51y` (expansion), `prop_qureml_law_paper_51aa` (law).
* **E. Unknown smoothness, measurement error** (`thm:part2`(c), `prop:qureml` with `prop:nlbeta`(c)), general family, general
  jets, `H₁ = H` or `H₁ = {η*}`, expansion and law, logarithmic and linear `σ_ε²`, designs `NlBetaDesign_55f` (the paper's
  "hypothesis of `prop:nlorders` or `ass:nlregular` with `2m+2+d > 2(β₊+1)`", repeated locations allowed), `ass:infoeps`
  DERIVED:
  - **`nlbeta_reml_jointH_paper_55f`**, **`nlbeta_prof_jointH_paper_55f`**; any nonempty closed `H₁ ⊆ H`:
    `nlbeta_reml_core_55f`; the parameter set in the paper's coordinates: `mem_remlU_iff_55b`;
  - non-vacuity, genuine nuisance, intercept regressor, no hypothesis left (`d ≥ 4`): `famWP_reml_intercept_55b` (cube grid),
    **`famWP_stack_reml_intercept_55f`** (a design satisfying `ass:nlregular` but not the hypothesis of `prop:nlorders`,
    `stack_design_55f`); contrasts exist for every full-rank regressor matrix: `exists_contrasts_55b`;
  - the affine-link Matérn model in `d ≤ 3` with the range as nuisance: `affK_reml_jointH_paper_s_53n`, `affK_reml_law_jointH_paper_s_53n`, `affK_reml_star_paper_s_53n`,
    `affK_reml_law_star_paper_s_53n`. The package `NlBetaAssH2_53o` has not been verified for this model.

**Not in the bundle**: `lem:nliid` (independent points satisfy `ass:nlregular` almost surely), so random designs enter only
through `ass:nlregular` as a hypothesis.

**Conventions**: maximisers are exact with probability tending to one (`MaxSel`); a limit law needs a measurable
`ϑ`-component; `rank M = r₀` is required at every `n` (hence `Kₙ ≥ r₀`; drop the first terms of the sequence otherwise). -/
theorem cor_reml_paper_55f :
    -- A
    ((type_of% @cor_reml_paper_F2) ∧ (type_of% @cor_reml_law_paper_51t)) ∧
    -- B
    ((type_of% @noisy_reml_lin_paper_53x) ∧ (type_of% @maternNoisy_reml_53x)) ∧
    -- C
    ((type_of% @centNuis_globalmle_reml_xi_51aa) ∧ (type_of% @centNuis_globalmle_prof_xi_51aa) ∧
      (type_of% @centNuis_jointbeta_reml_box_paper_xi_51t) ∧ (type_of% @centNuis_jointbeta_prof_box_paper_xi_51t)) ∧
    -- D
    ((type_of% @prop_qureml_paper_51y) ∧ (type_of% @prop_qureml_law_paper_51aa)) ∧
    -- E
    ((type_of% @nlbeta_reml_jointH_paper_55f) ∧ (type_of% @nlbeta_prof_jointH_paper_55f) ∧
      (type_of% @nlbeta_reml_core_55f) ∧ (type_of% @mem_remlU_iff_55b)) ∧
    -- E, non-vacuity
    ((type_of% @famWP_reml_intercept_55b) ∧ (type_of% @famWP_stack_reml_intercept_55f) ∧
      (type_of% @stack_design_55f) ∧
      (type_of% @exists_contrasts_55b)) ∧
    -- E, the affine-link Matérn model in `d ≤ 3`
    ((type_of% @MLEJets.NlBetaW.affK_reml_jointH_paper_s_53n) ∧
      (type_of% @MLEJets.NlBetaW.affK_reml_law_jointH_paper_s_53n) ∧
      (type_of% @MLEJets.NlBetaW.affK_reml_star_paper_s_53n) ∧
      (type_of% @MLEJets.NlBetaW.affK_reml_law_star_paper_s_53n)) :=
  ⟨⟨@cor_reml_paper_F2, @cor_reml_law_paper_51t⟩, ⟨@noisy_reml_lin_paper_53x, @maternNoisy_reml_53x⟩,
    ⟨@centNuis_globalmle_reml_xi_51aa, @centNuis_globalmle_prof_xi_51aa, @centNuis_jointbeta_reml_box_paper_xi_51t,
      @centNuis_jointbeta_prof_box_paper_xi_51t⟩,
    ⟨@prop_qureml_paper_51y, @prop_qureml_law_paper_51aa⟩,
    ⟨@nlbeta_reml_jointH_paper_55f, @nlbeta_prof_jointH_paper_55f, @nlbeta_reml_core_55f, @mem_remlU_iff_55b⟩,
    ⟨@famWP_reml_intercept_55b, @famWP_stack_reml_intercept_55f, @stack_design_55f, @exists_contrasts_55b⟩,
    ⟨@MLEJets.NlBetaW.affK_reml_jointH_paper_s_53n, @MLEJets.NlBetaW.affK_reml_law_jointH_paper_s_53n,
      @MLEJets.NlBetaW.affK_reml_star_paper_s_53n, @MLEJets.NlBetaW.affK_reml_law_star_paper_s_53n⟩⟩

/-- **Main-text `thm:part2`, all clauses**: as `thm_part2_paper_55a`, with (c) complete on both design classes of
`prop:nlbeta`.

| clause | declaration |
|---|---|
| (a), (b), smoothness known | as in `thm_part2_paper_55a` |
| (c) (a)(iii), (b), ML over `Θ × H₁ × S` for every nonempty `H₁ ⊆ H`, far rate; designs of `prop:nlorders` or `ass:nlregular` | `NlBetaFamily.thm_part2_c_paper_55f` |
| (c) ML alone, any atoms | `NlBetaFamily.nlbeta_c_H1_paper_55f` |
| (c) nuisance known, smaller package (`prop:nlorders` designs) | `NlBetaFamily.nlbeta_c_paper_55a` |
| (c) non-vacuity, `d ≥ 4`, genuine nuisance: cube grid; stacked grid (`ass:nlregular` only) | `R55a.famWP_part2_c_55a`; `R55f.famWP_stack_part2_c_55f` |
| (c) Matérn, `d ≤ 3`, range a nuisance maximised over `H` | `NlBetaW.thm_part2_c_jointH_eta_paper_53a` |

Not covered: the sharp boundary constant with the smoothness unknown (`prop:qucommute`); `lem:nliid`. -/
theorem thm_part2_paper_55f :
    (type_of% @P1ScoreFamily.part2_a_every_design_paper_51m) ∧
    (type_of% @P1ScoreFamily.part2_a_iii_nlorders_51m) ∧
    (type_of% @P1ScoreFamily.part2_a_iii_sharp_51m) ∧
    (type_of% @P1ScoreFamily.part2_b_Sc_paper_52f) ∧
    (type_of% @P1ScoreFamily.part2_b_onestep_lin_55a) ∧
    (type_of% @P1ScoreFamily.part2_b_ml_lin_55a) ∧
    (type_of% @thm_part2_c_paper_55f) ∧
    (type_of% @nlbeta_c_H1_paper_55f) ∧
    (type_of% @nlbeta_c_paper_55a) ∧
    (type_of% @R55a.famWP_part2_c_55a) ∧
    (type_of% @famWP_stack_part2_c_55f) ∧
    (type_of% @MLEJets.NlBetaW.thm_part2_c_jointH_eta_paper_53a) :=
  ⟨@P1ScoreFamily.part2_a_every_design_paper_51m, @P1ScoreFamily.part2_a_iii_nlorders_51m,
    @P1ScoreFamily.part2_a_iii_sharp_51m, @P1ScoreFamily.part2_b_Sc_paper_52f, @P1ScoreFamily.part2_b_onestep_lin_55a,
    @P1ScoreFamily.part2_b_ml_lin_55a, @thm_part2_c_paper_55f, @nlbeta_c_H1_paper_55f, @nlbeta_c_paper_55a,
    @R55a.famWP_part2_c_55a, @famWP_stack_part2_c_55f, @MLEJets.NlBetaW.thm_part2_c_jointH_eta_paper_53a⟩

end MLEJets.Bridge
