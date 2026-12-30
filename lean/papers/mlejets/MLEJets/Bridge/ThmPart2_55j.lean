import MLEJets.Bridge.ThmPart2_55i

/-!
# `thm:part2`, the bundle after the second review (C1)

-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta.NlBetaFamily

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Part1Lower MLEJets.Bridge.P1ScoreFamily

variable {d q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

/-- **`prop:qucommute` with measurement error, every design of `prop:nlbeta`** (`NlBetaDesign_55f`: the hypothesis of
`prop:nlorders`, or `ass:nlregular` as written, repeated locations allowed), general family, smoothness, nuisance and noise
variance unknown: the sharp boundary constant, the decoupling, and the efficient information. -/
theorem qucommute_design_55j (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {CG : ℝ}
    (hF : P.QuNearF3w Θ' γ CG) (hd : 1 ≤ d) (hLn : ∀ n, L n = Lsc P.β0 (K n))
    {J : Fin q} (hJτ : J ≠ P.iτ) (hJβ : J ≠ P.iβ) (hγJ : 2 * γ J = d)
    (hγa : ∀ a, a ≠ J → a ≠ P.iτ → a ≠ P.iβ → 2 * γ a < d)
    (hJ0 : DifferentiableAt ℝ (P.sJ_55g J) 0) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ ε > 0, ∃ R : ℝ, ∀ ω : EuclideanSpace ℝ (Fin d), R ≤ ‖ω‖ → |‖ω‖ ^ d * P.sJ_55g J ω ^ 2 - A| ≤ ε)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, K n = n)
    (hdes : AssDesign D xd) (hQ : NlBetaDesign_55f P.β0 βhi D K xd) :
    let M := P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)
    Tendsto (fun n : ℕ => P.rawInfo L K xd σ0sq n (Fin.castSucc J) (Fin.castSucc J) / Real.log n) atTop
        (𝓝 (kapJ_55g d D A P.β0)) ∧
      (∀ b, b ≠ Fin.castSucc J → Tendsto (fun n => M.Γn n P.η0 (Fin.castSucc J) b) atTop (𝓝 0)) ∧
      Tendsto (fun n : ℕ => P2effInfo (P.rawInfo (fun _ => 0) K xd σ0sq n) (Fin.castSucc J) / Real.log n) atTop
        (𝓝 (kapJ_55g d D A P.β0)) ∧
      ∀ η ∈ H, Tendsto (fun n : ℕ => P2effInfo (M.Info n 0 η) (Fin.castSucc J) / Real.log n) atTop
        (𝓝 (kapJ_55g d D A P.β0)) := by
  intro M
  have hK : Tendsto K atTop atTop := by simp only [show K = id from funext hKn]; exact tendsto_id
  obtain ⟨h1, h2, h3⟩ := P.qucommute_core_55g L K xd σ0sq hσ h hF hd hLn hJτ hJβ hγJ hγa hJ0 hA hlim hD hfr hvol hKn
    hQ.mem_55f hdes (P.nlbeta_a_55f L K xd _ _ σ0sq hσ h hF hd hLn hD hQ.mem_55f (hQ.lpr_55f hd P.dim_lt hK) _ hK)
  refine ⟨h1, h2, (h3 P.η0 h.η0mem).congr fun n => ?_, h3⟩
  rw [show M.Info n 0 P.η0 = P.rawInfo L K xd σ0sq n from P.noisy_info_eq_raw L K xd _ _ σ0sq hσ _ n,
    P.effInfo_raw_eq_55g L K xd σ0sq hJτ n]

end MLEJets.NlBeta.NlBetaFamily

namespace MLEJets.Bridge.R55j

open MLEJets.NlBeta MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge MLEJets.Bridge.R55i

/-- **Main-text `thm:part2`, all clauses**.

| clause | declaration |
|---|---|
| (a)(i) bounds, every design; (a)(ii) noise variance, decoupling | `P1ScoreFamily.part2_a_every_design_paper_51m` |
| (a)(i) noise variance: `I_εε ≤ n/(2σ_ε⁴)`, every design, smoothness known | `P1ScoreFamily.noise_info_le_55i` |
| the same, smoothness unknown | `NlBetaFamily.noise_info_le_55i` |
| (a)(iii) designs without large gaps, smoothness known | `P1ScoreFamily.part2_a_iii_nlorders_51m` |
| (a)(iii) `ass:nlregular` designs (repeats allowed), smoothness known, `ass:infoeps` derived | `P1ScoreFamily.part2_a_iii_locreg_55i` |
| (a)(iii) boundary order, sharp constant, smoothness known | `P1ScoreFamily.part2_a_iii_sharp_51m` |
| (b) minimax bound, every nuisance value, paper's coordinate | `P1ScoreFamily.part2_b_lamMin_lin_55i` |
| (b) one step, nuisance at any `η*`, every `η`, paper's coordinate | `P1ScoreFamily.part2_b_onestep_lin_55i` |
| (b) ML over `Θ × H₁ × S`, every `η ∈ H`, paper's coordinate | `P1ScoreFamily.part2_b_ml_lin_55i` |
| (b) a maximiser exists | `P1ScoreFamily.part2_b_exists_max_55g` |
| (b) non-vacuity (Matérn, `d ≤ 3`) | `R55g.matern_part2_b_55g` |
| (c) (a)(iii) orders, (b) (minimax in the paper's coordinate, one step), ML, far rate; both design classes | `NlBetaFamily.thm_part2_c_paper_55i` |
| (c) ML expansion alone, any atoms | `NlBetaFamily.nlbeta_c_H1_paper_55f` |
| (c) (a)(iii), sharp boundary constant (`prop:qucommute`), both design classes | `NlBetaFamily.qucommute_design_55j` |
| (c) nuisance known, smaller package | `NlBetaFamily.nlbeta_c_paper_55a` |
| (c) Matérn, `d ≥ 4`, jet `(τ, a, β)`, every truth, every box | `R55i.matern_part2_c_d4_55i` |
| (c) Matérn, `d ≤ 3`, jet `(τ, β)`, range a nuisance, every truth, every box | `R55i.matern_part2_c_d3_55i` |
| (c) `d ≥ 4`, genuine nuisance; cube grid | `R55a.famWP_part2_c_55a` |
| (c) the same, `ass:nlregular` design outside `prop:nlorders` | `R55f.famWP_stack_part2_c_55f` |
| (c) sharp constant, Matérn in `d = 4` | `R55g.famWP_qucommute_55g` |
| interval coverage, (c), both design classes | `NlBetaFamily.part2_c_coverage_55i` |
| the one step is the raw-coordinate Fisher-scoring step | `onestep_raw_chain_55i` |

The log-chart clause `part2_b_Sc_paper_52f` of earlier bundles is superseded by the `_lin_` clauses. -/
theorem thm_part2_paper_55j :
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_a_every_design_paper_51m) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.noise_info_le_55i) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.noise_info_le_55i) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_nlorders_51m) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_locreg_55i) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_sharp_51m) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_b_lamMin_lin_55i) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_b_onestep_lin_55i) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_b_ml_lin_55i) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_b_exists_max_55g) ∧
    (type_of% @MLEJets.Bridge.R55g.matern_part2_b_55g) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.thm_part2_c_paper_55i) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.nlbeta_c_H1_paper_55f) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.qucommute_design_55j) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.nlbeta_c_paper_55a) ∧
    (type_of% @MLEJets.Bridge.R55i.matern_part2_c_d4_55i) ∧
    (type_of% @MLEJets.Bridge.R55i.matern_part2_c_d3_55i) ∧
    (type_of% @MLEJets.Bridge.R55a.famWP_part2_c_55a) ∧
    (type_of% @MLEJets.Bridge.R55f.famWP_stack_part2_c_55f) ∧
    (type_of% @MLEJets.Bridge.R55g.famWP_qucommute_55g) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.part2_c_coverage_55i) ∧
    (type_of% @MLEJets.Bridge.onestep_raw_chain_55i) :=
  ⟨@MLEJets.Bridge.P1ScoreFamily.part2_a_every_design_paper_51m,
    @MLEJets.Bridge.P1ScoreFamily.noise_info_le_55i,
    @MLEJets.NlBeta.NlBetaFamily.noise_info_le_55i,
    @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_nlorders_51m,
    @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_locreg_55i,
    @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_sharp_51m,
    @MLEJets.Bridge.P1ScoreFamily.part2_b_lamMin_lin_55i,
    @MLEJets.Bridge.P1ScoreFamily.part2_b_onestep_lin_55i,
    @MLEJets.Bridge.P1ScoreFamily.part2_b_ml_lin_55i,
    @MLEJets.Bridge.P1ScoreFamily.part2_b_exists_max_55g,
    @MLEJets.Bridge.R55g.matern_part2_b_55g,
    @MLEJets.NlBeta.NlBetaFamily.thm_part2_c_paper_55i,
    @MLEJets.NlBeta.NlBetaFamily.nlbeta_c_H1_paper_55f,
    @MLEJets.NlBeta.NlBetaFamily.qucommute_design_55j,
    @MLEJets.NlBeta.NlBetaFamily.nlbeta_c_paper_55a,
    @MLEJets.Bridge.R55i.matern_part2_c_d4_55i,
    @MLEJets.Bridge.R55i.matern_part2_c_d3_55i,
    @MLEJets.Bridge.R55a.famWP_part2_c_55a,
    @MLEJets.Bridge.R55f.famWP_stack_part2_c_55f,
    @MLEJets.Bridge.R55g.famWP_qucommute_55g,
    @MLEJets.NlBeta.NlBetaFamily.part2_c_coverage_55i,
    @MLEJets.Bridge.onestep_raw_chain_55i⟩

end MLEJets.Bridge.R55j
