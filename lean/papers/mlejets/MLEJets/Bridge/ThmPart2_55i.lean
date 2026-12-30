import MLEJets.Bridge.Part2Extras_55i
import MLEJets.Bridge.MaternRangeNuis_55i
import MLEJets.Bridge.ThmPart2_55g
import MLEJets.Bridge.CorRemlPaper_55f

/-!
# `thm:part2`, the bundle after the review of 55g

Paper: `sections/part2.tex` l.20–41.

* **`matern_part2_c_d4_55i`**, **`matern_part2_c_d3_55i`**: `thm:part2`(c) for the Matérn family at every truth
  `(τ₀, a₀, β₀)`, `a₀ > 0`, `β₀ > d/2`, on every compact box; `d ≥ 4`: the range is a jet coordinate of order `2 ≤ d/2`; `d ≤ 3`:
  the range is a nuisance with `γ' = 2 > d/2`. Both design classes. No family hypothesis is left.
* **`thm_part2_paper_55i`**: the bundle.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R55i

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.NlBeta
open MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The degree condition of the design hypothesis is strict, so it survives a small enlargement of `β₊`. -/
theorem design_widen_55i {β₀ βhi : ℝ} {D : Set E} {K : ℕ → ℕ} {xd : ∀ n, Fin (K n) → E}
    (h : NlBetaDesign_55f β₀ βhi D K xd) : ∃ ε > 0, NlBetaDesign_55f β₀ (βhi + ε) D K xd := by
  rcases h with h | ⟨h1, m, h2, h3, h4, h5⟩
  · exact ⟨1, one_pos, Or.inl h⟩
  · exact ⟨(2 * (m : ℝ) + 2 + d - 2 * (βhi + 1)) / 4, by linarith, Or.inr ⟨h1, m, h2, h3, by linarith, h5⟩⟩

/-- **`thm:part2`(c) for the Matérn family in `d ≥ 4`, every truth**: `log f_ϑ(ω) = τ − β log(a + |ω|²)`, `ϑ = (τ, a, β)`, any box
`Θ = [θlo, θhi]` with `θlo_a > 0`, `θlo_β > d/2`, any `ϑ` in its interior, any design of `prop:nlbeta`. -/
theorem matern_part2_c_d4_55i (hd4 : 4 ≤ d) {θlo θhi ϑ : Fin 3 → ℝ} (h1 : 0 < θlo 1) (h2 : (d : ℝ) < 2 * θlo 2)
    (hϑ : ∀ i, θlo i < ϑ i ∧ ϑ i < θhi i) (σ0sq : ℝ) (hσ : 0 < σ0sq) {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0)
    (hS : S ∈ 𝓝 σ0sq) {D : Set E} (hD : Bornology.IsBounded D) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (hK : Tendsto K atTop atTop) (hQ : NlBetaDesign_55f (ϑ 2) (θhi 2) D K xd) :
    ∃ P : NlBetaFamily 3 0 d, P.ϑ0 = ϑ ∧ P.β0 = ϑ 2 ∧ P.iτ = 0 ∧ P.iβ = 2 ∧
      (∀ θ ∈ Icc θlo θhi, ∀ (η : P2Vec 0) (ω : E), P.ℓ θ η ω = θ 0 - θ 2 * Real.log (θ 1 + ‖ω‖ ^ 2)) ∧
      P.Part2C_55i (fun n => Lsc P.β0 (K n)) K xd σ0sq hσ (Icc θlo θhi) {0} S (fun _ => 2) := by
  obtain ⟨ε, hε, hQ'⟩ := design_widen_55i hQ
  obtain ⟨⟨c, C, h⟩, CG, hF3⟩ := matern_pkg_d4_55i (d := d) hε hd4 h1 h2 hϑ
  refine ⟨famD4_55i θlo ϑ h1 h2 fun i => (hϑ i).1, famD4_ϑ0_55i h1 h2 _, rfl, rfl, rfl, fun θ hθ η ω => ?_, ?_⟩
  · exact (famD4_maternOn_55i (d := d) hε h1 h2 hϑ).ell θ (h.base.sub hθ) η ω
  · exact NlBetaFamily.thm_part2_c_paper_55i _ _ K xd σ0sq hσ h hF3 hSc hSp hS (fun n => rfl) hK (by omega) hD hQ'

/-- **`thm:part2`(c) for the Matérn family in `d ≤ 3`, every truth**: the same density, jet `(τ, β)`, the range `a` a nuisance in
any `H = [αlo, αhi]`, `αlo > 0`, any true `a₀ ∈ H`; the estimators fix `a` at any value of `H` or maximise over it. -/
theorem matern_part2_c_d3_55i (hd : 1 ≤ d) (hd3 : d ≤ 3) {θlo θhi ϑ : Fin 2 → ℝ} {αlo αhi : ℝ} (hα : 0 < αlo)
    (h2 : (d : ℝ) < 2 * θlo 1) (hϑ : ∀ i, θlo i < ϑ i ∧ ϑ i < θhi i) {η0 : P2Vec 1} (hη : η0 0 ∈ Icc αlo αhi)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0)
    (hS : S ∈ 𝓝 σ0sq) {D : Set E} (hD : Bornology.IsBounded D) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (hK : Tendsto K atTop atTop) (hQ : NlBetaDesign_55f (ϑ 1) (θhi 1) D K xd) :
    ∃ P : NlBetaFamily 2 1 d, P.ϑ0 = ϑ ∧ P.η0 = η0 ∧ P.β0 = ϑ 1 ∧ P.iτ = 0 ∧ P.iβ = 1 ∧
      (∀ θ ∈ Icc θlo θhi, ∀ η : P2Vec 1, η 0 ∈ Icc αlo αhi → ∀ ω : E,
        P.ℓ θ η ω = θ 0 - θ 1 * Real.log (η 0 + ‖ω‖ ^ 2)) ∧
      P.Part2C_55i (fun n => Lsc P.β0 (K n)) K xd σ0sq hσ (Icc θlo θhi) {η | η 0 ∈ Icc αlo αhi} S (fun _ => 0) := by
  obtain ⟨ε, hε, hQ'⟩ := design_widen_55i hQ
  obtain ⟨⟨c, C, h⟩, CG, hF3⟩ := matern_pkg_d3_55i (d := d) hε hd hd3 hα h2 hϑ (η0 := η0) hη
  refine ⟨famD3_55i (ϑ := ϑ) hα h2 (hϑ 1).1 η0, famD3_ϑ0_55i hα h2 _ η0, rfl, rfl, rfl, rfl, fun θ hθ η he ω => ?_, ?_⟩
  · exact (famD3_maternTB_55i (d := d) hε hα h2 hϑ (η0 := η0) hη).ell θ (h.base.sub hθ) η
      ⟨by linarith [he.1], by linarith [he.2]⟩ ω
  · exact NlBetaFamily.thm_part2_c_paper_55i _ _ K xd σ0sq hσ h hF3 hSc hSp hS (fun n => rfl) hK hd hD hQ'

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
| (c) (a)(iii), sharp boundary constant (`prop:qucommute`) | `NlBetaFamily.qucommute_paper_55g` |
| (c) the same on `ass:nlregular` designs (`NlRegData`) | `NlBetaFamily.qucommute_LR_55g` |
| (c) nuisance known, smaller package | `NlBetaFamily.nlbeta_c_paper_55a` |
| (c) Matérn, `d ≥ 4`, jet `(τ, a, β)`, every truth, every box | `R55i.matern_part2_c_d4_55i` |
| (c) Matérn, `d ≤ 3`, jet `(τ, β)`, range a nuisance, every truth, every box | `R55i.matern_part2_c_d3_55i` |
| (c) `d ≥ 4`, genuine nuisance; cube grid | `R55a.famWP_part2_c_55a` |
| (c) the same, `ass:nlregular` design outside `prop:nlorders` | `R55f.famWP_stack_part2_c_55f` |
| (c) sharp constant, Matérn in `d = 4` | `R55g.famWP_qucommute_55g` |
| interval coverage, (c), both design classes | `NlBetaFamily.part2_c_coverage_55i` |
| the one step is the raw-coordinate Fisher-scoring step | `onestep_raw_chain_55i` |

The log-chart clause `part2_b_Sc_paper_52f` of earlier bundles is superseded by the `_lin_` clauses. -/
theorem thm_part2_paper_55i :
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
    (type_of% @MLEJets.NlBeta.NlBetaFamily.qucommute_paper_55g) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.qucommute_LR_55g) ∧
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
    @MLEJets.NlBeta.NlBetaFamily.qucommute_paper_55g,
    @MLEJets.NlBeta.NlBetaFamily.qucommute_LR_55g,
    @MLEJets.NlBeta.NlBetaFamily.nlbeta_c_paper_55a,
    @MLEJets.Bridge.R55i.matern_part2_c_d4_55i,
    @MLEJets.Bridge.R55i.matern_part2_c_d3_55i,
    @MLEJets.Bridge.R55a.famWP_part2_c_55a,
    @MLEJets.Bridge.R55f.famWP_stack_part2_c_55f,
    @MLEJets.Bridge.R55g.famWP_qucommute_55g,
    @MLEJets.NlBeta.NlBetaFamily.part2_c_coverage_55i,
    @MLEJets.Bridge.onestep_raw_chain_55i⟩

end MLEJets.Bridge.R55i
