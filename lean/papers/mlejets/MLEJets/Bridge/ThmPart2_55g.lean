import MLEJets.Bridge.ThmPart2_55a
import MLEJets.Bridge.QuCommutePaper_55g
import MLEJets.Bridge.ThmPart2BExtra_55g

/-!
# `thm:part2` with the sharp boundary constant for unknown smoothness

Paper: `sections/part2.tex` l.20–41 (`thm:part2`); `supp/part1.tex` l.706 (`prop:qucommute`), `supp/part2.tex` l.120
(`prop:nlboundary`), l.566 (`prop:nlbeta`).

* **`famWP_qucommute_55g`**: non-vacuity of `qucommute_paper_55g`: Matérn in `d = 4` with unknown `(τ, a, β)`, noise
  variance and a genuine nuisance; the range `a = α²` is the boundary coordinate, `|ω|⁴s_a² → β₀² = 16`.
* **`thm_part2_paper_55g`**: the bundle plus the new clauses; clause → declaration map in its docstring.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R55g

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.NlBeta
open MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge GaussianLean.Taper
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53h MLEJets.Bridge.MaternNlBetaR53m
  MLEJets.Part1Lower MLEJets.Bridge.R53v

local notation "E4" => EuclideanSpace ℝ (Fin 4)

lemma famWP_sJ_55g (hd : 1 ≤ 4) (ω : E4) : (famWP hd).sJ_55g 1 ω = -4 / (1 + ‖ω‖ ^ 2) := by
  have h := (famW_maternOn_star (d := 4) hd)
  have h1 := h.Dℓ_eq_52t h.mem0 (famW hd).η0 ω
  show (famW hd).Dℓ (famW hd).ϑ0 (famW hd).η0 ω (Pi.single 1 1) = _
  rw [h1, mDℓ_a, famW_ϑ0]
  norm_num

/-- `| |ω|⁴(4/(1+|ω|²))² − 16 | ≤ 32/(1+|ω|²)`. -/
lemma famWP_lim_55g (hd : 1 ≤ 4) : ∀ ε > 0, ∃ R : ℝ, ∀ ω : E4, R ≤ ‖ω‖ →
    |‖ω‖ ^ 4 * (famWP hd).sJ_55g 1 ω ^ 2 - 16| ≤ ε := by
  intro ε hε
  refine ⟨32 / ε + 1, fun ω hω => ?_⟩
  rw [famWP_sJ_55g]
  set t := ‖ω‖
  have h0 : 0 < 32 / ε := by positivity
  have ht : 1 ≤ t := by linarith
  have hp : 0 < 1 + t ^ 2 := by positivity
  have h32 : 32 ≤ ε * (1 + t ^ 2) := by
    have h1 : 32 / ε ≤ 1 + t ^ 2 := by nlinarith
    rw [div_le_iff₀ hε] at h1; linarith
  have e : t ^ 4 * (-4 / (1 + t ^ 2)) ^ 2 - 16 = -(16 * (1 + 2 * t ^ 2) / (1 + t ^ 2) ^ 2) := by
    field_simp; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc 16 * (1 + 2 * t ^ 2) ≤ 32 * (1 + t ^ 2) := by nlinarith
    _ ≤ ε * (1 + t ^ 2) * (1 + t ^ 2) := mul_le_mul_of_nonneg_right h32 hp.le
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- **Non-vacuity of `qucommute_paper_55g`** (`d = 4`, `famWP`, cube grid of `[0,1]⁴`, `Kₙ = n`): the efficient
information about the range `a`, with the scale, the smoothness and the noise variance unknown, divided by `log n`,
tends to `κ_Jd/(2β₀) > 0` in raw coordinates, and with the nuisance fixed at any `η ∈ B̄(0,1)`. -/
theorem famWP_qucommute_55g (hd : 1 ≤ 4) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    0 < kapJ_55g 4 (unitCube 4) 16 4 ∧
    Tendsto (fun n : ℕ => P2effInfo ((famWP hd).rawInfo (fun _ => 0) (fun n => n) (cubePt 4) σ0sq n)
      (Fin.castSucc 1) / Real.log n) atTop (𝓝 (kapJ_55g 4 (unitCube 4) 16 4)) ∧
    ∀ η ∈ closedBall (0 : P2Vec 1) 1, Tendsto (fun n : ℕ =>
      P2effInfo (((famWP hd).nlModel_55a (fun n => Lsc (famWP hd).β0 n) (fun n => n) (cubePt 4) σ0sq hσ
        (P2Atoms.triv (3 + 1) 1 (fun n => n))).Info n 0 η) (Fin.castSucc 1) / Real.log n) atTop
      (𝓝 (kapJ_55g 4 (unitCube 4) 16 4)) := by
  obtain ⟨c, C, CG, h, hF3, -⟩ := famWP_inputs_53v (d := 4) le_rfl hd σ0sq hσ
  have hvol : 0 < (volume (closure (unitCube 4))).toReal := by rw [unitCube_volume]; exact one_pos
  have hfr : volume (frontier (unitCube 4)) = 0 := unitCube_convex.addHaar_frontier volume
  have hβ : (famWP hd).β0 = 4 := by
    show (famW hd).β0 = 4
    rw [famW_β0]; norm_num
  have hdiff : DifferentiableAt ℝ ((famWP hd).sJ_55g 1) 0 := by
    have e : (famWP hd).sJ_55g 1 = fun ω : E4 => -4 / (1 + ‖ω‖ ^ 2) := funext fun ω => famWP_sJ_55g hd ω
    rw [e]
    have h1 : DifferentiableAt ℝ (fun ω : E4 => 1 + ‖ω‖ ^ 2) 0 :=
      ((contDiff_norm_sq ℝ (n := 1)).differentiable (by norm_num) 0).const_add 1
    have h2 : (1 : ℝ) + ‖(0 : E4)‖ ^ 2 ≠ 0 := by positivity
    have h3 := (DifferentiableAt.inv h1 h2).const_mul (-4)
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun ω => div_eq_mul_inv _ _)
  have key := (famWP hd).qucommute_paper_55g (fun n => Lsc (famWP hd).β0 n) (fun n => n) (cubePt 4) σ0sq hσ h.base hF3
    hd (fun n => rfl) (J := 1) (by show (1 : Fin 3) ≠ 0; decide) (by show (1 : Fin 3) ≠ 2; decide) (by norm_num)
    (fun a h1 h2 h3 => by
      have h2' : a ≠ (0 : Fin 3) := h2
      have h3' : a ≠ (2 : Fin 3) := h3
      exfalso; fin_cases a <;> simp_all) hdiff (A := 16) (by norm_num) (famWP_lim_55g hd) unitCube_bounded hfr hvol
    (fun n => rfl) (assDesign_cube (by norm_num)) (MLEJets.Bridge.NoisyScaleR52v.cube_quasiUnifK2_52v (by norm_num))
  rw [hβ] at key
  refine ⟨?_, ?_, ?_⟩
  · have := Vd_pos (d := 4) (by norm_num)
    unfold kapJ_55g; positivity
  · exact key.2.2.1
  · exact key.2.2.2

/-- **Main-text `thm:part2`, all clauses**: the bundle with the sharp boundary constant when
the smoothness is unknown.

| clause | declaration |
|---|---|
| (a)(i) bounds, every design; (a)(ii) noise variance | `P1ScoreFamily.part2_a_every_design_paper_51m` |
| (a)(iii) designs without large gaps, smoothness known | `P1ScoreFamily.part2_a_iii_nlorders_51m` |
| (a)(iii) boundary order, sharp constant, wider class, smoothness known | `P1ScoreFamily.part2_a_iii_sharp_51m` |
| (b) minimax at every nuisance value (and one step, ML in the chart) | `P1ScoreFamily.part2_b_Sc_paper_52f` |
| (b) one step, nuisance at any `η*`, every `η`, paper's coordinate | `P1ScoreFamily.part2_b_onestep_lin_eta_55g` |
| (b) ML over `Θ × H₁ × S`, every `η ∈ H`, paper's coordinate | `P1ScoreFamily.part2_b_ml_lin_55a` |
| (b) a maximiser exists | `P1ScoreFamily.part2_b_exists_max_55g` |
| (b) non-vacuity (Matérn, `d ≤ 3`) | `R55g.matern_part2_b_55g` |
| (c) all of (a)(iii) (orders), (b), ML, general family, designs without large gaps | `NlBetaFamily.thm_part2_c_paper_55a` |
| (c) (a)(iii) (orders), (b), general family, `ass:nlregular` designs | `NlBetaFamily.thm_part2_c_LR_55a` |
| (c) (a)(iii), sharp boundary constant (`prop:qucommute`), designs without large gaps | `NlBetaFamily.qucommute_paper_55g` |
| (c) the same on `ass:nlregular` designs | `NlBetaFamily.qucommute_LR_55g` |
| (c) nuisance known, smaller package | `NlBetaFamily.nlbeta_c_paper_55a` |
| (c) "models that include Matérn in every dimension": `d ≥ 4`, genuine nuisance | `R55a.famWP_part2_c_55a` |
| (c) sharp constant, Matérn in `d = 4` | `R55g.famWP_qucommute_55g` |
| (c) Matérn, `d ≤ 3`, range a nuisance maximised over `H` | `NlBetaW.thm_part2_c_jointH_eta_paper_53a` |

`ass:nlregular` with repeated locations; the noiseless half of `prop:qucommute`, which `thm:part2` does not use). -/
theorem thm_part2_paper_55g :
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_a_every_design_paper_51m) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_nlorders_51m) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_sharp_51m) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_b_Sc_paper_52f) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_b_onestep_lin_eta_55g) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_b_ml_lin_55a) ∧
    (type_of% @MLEJets.Bridge.P1ScoreFamily.part2_b_exists_max_55g) ∧
    (type_of% @MLEJets.Bridge.R55g.matern_part2_b_55g) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.thm_part2_c_paper_55a) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.thm_part2_c_LR_55a) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.qucommute_paper_55g) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.qucommute_LR_55g) ∧
    (type_of% @MLEJets.NlBeta.NlBetaFamily.nlbeta_c_paper_55a) ∧
    (type_of% @MLEJets.Bridge.R55a.famWP_part2_c_55a) ∧
    (type_of% @MLEJets.Bridge.R55g.famWP_qucommute_55g) ∧
    (type_of% @MLEJets.NlBetaW.thm_part2_c_jointH_eta_paper_53a) :=
  ⟨@MLEJets.Bridge.P1ScoreFamily.part2_a_every_design_paper_51m,
    @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_nlorders_51m,
    @MLEJets.Bridge.P1ScoreFamily.part2_a_iii_sharp_51m,
    @MLEJets.Bridge.P1ScoreFamily.part2_b_Sc_paper_52f,
    @MLEJets.Bridge.P1ScoreFamily.part2_b_onestep_lin_eta_55g,
    @MLEJets.Bridge.P1ScoreFamily.part2_b_ml_lin_55a,
    @MLEJets.Bridge.P1ScoreFamily.part2_b_exists_max_55g,
    @MLEJets.Bridge.R55g.matern_part2_b_55g,
    @MLEJets.NlBeta.NlBetaFamily.thm_part2_c_paper_55a,
    @MLEJets.NlBeta.NlBetaFamily.thm_part2_c_LR_55a,
    @MLEJets.NlBeta.NlBetaFamily.qucommute_paper_55g,
    @MLEJets.NlBeta.NlBetaFamily.qucommute_LR_55g,
    @MLEJets.NlBeta.NlBetaFamily.nlbeta_c_paper_55a,
    @MLEJets.Bridge.R55a.famWP_part2_c_55a,
    @MLEJets.Bridge.R55g.famWP_qucommute_55g,
    @MLEJets.NlBetaW.thm_part2_c_jointH_eta_paper_53a⟩

end MLEJets.Bridge.R55g
end
