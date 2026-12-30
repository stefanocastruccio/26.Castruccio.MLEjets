import MLEJets.Bridge.MaternNlBetaPaper_53g
import MLEJets.Bridge.P2NoisyMinimax
import MLEJets.MaternWitness

/-!
# non-vacuity of `matern_nlbeta_a_paper_53g` (the cube grid, the literal Matérn instance)

* **`matern_cube_nlbeta_a_53g`**: for any `P` with `MaternOn_52t P Θ'`, `d ≥ 4`, on the cube grid `cubePt d` of
  `[0,1]^d` with `K_n = n` (`cube_quasiUnifK2_52v`), `prop:nlbeta`(a) holds with no further hypothesis.
* **`matern_nlbeta_a_nonvacuous_53g`**: there is a concrete `P : NlBetaFamily 3 0 d` (`maternJetNlBeta_52t` with
  affine links, truth `(τ₀, a₀, β₀) = (0, 2, d/2 + 1)`, `a ∈ (1,2)`-link, `β`-link `(d/2+1/2, d/2+1)`), a set `Θ'`
  with `MaternOn_52t P Θ'`, for which the cube grid is a `QuasiUnifK2` design and the conclusion of
  `prop:nlbeta`(a) (`NlBetaInfoConcl`, the weighted diagonal lower bounds, `NlBetaInfoEps_52u`) holds, with
  `Δ ≡ 1`, `σ₀² = 1`. So the hypotheses of `matern_nlbeta_a_paper_53g` are jointly satisfiable.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.MaternNlBetaR53g

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1 Matrix
open MLEJets.NlBeta MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53d
open GaussianLean.Skeleton MLEJets.Bridge GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r : ℕ} {P : NlBetaFamily 3 r d} {Θ' : Set (Fin 3 → ℝ)}

/-- **`prop:nlbeta`(a) for the Matérn `(τ, a, β)` family, `d ≥ 4`, on the cube grid** (`K_n = n`). -/
theorem matern_cube_nlbeta_a_53g (hM : MaternOn_52t P Θ') (hd : 4 ≤ d) (Δ : ℕ → Fin (3 + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A : P2Atoms (3 + 1) r (fun n => n)) :
    (NlBetaInfoConcl (fun n => ((P.noisyCov (fun n => Lsc P.β0 n) (fun n => n) (MLEJets.Part1Lower.cubePt d) Δ hΔ
        σ0sq hσ).toModel A).Info n 0 ((P.noisyCov (fun n => Lsc P.β0 n) (fun n => n) (MLEJets.Part1Lower.cubePt d)
        Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ) (fun n => noiseFreq P.β0 n) d ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ b : Fin 3,
      c * wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 n) b ≤
        ((P.noisyCov (fun n => Lsc P.β0 n) (fun n => n) (MLEJets.Part1Lower.cubePt d) Δ hΔ σ0sq hσ).toModel A).Info
          n 0 ((P.noisyCov (fun n => Lsc P.β0 n) (fun n => n) (MLEJets.Part1Lower.cubePt d) Δ hΔ σ0sq hσ).toModel
          A).η0 (Fin.castSucc b) (Fin.castSucc b)) ∧
    P.NlBetaInfoEps_52u (fun n => Lsc P.β0 n) (fun n => n) (MLEJets.Part1Lower.cubePt d) σ0sq
      (fun _ => GaussianLean.R1.wP (2 : ℝ)) := by
  have hd0 : 0 < d := by omega
  have hQ := MLEJets.Bridge.NoisyScaleR52v.cube_quasiUnifK2_52v (d := d) hd0
  exact ⟨matern_nlbeta_a_paper_53g hM hd _ _ _ Δ hΔ σ0sq hσ (fun n => rfl) MLEJets.Part1Lower.unitCube_bounded
      hQ A tendsto_id,
    matern_nlbeta_infoEps_paper_53g hM hd _ _ _ Δ hΔ σ0sq hσ (fun n => rfl) MLEJets.Part1Lower.unitCube_bounded
      hQ A tendsto_id⟩

/-- **Non-vacuity witness**: a concrete Matérn `(τ, a, β)` family in `d ≥ 4` satisfying `MaternOn_52t`, the cube
grid as a `QuasiUnifK2` design, and the conclusion of `prop:nlbeta`(a) on it. -/
theorem matern_nlbeta_a_nonvacuous_53g (hd : 4 ≤ d) :
    ∃ (P : NlBetaFamily 3 0 d) (Θ' : Set (Fin 3 → ℝ)), MaternOn_52t P Θ' ∧
      MLEJets.Bridge.P1ScoreFamily.QuasiUnifK2 (MLEJets.Part1Lower.unitCube d) (fun n => n)
        (MLEJets.Part1Lower.cubePt d) ∧
      (NlBetaInfoConcl (fun n => ((P.noisyCov (fun n => Lsc P.β0 n) (fun n => n) (MLEJets.Part1Lower.cubePt d)
          (fun _ _ => 1) (fun _ _ => one_pos) 1 one_pos).toModel (P2Atoms.triv (3 + 1) 0 (fun n => n))).Info n 0
          ((P.noisyCov (fun n => Lsc P.β0 n) (fun n => n) (MLEJets.Part1Lower.cubePt d) (fun _ _ => 1)
          (fun _ _ => one_pos) 1 one_pos).toModel (P2Atoms.triv (3 + 1) 0 (fun n => n))).η0)
          (Fin.castSucc P.iτ) (Fin.castSucc P.iβ) (fun n => noiseFreq P.β0 n) d ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ b : Fin 3,
        c * wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 n) b ≤
          ((P.noisyCov (fun n => Lsc P.β0 n) (fun n => n) (MLEJets.Part1Lower.cubePt d) (fun _ _ => 1)
            (fun _ _ => one_pos) 1 one_pos).toModel (P2Atoms.triv (3 + 1) 0 (fun n => n))).Info n 0
            ((P.noisyCov (fun n => Lsc P.β0 n) (fun n => n) (MLEJets.Part1Lower.cubePt d) (fun _ _ => 1)
            (fun _ _ => one_pos) 1 one_pos).toModel (P2Atoms.triv (3 + 1) 0 (fun n => n))).η0
            (Fin.castSucc b) (Fin.castSucc b)) ∧
      P.NlBetaInfoEps_52u (fun n => Lsc P.β0 n) (fun n => n) (MLEJets.Part1Lower.cubePt d) 1
        (fun _ => GaussianLean.R1.wP (2 : ℝ)) := by
  have hdm : (d : ℝ) < 2 * ((d : ℝ) / 2 + 1 / 2) := by linarith
  have hβc : (d : ℝ) / 2 + 1 / 2 < (d : ℝ) / 2 + 1 := by linarith
  have hM := maternJetNlBeta_maternOn_52t (d := d) (r := 0) (am := 1) (ac := 2) one_pos (by norm_num) hβc hdm
    0 2 ((d : ℝ) / 2 + 1) (by norm_num) (by linarith) 0
  refine ⟨_, _, hM, MLEJets.Bridge.NoisyScaleR52v.cube_quasiUnifK2_52v (d := d) (by omega), ?_⟩
  exact matern_cube_nlbeta_a_53g hM hd (fun _ _ => 1) (fun _ _ => one_pos) 1 one_pos
    (P2Atoms.triv (3 + 1) 0 (fun n => n))

end MLEJets.Bridge.MaternNlBetaR53g
