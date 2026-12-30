import MLEJets.Bridge.SemiparIvOneStep_53l

/-!
# `thm:semipar` branch (iv): non-vacuity of the one-step statement

**`semipar_iv_witness_onestep_53l`**: the conclusion of `semipar_iv_onestep_53l` for the instance of
`semipar_iv_witness_53l` (Matérn `(τ,β)` working family `fam2W`, `d ≥ 4`, non-Matérn truth `h_⋆ = (1+|ω|²)^{-d}`,
cube design): every hypothesis of the theorem is discharged; the premises left are those on the estimator.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.SemiparIvR53l

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.NlBeta GaussianLean.Skeleton
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53c MLEJets.Bridge.MaternNlBetaR53h
open MLEJets.Bridge.SemiparGrid52e (augJ)

variable {d : ℕ}

open MLEJets.NlBeta.NlBetaFamily MLEJets.Part1Lower in
set_option maxHeartbeats 4000000 in
/-- **The one-step clause of `thm:semipar`(iv) is not vacuous** (non-Matérn truth, Matérn `(τ,β)` working family,
`d ≥ 4`, cube design). -/
theorem semipar_iv_witness_onestep_53l (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (A0 : P2Atoms (2 + 1) (0 + 1) (fun n => n + 1)) (Aw : P2Atoms (2 + 1) 0 (fun n => n + 1))
    (calU : ℕ → Set (P2Vec (2 + 1)))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n)
    (ut : ℕ → (∀ n, Fin (n + 1) → ℝ) → P2Vec (2 + 1)) (Ihat : ℕ → (∀ n, Fin (n + 1) → ℝ) → Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ)
    (T : ℕ → (∀ n, Fin (n + 1) → ℝ) → P2Vec (2 + 1))
    (huts : ((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toGauss.IsStageStat ut)
    (hIs : ((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toGauss.IsStageStat Ihat)
    (hTs : ((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toGauss.IsStageStat T)
    (hut : P2OP ((fam2W hd).starLaw_53l (hsW_53l d) (Nat.cast_nonneg d) (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq hσ ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)) ut)
    (hadm : ∀ i j, TendstoInMeasure
      ((fam2W hd).starLaw_53l (hsW_53l d) (Nat.cast_nonneg d) (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq hσ ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq))
      (fun n ω => P2norm ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq n)
        (Ihat n ω - (((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel Aw).Info n
          (ut n ω) (fam2W hd).η0) i j) atTop 0)
    (hT : (((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel Aw).IsOneStep
      (fam2W hd).η0 calU ut Ihat T) :
    TendstoInMeasure ((fam2W hd).starLaw_53l (hsW_53l d) (Nat.cast_nonneg d) (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq hσ ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq))
        (fun n ω => T n ω -
          P2act ((((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel Aw).Γn n
            (fam2W hd).η0)⁻¹
          ((((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel Aw).Z n (fam2W hd).η0 ω))
        atTop 0 ∧
    TendstoInMeasure ((fam2W hd).starLaw_53l (hsW_53l d) (Nat.cast_nonneg d) (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq hσ ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq))
      (fun n ω => T n ω -
        P2act ((((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel Aw).Γn n
          (fam2W hd).η0)⁻¹
        (((((fam2W hd).augW_53l (hsW_53l d) (Nat.cast_nonneg d)).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel
          A0).Z n (augJ (fam2W hd).η0 1) ω)) atTop 0 := by
  have hd0 : 0 < d := by omega
  obtain ⟨c, h⟩ := fam2W_nlBetaAss hd4
  obtain ⟨CG, hF3⟩ := fam2W_quNearF3w hd
  have h2 : ∀ b : Fin 2, b = (fam2W hd).iτ ∨ b = (fam2W hd).iβ := fun b => by
    rw [fam2W_iτ, fam2W_iβ]; fin_cases b <;> simp
  have hfill : ∀ᶠ n in atTop, ∀ y ∈ unitCube d, ∃ i, dist (cubePt d (n + 1) i) y ≤
      √(d : ℝ) * max (((n + 1 : ℕ) : ℕ) : ℝ) 1 ^ (-(1 / (d : ℝ))) := Eventually.of_forall fun n => by
    have hm : max (((n + 1 : ℕ) : ℕ) : ℝ) 1 = ((n + 1 : ℕ) : ℝ) :=
      max_eq_left (by exact_mod_cast Nat.le_add_left 1 n)
    rw [hm]
    exact cubePt_fill hd0 (Nat.le_add_left 1 n)
  have hβm : 2 * (fam2W hd).β0 < 2 * ((4 * d : ℕ) : ℝ) + 2 := by
    rw [fam2W_β0]; push_cast
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hcl : GaussianLean.Taper.closeExp d (4 * d) < 1 - d / (2 * (fam2W hd).β0) := by
    rw [fam2W_β0]; exact closeExp_witness hd
  have hCg : (0 : ℝ) ≤ 4 * d * 2 ^ d := by positivity
  exact (fam2W hd).semipar_iv_onestep_53l (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq hσ
    (hsW_53l d) (Nat.cast_nonneg d) (D2w d) h hCg (hsW_grad_53l hd) hF3 h2 (fun n => rfl)
    (tendsto_add_atTop_nat 1) A0 Aw hd unitCube_bounded (fun n j => cubePt_mem j) unitCube_interior_nonempty
    (4 * d) (by omega) hβm hcl (Real.sqrt_pos.2 (by exact_mod_cast hd0)) hfill calU hballs ut Ihat T huts hIs hTs
    hut hadm hT

end MLEJets.Bridge.SemiparIvR53l
