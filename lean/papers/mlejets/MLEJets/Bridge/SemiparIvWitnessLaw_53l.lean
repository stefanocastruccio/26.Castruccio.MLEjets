import MLEJets.Bridge.SemiparIvLaw_53l

/-!
# `thm:semipar` branch (iv): non-vacuity of the limit-law statement

**`semipar_iv_witness_law_53l`**: the conclusion of `semipar_iv_working_law_53l` for the instance of
`semipar_iv_witness_53l` (Matérn `(τ,β)` working family `fam2W`, `d ≥ 4`, non-Matérn truth
`h_⋆ = (1+|ω|²)^{-d}`, cube design): every hypothesis is discharged.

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
/-- **The limit-law clause of `thm:semipar`(iv) is not vacuous** (non-Matérn truth, Matérn `(τ,β)` working family,
`d ≥ 4`, cube design): every measurable exact working maximiser computed from the stage data has the limit law
`N(0,Γ⁻¹)` under `f_⋆` along every subsequence on which `Γₙ → Γ ≻ 0`. -/
theorem semipar_iv_witness_law_53l (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → Real.log 2 < κ →
    ∀ (A0 : P2Atoms (2 + 1) (0 + 1) (fun n => n + 1)) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    ∀ (Aw : P2Atoms (2 + 1) 0 (fun n => n + 1))
      (uh : ℕ → (∀ n, Fin (n + 1) → ℝ) → P2Vec (2 + 1)) (eh : ℕ → (∀ n, Fin (n + 1) → ℝ) → P2Vec 0),
      (((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1))
        ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
        ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel Aw).IsMax
        (((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1))
          ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
          ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel Aw).L
        ((fam2W hd).noisyRawSet_52m (Lw d) ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1))
          σ0sq) σ0sq (th2Wb d) (Icc (σ0sq / 2) (2 * σ0sq))) {(fam2W hd).η0} uh eh →
      ((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1))
        ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
        ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toGauss.IsStageStat
          uh →
      (∀ n, AEMeasurable (uh n) ((fam2W hd).starLaw_53l (hsW_53l d) (Nat.cast_nonneg d) (Lw d) (fun n => n + 1)
          (fun n => cubePt d (n + 1)) σ0sq hσ
          ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
          ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq))) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => (((fam2W hd).noisyCov (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1))
        ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
        ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq) σ0sq hσ).toModel
          Aw).Γn (φ k) (fam2W hd).η0) atTop (𝓝 Γ) → Γ.PosDef →
      TendstoInDistribution (fun k => uh (φ k)) atTop id
        (fun _ => (fam2W hd).starLaw_53l (hsW_53l d) (Nat.cast_nonneg d) (Lw d) (fun n => n + 1)
          (fun n => cubePt d (n + 1)) σ0sq hσ
          ((fam2W hd).natΔ (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq)
          ((fam2W hd).natΔ_pos (Lw d) (fun n => n + 1) (fun n => cubePt d (n + 1)) σ0sq))
        (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  have hd0 : 0 < d := by omega
  obtain ⟨c, h⟩ := fam2W_nlBetaAss hd4
  obtain ⟨CG, hF3⟩ := fam2W_quNearF3w hd
  have h2 : ∀ b : Fin 2, b = (fam2W hd).iτ ∨ b = (fam2W hd).iβ := fun b => by
    rw [fam2W_iτ, fam2W_iβ]; fin_cases b <;> simp
  have hS : Icc (σ0sq / 2) (2 * σ0sq) ∈ 𝓝 σ0sq := Icc_mem_nhds (by linarith) (by linarith)
  have hSκ : ∀ s ∈ Icc (σ0sq / 2) (2 * σ0sq), |Real.log (s / σ0sq)| ≤ Real.log 2 := fun s hs => by
    refine abs_log_le_log_two ?_ ?_
    · rw [le_div_iff₀ hσ]; linarith [hs.1]
    · rw [div_le_iff₀ hσ]; linarith [hs.2]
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
  obtain ⟨Cs0, hmain⟩ := (fam2W hd).semipar_iv_working_law_53l (Lw d) (fun n => n + 1)
    (fun n => cubePt d (n + 1)) σ0sq hσ (hsW_53l d) (Nat.cast_nonneg d) (D2w d) h hCg (hsW_grad_53l hd) hF3 h2
    hS hSκ (fun n => rfl) (tendsto_add_atTop_nat 1)
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn Aw uh eh hmax hst => ?_⟩
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd unitCube_bounded (fun n j => cubePt_mem j)
    (MLEJets.NlBetaW.trivDesign _ (fun _ _ => 0)) unitCube_interior_nonempty (4 * d) (by omega) hβm hcl
    (Real.sqrt_pos.2 (by exact_mod_cast hd0)) hfill trivial (Or.inl trivial) Aw uh eh hmax hst

end MLEJets.Bridge.SemiparIvR53l
