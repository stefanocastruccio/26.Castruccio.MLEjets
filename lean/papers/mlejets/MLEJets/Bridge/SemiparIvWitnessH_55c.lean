import MLEJets.Bridge.SemiparIvMLStarH_55c
import MLEJets.Bridge.NlBetaMLExist_55c
import MLEJets.Bridge.NlBetaFarHWitness_54b
import MLEJets.Bridge.SemiparIvLaw_53l

/-!
# `thm:semipar`(iv) is not vacuous, with a GENUINE nuisance and a non-trivial `h_⋆`

Working family: 53v's `famWP` (`d ≥ 4`), the Matérn family `e^τ(a+|ω|²)^{-β}` with jets `(τ, a, β)` (`a`, the
range parameter, is a power coordinate of order 2) times the nuisance factor `exp(η₁(1+|ω|²)^{-d/2})`, `η₀ = 0`, `H = B̄(0,1) ⊆ ℝ¹`. Truth:
`f_⋆ = f_{ϑ₀,η₀}(1+h_⋆)`, `h_⋆ = (1+|ω|²)^{-d}` (53l's `hsW_53l`, `γ' = d`). Cube design, `S = [σ₀²/2, 2σ₀²]`.

**`famWP_ml_star_55c`**: every hypothesis of `semipar_iv_ml_H1_lin_J_55c` is discharged, `ass:infoeps` included
(`famWP_inputs_53v`), for every `η* ∈ H` and `H₁ ∈ {{η*}, H}`:
1. a stage-statistic exact maximiser of the working likelihood over `Θ × H₁ × S` EXISTS (at every `n`);
2. every such maximiser satisfies the three conclusions (expansion at `Zₙ`, at `Z⋆ₙ`, limit law) under `f_⋆`;
3. the nuisance is genuine, `h_⋆ > 0` everywhere, and `f_⋆` differs from the working spectral density at the truth
   everywhere.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.SemiparIvR55c

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.NlBeta
open MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge GaussianLean.Taper ProbabilityTheory
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53h MLEJets.Bridge.MaternNlBetaR53m
  MLEJets.Part1Lower MLEJets.Bridge.R53v MLEJets.Bridge.SemiparIvR53l
open MLEJets.Bridge.SemiparGrid52e (augJ)

variable {d : ℕ}

/-- The scale `Lₙ = log N_n` of the witness. -/
abbrev Lw (hd : 1 ≤ d) : ℕ → ℝ := fun n => Lsc (famWP hd).β0 n

/-- The working natural norming of the witness. -/
abbrev Δw (hd : 1 ≤ d) (σ0sq : ℝ) : ℕ → Fin (3 + 1) → ℝ :=
  (famWP hd).natΔ (Lw hd) (fun n => n) (cubePt d) σ0sq

/-- The working covariance model of the witness (natural norming). -/
abbrev Cw (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) : P2CovData (3 + 1) 1 d :=
  (famWP hd).noisyCov (Lw hd) (fun n => n) (cubePt d) (Δw hd σ0sq)
    ((famWP hd).natΔ_pos (Lw hd) (fun n => n) (cubePt d) σ0sq) σ0sq hσ

/-- The law of the data under `f_⋆ = f_{ϑ₀,η₀}(1+h_⋆)`. -/
def Pstar (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) : Measure (∀ n : ℕ, Fin n → ℝ) :=
  (famWP hd).starLaw_53l (hsW_53l d) (Nat.cast_nonneg d) (Lw hd) (fun n => n) (cubePt d) σ0sq hσ (Δw hd σ0sq)
    ((famWP hd).natΔ_pos (Lw hd) (fun n => n) (cubePt d) σ0sq)

instance isProb_Pstar (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) : IsProbabilityMeasure (Pstar hd σ0sq hσ) :=
  (famWP hd).starLaw_isProb_53l (Lw hd) (fun n => n) (cubePt d) σ0sq hσ (hsW_53l d) (Nat.cast_nonneg d) (Δw hd σ0sq)
    ((famWP hd).natΔ_pos (Lw hd) (fun n => n) (cubePt d) σ0sq)

set_option maxHeartbeats 4000000 in
/-- **`thm:semipar`(iv)(c), ML clause, is not vacuous with a genuine nuisance** (see the module docstring). -/
theorem famWP_ml_star_55c (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (A0 : P2Atoms (3 + 1) (1 + 1) (fun n => n)) (Aw : P2Atoms (3 + 1) 1 (fun n => n))
    (ηs : P2Vec 1) (hηs : ηs ∈ closedBall (0 : P2Vec 1) 1)
    (H₁ : Set (P2Vec 1)) (hH₁ : H₁ ∈ ({{ηs}, closedBall 0 1} : Set (Set (P2Vec 1)))) :
    -- the working maximiser exists, at every `n`, as a function of the stage data
    (∃ (uh : ℕ → (∀ n : ℕ, Fin n → ℝ) → P2Vec (3 + 1)) (eh : ℕ → (∀ n : ℕ, Fin n → ℝ) → P2Vec 1),
      ((Cw hd σ0sq hσ).toModel Aw).IsMax ((Cw hd σ0sq hσ).toModel Aw).L
        ((famWP hd).noisyRawSet_52m (Lw hd) (Δw hd σ0sq) σ0sq (thWb d) (Icc (σ0sq / 2) (2 * σ0sq))) H₁ uh eh ∧
      (Cw hd σ0sq hσ).toGauss.IsStageStat uh) ∧
    -- every such maximiser behaves under `f_⋆` as if the working family were correct
    (∀ (uh : ℕ → (∀ n : ℕ, Fin n → ℝ) → P2Vec (3 + 1)) (eh : ℕ → (∀ n : ℕ, Fin n → ℝ) → P2Vec 1),
      ((Cw hd σ0sq hσ).toModel Aw).IsMax ((Cw hd σ0sq hσ).toModel Aw).L
        ((famWP hd).noisyRawSet_52m (Lw hd) (Δw hd σ0sq) σ0sq (thWb d) (Icc (σ0sq / 2) (2 * σ0sq))) H₁ uh eh →
      (Cw hd σ0sq hσ).toGauss.IsStageStat uh →
      TendstoInMeasure (Pstar hd σ0sq hσ) (fun n ω => linU_53p (Δw hd σ0sq) σ0sq n (uh n ω) -
        P2act (((Cw hd σ0sq hσ).toModel Aw).Γn n (famWP hd).η0)⁻¹
          (((Cw hd σ0sq hσ).toModel Aw).Z n (famWP hd).η0 ω)) atTop 0 ∧
      TendstoInMeasure (Pstar hd σ0sq hσ) (fun n ω => linU_53p (Δw hd σ0sq) σ0sq n (uh n ω) -
        P2act (((Cw hd σ0sq hσ).toModel Aw).Γn n (famWP hd).η0)⁻¹
          (((((famWP hd).augW_53l (hsW_53l d) (Nat.cast_nonneg d)).noisyCov (Lw hd) (fun n => n) (cubePt d)
            (Δw hd σ0sq) ((famWP hd).natΔ_pos (Lw hd) (fun n => n) (cubePt d) σ0sq) σ0sq hσ).toModel A0).Z n
            (augJ (famWP hd).η0 1) ω)) atTop 0 ∧
      ((∀ n, AEMeasurable (fun ω => linU_53p (Δw hd σ0sq) σ0sq n (uh n ω)) (Pstar hd σ0sq hσ)) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ), StrictMono φ →
        Tendsto (fun k => ((Cw hd σ0sq hσ).toModel Aw).Γn (φ k) (famWP hd).η0) atTop (𝓝 Γ) → Γ.PosDef →
        TendstoInDistribution (fun k ω => linU_53p (Δw hd σ0sq) σ0sq (φ k) (uh (φ k) ω)) atTop id
          (fun _ => Pstar hd σ0sq hσ) (multivariateGaussian 0 Γ⁻¹))) ∧
    -- the nuisance is genuine
    (∀ θ (η : P2Vec 1) ω, (famWP hd).ℓ θ η ω - (famWP hd).ℓ θ (famWP hd).η0 ω = η 0 * gW (d : ℝ) ω) ∧
    (∀ ω : EuclideanSpace ℝ (Fin d), 0 < gW (d : ℝ) ω) ∧
    -- the deviation is non-trivial
    (∀ ω : EuclideanSpace ℝ (Fin d), 0 < (hsW_53l d).h ω) ∧
    (∀ ω : EuclideanSpace ℝ (Fin d), Real.exp ((famWP hd).ℓ (famWP hd).ϑ0 (famWP hd).η0 ω) <
      Real.exp ((famWP hd).ℓ (famWP hd).ϑ0 (famWP hd).η0 ω) * (1 + (hsW_53l d).h ω)) := by
  obtain ⟨c, C, CG, h, hF3, hIE, hm1, hm2, hm3, hfill, hg1, hg2, hg3⟩ := famWP_inputs_53v hd4 hd σ0sq hσ
  have hS : Icc (σ0sq / 2) (2 * σ0sq) ∈ 𝓝 σ0sq := Icc_mem_nhds (by linarith) (by linarith)
  have hSκ : ∀ s ∈ Icc (σ0sq / 2) (2 * σ0sq), |Real.log (s / σ0sq)| ≤ Real.log 2 := fun s hs => by
    refine abs_log_le_log_two ?_ ?_
    · rw [le_div_iff₀ hσ]; linarith [hs.1]
    · rw [div_le_iff₀ hσ]; linarith [hs.2]
  have hd0 : 0 < d := by omega
  have hsub : H₁ ⊆ closedBall 0 1 ∧ H₁.Nonempty ∧ IsCompact H₁ := by
    rcases hH₁ with rfl | rfl
    · exact ⟨by simpa using hηs, ⟨ηs, rfl⟩, isCompact_singleton⟩
    · exact ⟨subset_rfl, ⟨ηs, hηs⟩, isCompact_closedBall 0 1⟩
  have hh : ∀ ω : EuclideanSpace ℝ (Fin d), 0 < (hsW_53l d).h ω := fun ω => by
    show 0 < ((1 + ‖ω‖ ^ 2)⁻¹) ^ d
    positivity
  refine ⟨?_, fun uh eh hmax hst => ?_, hg1, hg2, hh, fun ω => ?_⟩
  · obtain ⟨uh, eh, h1, h2, -⟩ := h.exists_isMax_55c (Lw hd) (fun n => n) (cubePt d) (Δw hd σ0sq)
      ((famWP hd).natΔ_pos (Lw hd) (fun n => n) (cubePt d) σ0sq) σ0sq hσ Aw (S := Icc (σ0sq / 2) (2 * σ0sq))
      isCompact_Icc (fun s hs => by linarith [hs.1]) (mem_of_mem_nhds hS) hsub.1 hsub.2.2 hsub.2.1
    exact ⟨uh, eh, h1, h2⟩
  · exact (famWP hd).semipar_iv_ml_H1_lin_J_55c (Lw hd) (fun n => n) (cubePt d) σ0sq hσ (hsW_53l d)
      (Nat.cast_nonneg d) _ h (by positivity) (hsW_grad_53l hd) hF3 hS hSκ (fun n => rfl) tendsto_id hIE A0 Aw hd
      unitCube_bounded (fun n j => cubePt_mem j) unitCube_interior_nonempty (4 * d) hm1 hm2 hm3
      (Real.sqrt_pos.2 (by exact_mod_cast hd0)) hfill hsub.1 hsub.2.1 uh eh hmax hst
  · have := Real.exp_pos ((famWP hd).ℓ (famWP hd).ϑ0 (famWP hd).η0 ω)
    nlinarith [hh ω]

end MLEJets.Bridge.SemiparIvR55c
