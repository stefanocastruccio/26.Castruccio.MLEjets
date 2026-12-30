import MLEJets.Bridge.NlBetaFarHPaper_54b
import MLEJets.Bridge.NlBetaPertWitness_53v

/-!
# a non-inert witness for `nlbeta_c_jointH_paper_54b` with every hypothesis discharged

* **`famWP_c_jointH_54b`**: for the Matérn family with a GENUINE nuisance (`famWP` of 53v:
  `ℓ'(ϑ,η,ω) = ℓ_W(ϑ,ω) + η₁(1+|ω|²)^{-d/2}`, `H = B̄(0,1) ⊆ ℝ¹`, `η₀ = 0`, `d ≥ 4`, cube grid), the conclusion of
  `prop:nlbeta`(c) jointly over `H` holds with NO input: every hypothesis of `nlbeta_c_jointH_paper_54b` is discharged
  (`famWP_inputs_53v`), and the nuisance is genuine (`ℓ'(ϑ,η) − ℓ'(ϑ,η₀) = η₁g`, `g > 0`, `Dηℓ' ≠ 0`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R54b

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.NlBeta
open MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge GaussianLean.Taper
open MLEJets.Bridge.MaternNlBetaR52t MLEJets.Bridge.MaternNlBetaR53h MLEJets.Bridge.MaternNlBetaR53m
  MLEJets.Part1Lower MLEJets.Bridge.R53v

variable {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(c) jointly over `H = B̄(0,1)` for the Matérn family with a genuine nuisance (`famWP`, `d ≥ 4`,
cube grid): every hypothesis of `nlbeta_c_jointH_paper_54b` discharged.** Every exact joint maximiser over the raw
`Θ × H × S` satisfies `Expand` at `η₀`; and the nuisance is not inert. -/
theorem famWP_c_jointH_54b (hd4 : 4 ≤ d) (hd : 1 ≤ d) (σ0sq : ℝ) (hσ : 0 < σ0sq) :
    (∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → Real.log 2 < κ →
      ∀ (A0 : P2Atoms (3 + 1) 1 (fun n => n)) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
      let M := (famWP hd).modelG_52m (fun θ _ ω a => mD2ℓ θ ω a) (fun _ => GaussianLean.R1.wP 2)
        (fun n => Lsc (famWP hd).β0 n) (fun n => n) (cubePt d)
        ((famWP hd).natΔ (fun n => Lsc (famWP hd).β0 n) (fun n => n) (cubePt d) σ0sq)
        ((famWP hd).natΔ_pos (fun n => Lsc (famWP hd).β0 n) (fun n => n) (cubePt d) σ0sq) σ0sq hσ κ Cs A0 wN Cn
      let U := (famWP hd).noisyRawSet_52m (fun n => Lsc (famWP hd).β0 n)
        ((famWP hd).natΔ (fun n => Lsc (famWP hd).β0 n) (fun n => n) (cubePt d) σ0sq) σ0sq (thWb d)
        (Icc (σ0sq / 2) (2 * σ0sq))
      ∀ uh eh, M.IsMax M.L U (closedBall 0 1) uh eh → M.Expand uh (famWP hd).η0) ∧
    -- the nuisance is genuine
    (∀ θ (η : P2Vec 1) ω, (famWP hd).ℓ θ η ω - (famWP hd).ℓ θ (famWP hd).η0 ω = η 0 * gW (d : ℝ) ω) ∧
    (∀ ω : EuclideanSpace ℝ (Fin d), 0 < gW (d : ℝ) ω) ∧
    (∀ θ η (ω : EuclideanSpace ℝ (Fin d)), pertDη (q := 3) (gW (d : ℝ)) θ η ω ≠ 0) := by
  obtain ⟨c, C, CG, h, hF3, hIE, hm1, hm2, hm3, hfill, hg1, hg2, hg3⟩ := famWP_inputs_53v hd4 hd σ0sq hσ
  have hS : Icc (σ0sq / 2) (2 * σ0sq) ∈ 𝓝 σ0sq := Icc_mem_nhds (by linarith) (by linarith)
  have hSκ : ∀ s ∈ Icc (σ0sq / 2) (2 * σ0sq), |Real.log (s / σ0sq)| ≤ Real.log 2 := fun s hs => by
    refine abs_log_le_log_two ?_ ?_
    · rw [le_div_iff₀ hσ]; linarith [hs.1]
    · rw [div_le_iff₀ hσ]; linarith [hs.2]
  have hd0 : 0 < d := by omega
  obtain ⟨Cs0, hmain⟩ := nlbeta_c_jointH_paper_54b (P := famWP hd) (fun n => Lsc (famWP hd).β0 n) (fun n => n)
    (cubePt d) (fun θ _ ω a => mD2ℓ θ ω a) σ0sq hσ h hF3 hS hSκ (fun n => rfl) tendsto_id
  refine ⟨⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn => ?_⟩, hg1, hg2, hg3⟩
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd unitCube_bounded (fun n j => cubePt_mem j) hIE
    unitCube_interior_nonempty (4 * d) hm1 hm2 hm3 (Real.sqrt_pos.2 (by exact_mod_cast hd0)) hfill

end MLEJets.Bridge.R54b
