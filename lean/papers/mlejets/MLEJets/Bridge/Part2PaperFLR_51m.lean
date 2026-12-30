import MLEJets.Bridge.P2NoisyLR_51m
import MLEJets.Bridge.Part2PaperFK2_51m

/-!
# `thm:part2`(a)(iii), (b) on locally regular designs

Paper: `supp/part2.tex` l.204–223 (`ass:nlregular`, `prop:nlregular`).

* `NlRegularDesign s D K x`: locations in `D`, distinct (extra, non-paper: `ass:nlregular` counts locations with
  multiplicity), and `ass:nlregular`: an LPR degree `m ≥ d` with `2m+2+d > s` and `2d/(m+1+d) < 1 − d/s` (`s = 2β₀`), a
  compact `K₁ ⊆ D°` with nonempty interior, radii `r_n → 0` with `r_n ≤ n^{-1/d+o(1)}` (`∀δ>0`, eventually
  `r_n ≤ n^{-1/d+δ}`) and `0 < c₁ ≤ C₁` with (i), (ii) of the assumption for all large `n` (`NlRegularAt`).
* **`part2_paper_F_LR_51m`**: the (a)(iii) and (b) clauses of `part2_paper_F` on such designs (proofs: the `_LR` lemmas
  of `P2NoisyLR_51m.lean`, Construction 4 via `constr4HypCN_concrete`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 GaussianLean.Taper MLEJets.NlMass MLEJets.Part1Lower

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`ass:nlregular`** (locally regular design) for the design `x` with `K n` locations in `D`, with distinct
locations; `s = 2β₀`. -/
def NlRegularDesign (s : ℝ) (D : Set E) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) : Prop :=
  (∀ n j, x n j ∈ D) ∧ (∀ n, Function.Injective (x n)) ∧
  ∃ m : ℕ, d ≤ m ∧ s < 2 * (m : ℝ) + 2 + d ∧ closeExp d m < 1 - d / s ∧
  ∃ K₁ : Set E, IsCompact K₁ ∧ K₁ ⊆ interior D ∧ (interior K₁).Nonempty ∧
  ∃ rr : ℕ → ℝ, (∀ n, 0 < rr n) ∧ Tendsto rr atTop (𝓝 0) ∧
    (∀ δ > 0, ∀ᶠ n in atTop, rr n ≤ ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)) + δ)) ∧
  ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ ∀ᶠ n in atTop, NlRegularAt m (x n) ((K n : ℕ) : ℝ) (rr n) c₁ C₁ K₁

set_option maxHeartbeats 2000000 in
/-- **`thm:part2`(a)(iii) and (b) on locally regular designs** (`prop:nlregular`). -/
theorem part2_paper_F_LR_51m {σ0sq : ℝ} (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt P.η0)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) :
    -- (a)(iii), locally regular designs: each jet term alone, and with all other coordinates and `σ_ε²` estimated
    (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), NlRegularDesign P.s D K x →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
        c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
        c * P.Jε K n j ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc j)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ J : Fin q, 2 * P.γ J = d →
        c * Real.log ((K n : ℕ) : ℝ) ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc J))) ∧
    -- (b), locally regular designs
    (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), NlRegularDesign P.s D K x →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop →
      -- minimax at every nuisance value
      (∀ η ∈ P.H', LamMinimaxAt
        (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η) ∧
      -- the one-step estimator at every nuisance value
      (∀ η ∈ P.H', P.NlNondegAt η → (∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ η ω) P.U) →
        ∀ (T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ),
        BddP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
          (fun n ω => ‖T n ω‖) →
        ∀ (Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
        (∀ i j, ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
          (fun n ω => Ihat n ω i j -
            (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.I n (T n ω) η i j)) →
        ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
            (fun n ω => ‖oneStepEst (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.sc
              Ihat T η n ω -
              ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Γ n η)⁻¹ *ᵥ
                (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Z n η ω‖) ∧
          AttainsAt (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
            (oneStepEst (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.sc
              Ihat T η) η) ∧
      -- maximum likelihood with the nuisance fixed at `η`
      (∀ η (hη : η ∈ P.H'), P.NlNondegAt η → ∀ Θ : Set (Fin q → ℝ), Θ ∈ 𝓝 P.θ0 →
        (∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U) →
        (∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
          ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η) →
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
          (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
          (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {η} S →
        ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
            (fun n ω => ‖(S n ω).1 -
              ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Γ n η)⁻¹ *ᵥ
                (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Z n η ω‖) ∧
          AttainsAt (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
            (fun n ω => (S n ω).1) η) ∧
      -- maximum likelihood jointly over `Θ × H`, data from `P_{ϑ₀,η}`, `η ∈ H`
      (P.JointC2 → ∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → ∀ hH : H ⊆ P.H', ∀ η (hηH : η ∈ H),
        P.NlNondegAt η → ∀ Θ : Set (Fin q → ℝ), Θ ∈ 𝓝 P.θ0 →
        (∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U) →
        (∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, ∀ η' ∈ H,
          c * ‖u‖ ^ 2 - C₀ ≤
            ((P.rebase (hH hηH)).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η') →
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
          (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
          (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) H S →
        ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
            (fun n ω => ‖(S n ω).1 -
              ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Γ n η)⁻¹ *ᵥ
                (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Z n η ω‖) ∧
          AttainsAt (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
            (fun n ω => (S n ω).1) η)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hslow, hdiff, hgrad, hbl, hgr⟩ := hnd
  refine ⟨fun K x hQ hK => ?_, fun K x hQ hK => ?_⟩
  · obtain ⟨hxD, hx, m, hmd, hsm, ham, K₁, hK₁c, -, hK₁i, rr, hrr, hrr0, hrate, c₁, C₁, hc₁, -, hreg⟩ := hQ
    exact ⟨P.noisy_hinfo_locreg K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK m hmd hsm ham rr hrr hrr0 hrate hc₁ hreg,
      P.noisy_effInfo_lower_LR K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hD hxD hK₁c hK₁i hx hK m hmd hsm ham rr hrr hrr0 hrate hc₁ hreg,
      P.noisy_effInfo_boundary_log_LR K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hD hxD hK₁c hK₁i hx hK m hmd hsm ham rr hrr hrr0 hrate hc₁ hreg⟩
  · obtain ⟨hxD, hx, m, hmd, hsm, ham, K₁, hK₁c, -, hK₁i, rr, hrr, hrr0, hrate, c₁, C₁, hc₁, -, hreg⟩ := hQ
    refine ⟨P.noisy_lamMinimax_eta_paper_LR K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK m hmd hsm ham rr hrr hrr0 hrate hc₁ hreg hD hxD,
      fun η hη hndη hD2c T hT Ihat hadm => ?_, fun η hη hndη Θ hΘ hΘU hkl S hS => ?_,
      fun hJ H hHc hHv hH η hηH hndη Θ hΘ hΘU hkl S hS => ?_⟩
    · obtain ⟨hslowη, hdiffη, hgradη, hblη, hgrη⟩ := hndη
      exact P.noisy_onestep_eta_paper'_LR K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK m hmd hsm ham rr hrr hrr0 hrate hc₁ hreg hD hxD hη
        hslowη hdiffη hgradη hblη hgrη hD2c hT hadm
    · obtain ⟨hslowη, hdiffη, hgradη, hblη, hgrη⟩ := hndη
      exact P.noisy_mle_fixed_eta_paper''_LR K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK m hmd hsm ham rr hrr hrr0 hrate hc₁ hreg hD hxD hη
        hslowη hdiffη hgradη hblη hgrη hΘ hΘU hkl hS
    · obtain ⟨hslowη, hdiffη, hgradη, hblη, hgrη⟩ := hndη
      exact P.noisy_mle_joint_eta_paper_LR K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hK₁c hK₁i hx hK m hmd hsm ham rr hrr hrr0 hrate hc₁ hreg hD hxD hΘ hΘU
        hJ hHc hHv hH hηH hslowη hdiffη hgradη hblη hgrη hkl hS

end MLEJets.Bridge.P1ScoreFamily
