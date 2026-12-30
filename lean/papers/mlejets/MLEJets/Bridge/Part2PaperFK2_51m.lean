import MLEJets.Bridge.P2NoisyK2_51m
import MLEJets.Part2PaperF

/-!
# `thm:part2`(a)(iii), (b) on designs with fill distance `O(n^{-1/d})` on a SUBSET

Paper: `supp/part2.tex` l.114–117 (prop:nlorders): the fill distance is asked only on some compact `K₂ ⊂ D°` with
nonempty interior, the design lying in `D`. `QuasiUnif` (`Part2PaperF.lean`) asked it on all of `D`.

* `QuasiUnifK2 D K x`: locations in `D` (REPEATS ALLOWED) and, for SOME set `D₂` with nonempty interior, fill
  distance `≤ C K^{-1/d}` on `D₂` (no compactness or `D₂ ⊆ D°` needed; this contains the paper's condition).
* **`part2_paper_F_K2_51m`**: the (a)(iii) and (b) clauses of `part2_paper_F` under `QuasiUnifK2` (proofs: the `_K2`
  lemmas of `P2NoisyK2_51m.lean`).

Not covered: locally regular designs (ass:nlregular, prop:nlregular).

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

/-- **Designs without large gaps, the paper's form** (prop:nlorders): locations in `D` (repeats allowed), fill
distance `≤ C K^{-1/d}` on some set `D₂` with nonempty interior. -/
def QuasiUnifK2 (D : Set E) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) : Prop :=
  (∀ n j, x n j ∈ D) ∧
  ∃ D₂ : Set E, (interior D₂).Nonempty ∧
    ∃ Ch : ℝ, ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))

/-- `QuasiUnif` (fill distance on all of `D`) is a special case. -/
theorem quasiUnifK2_of_quasiUnif {D : Set E} {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (h : QuasiUnif D K x) :
    QuasiUnifK2 D K x := by
  obtain ⟨hDi, hx, hxD, Ch, hfill⟩ := h
  exact ⟨hxD, D, hDi, Ch, hfill⟩

set_option maxHeartbeats 2000000 in
/-- **`thm:part2`(a)(iii) and (b) under the paper's design condition (fill distance on a subset).** -/
theorem part2_paper_F_K2_51m {σ0sq : ℝ} (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt P.η0)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) :
    -- (a)(iii), designs without large gaps: each jet term alone, and with all other coordinates and `σ_ε²` estimated
    (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), QuasiUnifK2 D K x →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
        c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
        c * P.Jε K n j ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc j)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ J : Fin q, 2 * P.γ J = d →
        c * Real.log ((K n : ℕ) : ℝ) ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc J))) ∧
    -- (b), designs without large gaps
    (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), QuasiUnifK2 D K x →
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
  · obtain ⟨hxD, D₂, hDi, Ch, hfill⟩ := hQ
    exact ⟨P.noisy_hinfo_rep K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hK hfill,
      P.noisy_effInfo_lower_K2 K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hD hxD hDi hK hfill,
      P.noisy_effInfo_boundary_log_K2 K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hD hxD hDi hK hfill⟩
  · obtain ⟨hxD, D₂, hDi, Ch, hfill⟩ := hQ
    refine ⟨P.noisy_lamMinimax_eta_paper_K2 K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hK hfill hD hxD,
      fun η hη hndη hD2c T hT Ihat hadm => ?_, fun η hη hndη Θ hΘ hΘU hkl S hS => ?_,
      fun hJ H hHc hHv hH η hηH hndη Θ hΘ hΘU hkl S hS => ?_⟩
    · obtain ⟨hslowη, hdiffη, hgradη, hblη, hgrη⟩ := hndη
      exact P.noisy_onestep_eta_paper'_K2 K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hK hfill hD hxD hη
        hslowη hdiffη hgradη hblη hgrη hD2c hT hadm
    · obtain ⟨hslowη, hdiffη, hgradη, hblη, hgrη⟩ := hndη
      exact P.noisy_mle_fixed_eta_paper''_K2 K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hK hfill hD hxD hη
        hslowη hdiffη hgradη hblη hgrη hΘ hΘU hkl hS
    · obtain ⟨hslowη, hdiffη, hgradη, hblη, hgrη⟩ := hndη
      exact P.noisy_mle_joint_eta_paper_K2 K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hK hfill hD hxD hΘ hΘU
        hJ hHc hHv hH hηH hslowη hdiffη hgradη hblη hgrη hkl hS

end MLEJets.Bridge.P1ScoreFamily
