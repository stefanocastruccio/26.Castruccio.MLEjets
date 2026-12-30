import MLEJets.Part2PaperF
import MLEJets.NlSharpDesign
import MLEJets.NlEffDesign

/-!
# Main-text `thm:part2` collector, with the sharp boundary constant on `ass:design` designs

Paper: `sections/part2.tex`, `thm:part2`(a)(iii), second sentence ("At the boundary order this holds on a wider class
of designs, also when the other coordinates and the noise variance are estimated"), whose precise form is
`supp/part2.tex`, Proposition `prop:nlboundary` (l.120-123): `ass:nlnondeg`, a coordinate `J` with `γ_J = d/2` and
`|ω|^ds_J² → A` (two-sided limit, as in the paper), all other jet coordinates of order `γ_a < d/2`, designs with
`ass:design`.

`part2_paper_F_sharp`: every clause of `part2_paper_F`, plus the sharp constant on `ass:design` designs (`n` distinct
points in `D`, `|∂D| = 0`): `I_{n,JJ}/log n → κ_Jd/(2β)`, the efficient information with the other jet coordinates
estimated (`σ_ε²` known) `I^{eff,jet}_{n,J}/log n → κ_Jd/(2β)` (`noisy_jet_sharp_design`, with `BoundaryScoreAss` from
`boundaryScoreAss_of_nlNondegAt`), and with the other jet coordinates **and** `σ_ε²` estimated
`I^eff_{n,J}/log n → κ_Jd/(2β)` (`noisy_effInfo_sharp_design`).

NOT covered: (c) (unknown smoothness).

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

set_option maxHeartbeats 2000000 in
/-- **`thm:part2` collector**: `part2_paper_F` and the sharp boundary constant of (a)(iii) on `ass:design` designs
(the other jet coordinates estimated, with `σ_ε²` known and with `σ_ε²` estimated). -/
theorem part2_paper_F_sharp {σ0sq : ℝ} (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt P.η0)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) :
    (-- (a)(i), every design: the jet terms
    (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop →
      ∃ Cu : ℝ, 0 < Cu ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
        P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) ≤ Cu * P.Jε K n j) ∧
    -- (a)(i), every design: a term of the boundary order, information bound and MSE bound
    (∀ J : Fin q, (d : ℝ) ≤ 2 * P.γ J → ∀ A : ℝ, 0 < A →
      (∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → ‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ A + η) →
      (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
        ∀ ε > 0, ∃ N : ℕ, ∀ n, N ≤ K n → P.rawInfo K x σ0sq n (Fin.castSucc J) (Fin.castSucc J) ≤
          ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s) + ε) *
            Real.log (K n)) ∧
      (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → ∀ (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
        ∀ (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
          (θhat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → ℝ), (∀ n, Measurable (θhat n)) →
        ∀ c : ℝ, c < 1 / ((volume (closure D)).toReal / (2 * Real.pi) ^ d * A * volume.real (ball (0 : E) 1) *
          (d / P.s) / 2) →
        ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ t ∈ Icc (-(M / √(Real.log (K n)))) (M / √(Real.log (K n))),
          ENNReal.ofReal c < ENNReal.ofReal (Real.log (K n)) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - P.θ0 J - t) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              ((P.noisyCov K x Δ hΔ σ0sq hσ).Sig n ((t / Δ n J.castSucc) • EuclideanSpace.single J.castSucc 1)
                P.η0)))) ∧
    -- (a)(i) noise bound and (a)(ii), every design
    (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop →
      Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) / (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)))
        atTop (𝓝 1) ∧
      ∀ j : Fin q, (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
          c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) →
        Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) /
          Real.sqrt (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) *
            P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q))) atTop (𝓝 0) ∧
        Tendsto (fun n => (P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) -
          P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 /
            P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) /
          P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) atTop (𝓝 1) ∧
        Tendsto (fun n => (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) -
          P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 /
            P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) /
          P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) atTop (𝓝 1)) ∧
    -- (a)(iii), designs without large gaps: each jet term alone, and with all other coordinates and `σ_ε²` estimated
    (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), QuasiUnif D K x →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
        c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
        c * P.Jε K n j ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc j)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ J : Fin q, 2 * P.γ J = d →
        c * Real.log ((K n : ℕ) : ℝ) ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc J))) ∧
    -- (b), designs without large gaps
    (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), QuasiUnif D K x →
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
            (fun n ω => (S n ω).1) η))) ∧
    -- (a)(iii), sharp constant at the boundary order on `ass:design` designs: `I_JJ`, `I^eff` (`σ_ε²` known), `I^eff`
    (∀ J : Fin q, 2 * P.γ J = d → (∀ a, a ≠ J → 2 * P.γ a < d) → ∀ A : ℝ, 0 < A →
      (∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 - A| ≤ η) →
      volume (frontier D) = 0 →
      ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n, K n = n) → (∀ n, Function.Injective (x n)) →
        (∀ n j, x n j ∈ D) → MLEJets.Part1Lower.AssDesign D x →
        Tendsto (fun n : ℕ => P.rawInfo K x σ0sq n J.castSucc J.castSucc / Real.log n) atTop
            (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) ∧
          Tendsto (fun n : ℕ => P2effInfo (P.jetInfo K x σ0sq n) J / Real.log n) atTop
            (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) ∧
          Tendsto (fun n : ℕ => P2effInfo (P.rawInfo K x σ0sq n) J.castSucc / Real.log n) atTop
            (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s)))) := by
  refine ⟨P.part2_paper_F hσ hU hd hγd hnd hD hvol, fun J hγJ hγa A hA hlim hfr K x hKn hx hxD hdes => ?_⟩
  have hB := P.boundaryScoreAss_of_nlNondegAt hd J hnd hγJ hγa hlim
  exact ⟨(P.noisy_jet_sharp_design K x σ0sq hσ hd J hB hA hnd.1 hx hD hfr hvol hKn hxD hdes).1,
    (P.noisy_jet_sharp_design K x σ0sq hσ hd J hB hA hnd.1 hx hD hfr hvol hKn hxD hdes).2,
    P.noisy_effInfo_sharp_design K x σ0sq hσ hd hγd hnd J hγJ hγa hA hlim hx hD hfr hvol hKn hxD hdes⟩

end MLEJets.Bridge.P1ScoreFamily
