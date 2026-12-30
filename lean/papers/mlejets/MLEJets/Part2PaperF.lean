import MLEJets.NlBoundaryMse
import MLEJets.NlEffInfo
import MLEJets.Bridge.P2NoisyMleEta
import MLEJets.Bridge.P2NoisyEta

/-!
# Main-text `thm:part2` (any design, with measurement error) on the concrete noisy model: what is proved

Paper: `sections/part2.tex`, `thm:part2`. One theorem, `part2_paper_F`, collects the clauses proved on the family's
noisy model `N(0, Σ[f_{θ₀+Δu,η}] + σ_ε²(u)I)` (`P.noisyCov`), each with its own design class and premises.

Paper assumptions and their Lean form:
* `ass:ellip`, `ass:score`(a) (`log f` `C²` in `θ` on `U`, the bounds `b1`, `b2`): the structure `P1ScoreFamily`,
  with `hU : U ∈ 𝓝θ₀`; `JointC2` (joint `C²` in `(θ,η)`) where ML over the nuisance needs it;
* "`log f` varies slowly at the truth" and `ass:nlnondeg` at `(ϑ₀,η)`: `NlNondegAt η` (slow variation, the score
  gradients bounded by `C w_{γ_b+1}`, `∫_{1≤|ω|≤K'}s_b² ≥ c∫w_{γ_b}²`, the Gram eigenvalue bound);
* the jet orders `2γ_j ≤ d`, `1 ≤ d`; the noise variance `σ₀² > 0`;
* designs: locations in a bounded `D` with `|D̄| > 0`, `Kₙ → ∞` (every design, repeats allowed); "designs without large
  gaps": `QuasiUnif` (interior nonempty, distinct points, fill distance `≤ C_hKₙ^{-1/d}`);
* boundary order of `θ_J`: `d ≤ 2γ_J` and `limsup|ω|^d s_J² ≤ A`, `A > 0`;
* (b): ML "when the likelihood has no distant near-maximisers": `ass:identeps` at the truth (`hkl`); one-step: a pilot
  `O_P(1)` and an admissible `Î`.

Clause-by-clause self-check (`part2_paper_F`):
* (a)(i) every design: `I_{n,jj} ≤ CJ^ε_{n,j}` (order `N_n^{d-2γ_j}`, `N_n^d` for the leading term); boundary order
  `I_{n,JJ} ≤ (κ_J d/(2β) + ε)log Kₙ`; noise `I_{n,εε} = Kₙ/(2σ⁴){1+o(1)}`; **MSE** `lim_M liminf_n log Kₙ ·
  sup_{|t|≤M/√log Kₙ} E(θ̂ − θ_J)² ≥ 1/(κ_J d/(2β))` on every design, every measurable estimator (`noisy_mse_boundary_model`).
* (a)(ii) every design: `noisy_part2_a_ii` (noise learned as if observed; decoupling from every jet term whose
  information is as large as the model allows).
* (a)(iii) designs without large gaps: `I_{n,jj} ≥ cJ^ε_{n,j}` (`noisy_hinfo`) and, with every other jet coordinate and
  `σ_ε²` estimated, `I^eff_{n,j} ≥ cJ^ε_{n,j}` (`noisy_effInfo_lower`), `≥ c log Kₙ` at the boundary order
  (`noisy_effInfo_boundary_log`). NOT covered: the sharp boundary constant on
  the wider class of designs (`ass:design`) with the other coordinates estimated.
* (b) designs without large gaps: minimax bound at every `η ∈ H'` (`noisy_lamMinimax_eta_paper`), one-step at every
  `η ∈ H'` (`noisy_onestep_eta_paper'`), ML with the nuisance fixed at `η ∈ H'` (`noisy_mle_fixed_eta_paper''`),
  ML jointly maximised over `Θ × H` under `P_{ϑ₀,η}`, `η ∈ H` (`noisy_mle_joint_eta_paper`).
* (c) NOT covered (smoothness as a coordinate; Matérn family in every dimension).

No witness family satisfying `NlNondegAt` is constructed here.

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

/-- **`ass:nlnondeg` at `(ϑ₀,η)` and "`log f` varies slowly"**: `log f_{θ₀,η}` slowly varying, the scores
`s_b = ∂_{θ_b}ℓ` differentiable with `|∇s_b| ≤ C_g w_{γ_b+1}`, `∫_{1≤|ω|≤K'}s_b² ≥ c∫_{1≤|ω|≤K'}w_{γ_b}²`, and the Gram
eigenvalue bound `λ∑v_b²∫s_b² ≤ ∫(∑v_bs_b)²` on the annuli. -/
def NlNondegAt (η : P2Vec r) : Prop :=
  SlowVar (fun ω : E => Real.exp (P.ℓ P.θ0 η ω)) ∧
  (∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1)) ∧
  (∃ Cg : ℝ, ∀ b (ω : E), ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω) ∧
  (∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
    ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2) ∧
  (∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
    lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2 ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 η ω (Pi.single b 1)) ^ 2)

/-- **Designs without large gaps** in `D`: `D°` nonempty, distinct locations in `D`, fill distance `≤ C_hKₙ^{-1/d}`. -/
def QuasiUnif (D : Set E) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) : Prop :=
  (interior D).Nonempty ∧ (∀ n, Function.Injective (x n)) ∧ (∀ n j, x n j ∈ D) ∧
  ∃ Ch : ℝ, ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))

set_option maxHeartbeats 2000000 in
/-- **`thm:part2` on the concrete noisy model: clauses (a)(i), (a)(ii), (a)(iii) (orders, and efficient information
with the other coordinates and `σ_ε²` estimated) and (b)**, from the paper's assumptions (see the module docstring
for the matching). Every clause carries its own design class. -/
theorem part2_paper_F {σ0sq : ℝ} (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt P.η0)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) :
    -- (a)(i), every design: the jet terms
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
            (fun n ω => (S n ω).1) η)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hslow, hdiff, hgrad, hbl, hgr⟩ := hnd
  refine ⟨fun K x hxD hK => P.rawInfo_jet_le K x σ0sq hσ hD hxD hK,
    fun J hγJ A hA hlim => ⟨fun K x hxD => P.noisy_info_JJ_upper K x σ0sq hσ J hA.le hlim hslow hD hvol hxD,
      fun K hK x hxD Δ hΔ θhat hT c hc =>
        P.noisy_mse_boundary_model hσ J hU hγJ hA hlim hslow hD hvol K hK x hxD Δ hΔ hT hc⟩,
    fun K x hxD hK => P.noisy_part2_a_ii K x σ0sq hσ hd hD hxD hK hγd,
    fun K x hQ hK => ?_, fun K x hQ hK => ?_⟩
  · obtain ⟨hDi, hx, hxD, Ch, hfill⟩ := hQ
    exact ⟨P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill,
      P.noisy_effInfo_lower K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hD hxD hDi hx hK hfill,
      P.noisy_effInfo_boundary_log K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hD hxD hDi hx hK hfill⟩
  · obtain ⟨hDi, hx, hxD, Ch, hfill⟩ := hQ
    refine ⟨P.noisy_lamMinimax_eta_paper K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD,
      fun η hη hndη hD2c T hT Ihat hadm => ?_, fun η hη hndη Θ hΘ hΘU hkl S hS => ?_,
      fun hJ H hHc hHv hH η hηH hndη Θ hΘ hΘU hkl S hS => ?_⟩
    · obtain ⟨hslowη, hdiffη, hgradη, hblη, hgrη⟩ := hndη
      exact P.noisy_onestep_eta_paper' K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD hη
        hslowη hdiffη hgradη hblη hgrη hD2c hT hadm
    · obtain ⟨hslowη, hdiffη, hgradη, hblη, hgrη⟩ := hndη
      exact P.noisy_mle_fixed_eta_paper'' K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD hη
        hslowη hdiffη hgradη hblη hgrη hΘ hΘU hkl hS
    · obtain ⟨hslowη, hdiffη, hgradη, hblη, hgrη⟩ := hndη
      exact P.noisy_mle_joint_eta_paper K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD hΘ hΘU
        hJ hHc hHv hH hηH hslowη hdiffη hgradη hblη hgrη hkl hS

end MLEJets.Bridge.P1ScoreFamily
