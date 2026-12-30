import MLEJets.Bridge.NoisyOneStepStar_52f
import MLEJets.Bridge.SemiparNoisyII_52f

/-!
# `thm:semipar`(c), one-step clause, measurement-error branches (ii) and (iii)

`thm:semipar`(c): "… the one-step estimator … behave[s] as if the working family were correct"; proof: "For the
one-step estimator, Theorem thm:lk-main(b) applies with the nuisance held at `(η*,0)`." Here, for the augmented family
`PA = P.augN A hs`, the one-step estimator built from the WORKING score at `η*` (the augmented score at `ι(η*,0)`, the
slice `t = 0`) and a pilot `O_P(1)` under `P⋆` is measurable, expands as `Γₙ⁻¹Zₙ⋆ + o_P(1)` under `P⋆` and attains the
bound (`noisy_onestep_star_52f` applied to `PA`).

* `semipar_noisy_onestep_52f`: from `ass:infoeps` of the `h*`-model at the truth (`hjetA`);
* **`semipar_noisy_onestep_ii_52f`**: branch (ii), `ass:infoeps` of the working family at its truth (`InfoEpsJet`);
* **`semipar_noisy_onestep_iii_52f`**: branch (iii), designs without large gaps and `ass:nlnondeg` at the truth.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

include hσ in
/-- **`thm:semipar`(c), one-step clause, measurement error**, from `ass:infoeps` of the `h*`-model at the truth
(`hjetA`): `η* ∈ H'`, `θ ↦ ∂²log f_{θ,η*}` continuous on `U` (`hD2c`), a measurable pilot `T = O_P(1)` under `P⋆`, a
measurable admissible `Î` (`Î - Iₙ(T, ι(η*,0)) → 0` under `P⋆`). -/
theorem semipar_noisy_onestep_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjetA : (P.augN A hs).JetInfoLower K x σ0sq)
    {ηs : P2Vec r} (hηs : ηs ∈ P.H') (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : BddP (Pb ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq)
      σ0sq hσ).covData.toExper (P.augN A hs).η0) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hIm : ∀ n i j, Measurable fun ω => Ihat n ω i j)
    (hadm : ∀ i j, ConvP (Pb ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
        ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper (P.augN A hs).η0)
      (fun n ω => Ihat n ω i j - ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
        ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.I n (T n ω) (A.ι (ηs, 0)) i j)) :
    let X := ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).covData.toExper
    (∀ n, Measurable (oneStepEst X.sc Ihat T (A.ι (ηs, 0)) n)) ∧
      ExpandsUnder X (oneStepEst X.sc Ihat T (A.ι (ηs, 0))) (P.augN A hs).η0 (P.augN A hs).η0 ∧
      AttainsAt X (oneStepEst X.sc Ihat T (A.ι (ηs, 0))) (P.augN A hs).η0 := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hsl : A.ι (ηs, 0) ∈ (P.augN A hs).H' := by
    have := hs.δ_pos
    refine ⟨by rw [A.π₁_ι]; exact hηs, ?_⟩
    rw [A.π₂_ι]; exact ⟨by linarith, by linarith⟩
  obtain ⟨hΔ0, hnJ, hnE⟩ := (P.augN A hs).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r' K) hD hxD hK hγd
    ((P.augN A hs).hinfo_of_jetInfoLower K x σ0sq hjetA)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  have hEig := (P.augN A hs).noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjetA hD hxD (P.augN A hs).η0_mem hjetA
  have hD2c' : ∀ a ω, ContinuousOn (fun θ => (P.augN A hs).D2ℓ a θ (A.ι (ηs, 0)) ω) (P.augN A hs).U :=
    fun a ω => by
      show ContinuousOn (fun θ => P.D2ℓ a θ (A.π₁ (A.ι (ηs, 0))) ω) P.U
      rw [A.π₁_ι]; exact hD2c a ω
  refine ⟨(P.augN A hs).noisy_measurable_oneStepEst K x _ _ σ0sq hσ hTm hIm, ?_⟩
  exact (P.augN A hs).noisy_onestep_star_52f K x _ ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ hU hd hD hxD hK1 hΔ0
    hnJ hnE hsl hD2c' hEig hT hadm

include hσ in
/-- **`thm:semipar`(c), one-step clause, branch (ii)** (`ass:infoeps` of the working family at its truth). -/
theorem semipar_noisy_onestep_ii_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    {ηs : P2Vec r} (hηs : ηs ∈ P.H') (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : BddP (Pb ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq)
      σ0sq hσ).covData.toExper (P.augN A hs).η0) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hIm : ∀ n i j, Measurable fun ω => Ihat n ω i j)
    (hadm : ∀ i j, ConvP (Pb ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
        ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper (P.augN A hs).η0)
      (fun n ω => Ihat n ω i j - ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
        ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.I n (T n ω) (A.ι (ηs, 0)) i j)) :
    let X := ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).covData.toExper
    (∀ n, Measurable (oneStepEst X.sc Ihat T (A.ι (ηs, 0)) n)) ∧
      ExpandsUnder X (oneStepEst X.sc Ihat T (A.ι (ηs, 0))) (P.augN A hs).η0 (P.augN A hs).η0 ∧
      AttainsAt X (oneStepEst X.sc Ihat T (A.ι (ηs, 0))) (P.augN A hs).η0 :=
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  P.semipar_noisy_onestep_52f K x σ0sq hσ A hs hU hd hγd hK hD hxD
    (P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK (P.jetInfoLower_of_infoEpsJet hK hγd hjet))
    hηs hD2c hTm hT hIm hadm

include hσ in
/-- **`thm:semipar`(c), one-step clause, branch (iii)** (designs without large gaps, `ass:nlnondeg` at the truth). -/
theorem semipar_noisy_onestep_iii_52f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    {ηs : P2Vec r} (hηs : ηs ∈ P.H') (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ} (hTm : ∀ n, Measurable (T n))
    (hT : BddP (Pb ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq)
      σ0sq hσ).covData.toExper (P.augN A hs).η0) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hIm : ∀ n i j, Measurable fun ω => Ihat n ω i j)
    (hadm : ∀ i j, ConvP (Pb ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
        ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper (P.augN A hs).η0)
      (fun n ω => Ihat n ω i j - ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
        ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.I n (T n ω) (A.ι (ηs, 0)) i j)) :
    let X := ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
      hσ).covData.toExper
    (∀ n, Measurable (oneStepEst X.sc Ihat T (A.ι (ηs, 0)) n)) ∧
      ExpandsUnder X (oneStepEst X.sc Ihat T (A.ι (ηs, 0))) (P.augN A hs).η0 (P.augN A hs).η0 ∧
      AttainsAt X (oneStepEst X.sc Ihat T (A.ι (ηs, 0))) (P.augN A hs).η0 :=
  P.semipar_noisy_onestep_52f K x σ0sq hσ A hs hU hd hγd hK hD hQ.1
    (P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK) hηs hD2c hTm hT hIm hadm

end P1ScoreFamily

end

end MLEJets.Bridge
