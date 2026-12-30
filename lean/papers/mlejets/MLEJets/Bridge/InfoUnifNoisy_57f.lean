import MLEJets.Bridge.NoisyOneStepStar_52f

/-!
# the information near `ϑ₀` is uniformly close to `Γ_n`, measurement error, smoothness known (log chart of the noise variance)

**`noisy_infoUnif_star_57f`**: a step of the proof of `noisy_onestep_star_52f`, stated on its own, with `Γ_n(η) - Γ_n → 0`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.Skeleton.LK ProbabilityTheory

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem noisy_infoUnif_star_57f [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0) :
    (∀ η ∈ P.H', ∀ i j, Tendsto (fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n η i j -
      (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0 i j) atTop (𝓝 0)) ∧
    ∀ ηs ∈ P.H', (∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U) →
      (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.InfoUnif ηs := by
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set X := C.covData.toExper
  have hX : IsCovExper X C.covData := C.covData.isCovExper_toExper
  have h0 : GaussCond0 C.covData := C.gaussCond0_covData (P2Atoms.triv (q + 1) r K)
    (P.noisy_gaussCond0 K x Δ hΔ σ0sq hσ (P2Atoms.triv (q + 1) r K) hU hD hxD hK hΔ0 hnJ hnE)
  have hH : ∀ η, HypC X (trivRep (q + 1) (P2Vec r) d) η := hypC_trivRep hEig
  have hc1 : ∀ η ∈ P.H', ∀ i j, Tendsto (fun n => C.covData.info n η i j - C.covData.info n P.η0 i j) atTop (𝓝 0) := fun η hη =>
    c1_of_cov_eigen hX h0 (P.noisy_nuisCondEigen_52f K x Δ hΔ σ0sq hσ hU hd hD hxD hK hΔ0 hnJ hnE hη) _ (hH η)
  refine ⟨hc1, fun ηs hηs hD2c => ?_⟩
  set P' := P.rebase hηs
  set C' := P'.noisyCov K x Δ hΔ σ0sq hσ
  set Bs' := P'.noisyBase K x Δ hΔ σ0sq hσ
  set R' := P'.noisyRep K x Δ hΔ σ0sq hσ
  have hW : R'.WhitensAt C.covData.Sig Bs'.W :=
    L2Rep.whitensAt_of_whitensCov (C'.l2Rep_whitens Bs' (P'.noisyDr Δ σ0sq) (P'.noisyD2r Δ σ0sq) _)
  have hL : R'.LocalM := P'.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE
  have hR : R'.Reg := P'.noisyRepM_reg K x Δ hΔ σ0sq hσ
  intro T ε hε
  filter_upwards [L2Rep.infoField_unif C.covData_isDeriv hW hL hR (hc1 ηs hηs) T ε hε] with n hn u hu i j
  exact hn u hu i j

end P1ScoreFamily

end MLEJets.Bridge
