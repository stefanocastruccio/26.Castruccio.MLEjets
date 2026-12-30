import MLEJets.Bridge.NoisyRemlS_52b
import MLEJets.Bridge.P2NoisyMleEta

/-!
# `thm:part2`(b), maximum likelihood with measurement error on `noisyUκ` (generic norming)

Copies of `noisy_mle_fixed` (nuisance fixed at the truth) and of the joint chain (`noisy_mle_joint`) with the
parameter sets inside `noisyUκ κ` (noise radius `κ ≥ 0` arbitrary) instead of `noisyU = noisyUκ σ₀²`, through the
scaled representation `noisyRepS κ` (`MLEJets.Bridge.NoisyScaleS_52b`). Both are re-runs of the generic
`mle_conv_of_l2`.

* `noisy_mle_fixed_κ`: nuisance fixed at `η₀`; (F5) is discharged (`noisyRepM_hF5`), so there is no `h5` hypothesis.
* `noisy_mle_sub_κ`: the nuisance ranges over ANY `H₁ ⊆ H` (`H ⊆ H'` compact convex, `η₀ ∈ H`): `H₁ = {η*}` is the
  nuisance fixed at a (possibly wrong) `η* ∈ H`, `H₁ = H` the joint maximiser. `ass:identeps` is asked at `η₀` only
  (extended to `H` by `klM_lower_of_l2`); contiguity of `P_{ϑ₀,η₁}` from `mutContig_of_l2_specOn`.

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
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (κ : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`thm:part2`(b), maximum likelihood with the nuisance fixed at the truth, parameter sets inside `noisyUκ κ`**:
as `noisy_mle_fixed`, with `noisyU` replaced by `noisyUκ κ` for any `κ ≥ 0` and (F5) discharged. -/
theorem noisy_mle_fixed_κ [Nontrivial E] (hκ : 0 ≤ κ) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyUκ Δ κ n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper P.η0) U {P.η0} S) :
    let X := (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖(S n ω).1 - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) := by
  intro X
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set R := P.noisyRepS K x Δ hΔ σ0sq hσ κ
  show ConvP (Pb C.covData.toExper P.η0) _
  have hL := P.noisyRepS_localM K x Δ hΔ σ0sq hσ κ hκ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyUκ Δ κ n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hη₀ : ({P.η0} : Set (P2Vec r)) ⊆ P.H' := singleton_subset_iff.2 P.η0_mem
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  replace h5 : R.HF5 C₀ d := h5
  exact mle_conv_of_l2 (Xp := C.covData.toExper) (C := C.covData) C.covData.isCovExper_toExper (R := R)
    (P.noisyRepS_whitens K x Δ hΔ σ0sq hσ κ) rfl C.covData_isDeriv hL.1 (P.noisyUκ_convex Δ κ) hball hUball
    hhull (convex_singleton _) isCompact_singleton rfl subset_rfl (P.cκ_pos σ0sq κ)
    (P.noisyRepS_specOn K x Δ hΔ σ0sq hσ κ hκ hη₀)
    hL.2.1 h5 (R.hW_zero) (P.noisyRepS_regEnv K x Δ hΔ σ0sq hσ κ) (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hη₀)
    (R.hN1on_singleton _ _) (P.noisyRepS_hE K x Δ hΔ σ0sq hσ κ hκ hη₀) (P.noisyRepS_hC1on K x Δ hΔ σ0sq hσ κ hκ)
    (R.hNmixOn_singleton _ _) (P.noisyRepS_regDer K x Δ hΔ σ0sq hσ κ)
    (by
      obtain ⟨c, C', hc, hev⟩ := hkl
      exact ⟨c, C', hc, hev.mono fun n hn u hu η hη => by rw [mem_singleton_iff.1 hη]; exact hn u hu⟩)
    hEig (mem_singleton _) (fun _ h => h) hS

/-- **`thm:part2`(b), maximum likelihood with the nuisance ranging over any `H₁ ⊆ H`, parameter sets inside
`noisyUκ κ`**, data from the truth `P_{ϑ₀,η₀}`: `H ⊆ H'` compact convex with `η₀ ∈ H`, `ass:score`(a) (`JointC2`),
`ass:identeps` at `η₀` only. `H₁ = {η*}` (`η* ∈ H`) is the nuisance fixed at a possibly wrong value, `H₁ = H` the joint
maximiser. Every maximiser selection over `Uₙ × H₁` satisfies `Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ⁻¹Zₙ + o_P(1)`. -/
theorem noisy_mle_sub_κ [Nontrivial E] (hκ : 0 ≤ κ) {H H₁ : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hH₁ : H₁ ⊆ H) {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyUκ Δ κ n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper P.η0) U H₁ S) :
    let X := (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
    ConvP (Pb X P.η0) (fun n ω => ‖(S n ω).1 - (X.Γ n P.η0)⁻¹ *ᵥ X.Z n P.η0 ω‖) := by
  intro X
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set R := P.noisyRepS K x Δ hΔ σ0sq hσ κ
  show ConvP (Pb C.covData.toExper P.η0) _
  have hL := P.noisyRepS_localM K x Δ hΔ σ0sq hσ κ hκ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyUκ Δ κ n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hUsub : ∀ᶠ n in atTop, U n ⊆ P.noisyUκ Δ κ n := hhull.mono fun n hn => (subset_cubeHull _).trans hn
  have hc₁ : 0 < P.cκ σ0sq κ := P.cκ_pos σ0sq κ
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  replace h5 : R.HF5 C₀ d := h5
  have hWf := P.noisyRepS_whitens K x Δ hΔ σ0sq hσ κ
  have hspecF := P.noisyRepS_specOn K x Δ hΔ σ0sq hσ κ hκ hH
  obtain ⟨Dh, hDh⟩ := (hHc.isBounded.sub (Bornology.isBounded_singleton (x := P.η0))).subset_closedBall 0
  have hDη : ∀ e ∈ H, ‖e - R.η₀‖ ≤ Dh := fun e he => by
    have h1 := hDh (Set.sub_mem_sub he (Set.mem_singleton P.η0))
    show ‖e - P.η0‖ ≤ Dh
    simpa using h1
  have hklH := klM_lower_of_l2 hWf rfl hUsub hHv hη₀ hDη hc₁ hspecF hkl h5 (P.noisyRepS_hW K x Δ hΔ σ0sq hσ κ hd)
    (P.noisyRepS_regEnvN K x Δ hΔ σ0sq hσ κ) (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH)
    (P.noisyRepS_hN1on K x Δ hΔ σ0sq hσ κ hH)
  have h0𝒰 : ∀ᶠ n in atTop, (0 : Fin (q + 1) → ℝ) ∈ P.noisyUκ Δ κ n :=
    (hball 0).mono fun n hn => hn (mem_closedBall_self le_rfl)
  have hmc := mutContig_of_l2_specOn (CovData.isCovExper_toExper _) hWf rfl h0𝒰 hHv hη₀ hDη hc₁ hspecF h5
    (P.noisyRepS_hW K x Δ hΔ σ0sq hσ κ hd) (P.noisyRepS_regEnvN K x Δ hΔ σ0sq hσ κ)
    (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH) (P.noisyRepS_hN1on K x Δ hΔ σ0sq hσ κ hH) (hH₁ hη₁)
  exact mle_conv_of_l2 (Xp := C.covData.toExper) (C := C.covData) C.covData.isCovExper_toExper (R := R)
    hWf rfl C.covData_isDeriv hL.1 (P.noisyUκ_convex Δ κ) hball hUball
    hhull hHv hHc hη₀ hH₁ hc₁ hspecF
    hL.2.1 h5 (P.noisyRepS_hW K x Δ hΔ σ0sq hσ κ hd) (P.noisyRepS_regEnvN K x Δ hΔ σ0sq hσ κ)
    (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH) (P.noisyRepS_hN1on K x Δ hΔ σ0sq hσ κ hH)
    (P.noisyRepS_hE K x Δ hΔ σ0sq hσ κ hκ hH) (P.noisyRepS_hC1on_H K x Δ hΔ σ0sq hσ κ hκ hJ hH)
    (P.noisyRepS_hNmixOn K x Δ hΔ σ0sq hσ κ hκ hJ hH) (P.noisyRepS_regDer_H K x Δ hΔ σ0sq hσ κ hH)
    hklH hEig hη₁ (fun A hA => hmc.2 A hA) hS

end P1ScoreFamily

end

end MLEJets.Bridge
