import MLEJets.Bridge.NoisyStabEta_52f
import MLEJets.Bridge.P1L2Lik

/-!
# the one-step estimator with the nuisance held at `η* ≠ η₀`, noisy data (`thm:lk-main`(b))

`thm:lk-main`(b): "Let the hypotheses of (c) hold at `η*`, … `ϑ̂ = ϑ̃ + Î⁻¹∇_ϑℓₙ(ϑ̃,η*)` … Then
`Δ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}`". The existing noisy one-step theorems hold the nuisance at the
truth of the data (`noisy_onestep_eta0`, `noisy_onestep_eta`). Here the nuisance is held at any `η* ∈ H'` while the
data come from the truth `(ϑ₀,η₀)` (what `thm:semipar`(c) uses, with `η* = (η*,0)` of the augmented family):

* `noisy_nuisCondEigen_52f`: `NuisCondEigen` (the conditions of `thm:lk-main`(c) at `η`) for the noisy bridge at every
  `η ∈ H'`, from `P1PaperHyp0L2`/`P1PaperHypNuisL2` (`nuisCondEigen_of_repMatL2`) with `RepMatConcl` from
  `noisy_hypCM_eta` and (B) at `η` from the re-based family.
* **`noisy_onestep_star_52f`**: the one-step estimator `T + Î⁻¹scₙ(T,η*)` expands as `Γₙ⁻¹Zₙ + o_P(1)` under the
  truth and attains the bound there (`onestep_of_l2RepAt` with the representation of the family re-based at `η*`).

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
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `Reg` of the noisy representation (from `l2Rep_Reg`). -/
lemma noisyRepM_reg : (P.noisyRepM K x Δ hΔ σ0sq hσ).Reg := by
  have hdm : ∀ n a, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).dF n (P.noisyCov K x Δ hΔ σ0sq hσ).η0 a) :=
    fun n a => by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  have hFm : ∀ n u, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).F n u (P.noisyCov K x Δ hΔ σ0sq hσ).η0) :=
    fun n u => Real.measurable_exp.comp (P.meas _ _)
  exact P2CovData.l2Rep_Reg (P.noisyBase K x Δ hΔ σ0sq hσ)
    (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) _
    (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      show |P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)| ≤ _
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)

/-- The whitened derivative matrices at `η ∈ H'` are the representation's `B_a(η)`. -/
lemma noisy_repB_52f {e : P2Vec r} (he : e ∈ P.H') (n : ℕ) (a : Fin (q + 1)) :
    ((P.noisyBase K x Δ hΔ σ0sq hσ).W n)⁻¹ * (P.noisyCov K x Δ hΔ σ0sq hσ).covData.dSig n e a *
      (((P.noisyBase K x Δ hΔ σ0sq hσ).W n)⁻¹)ᵀ = (P.noisyRepM K x Δ hΔ σ0sq hσ).Beta n a e := by
  have e1 : (P.noisyRepM K x Δ hΔ σ0sq hσ).Beta n a e = l2Mat (noisyMeasN volume ((P.noisyCov K x Δ hΔ σ0sq hσ).K n))
      (noisyBasisN (P.noisyBase K x Δ hΔ σ0sq hσ).f0 ((P.noisyCov K x Δ hΔ σ0sq hσ).x n)
        ((P.noisyBase K x Δ hΔ σ0sq hσ).W n)⁻¹ (P.noisyCov K x Δ hΔ σ0sq hσ).σ0sq)
      (P2CovData.dSymbη (P.noisyBase K x Δ hΔ σ0sq hσ) e n a) := by
    simp only [L2Rep.Beta]
    congr 1
    funext z
    exact P.noisy_Dr0_eta K x Δ hΔ σ0sq hσ e n a z
  rw [e1]
  exact P2CovData.l2Rep_repD_int_eta _ e n a (P.noisyDF_meas_int_eta Δ hΔ σ0sq hσ he n a).1
    (P.noisyDF_meas_int_eta Δ hΔ σ0sq hσ he n a).2

include hσ in
/-- **`NuisCondEigen` (the conditions of `thm:lk-main`(c) at `η`) for the noisy bridge at every `η ∈ H'`**, under
(V3), `U ∈ 𝓝ϑ₀` and locations in a bounded set. -/
theorem noisy_nuisCondEigen_52f [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) {η : P2Vec r} (hη : η ∈ P.H') :
    NuisCondEigen (P.noisyCov K x Δ hΔ σ0sq hσ).covData η := by
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set Bs := P.noisyBase K x Δ hΔ σ0sq hσ
  set R := P.noisyRepM K x Δ hΔ σ0sq hσ
  set P' := P.rebase hη
  set C' := P'.noisyCov K x Δ hΔ σ0sq hσ
  set Bs' := P'.noisyBase K x Δ hΔ σ0sq hσ
  set R' := P'.noisyRepM K x Δ hΔ σ0sq hσ
  obtain ⟨C₀, hH⟩ := P.noisy_hypCM_eta K x Δ hΔ σ0sq hσ hU hd hD hxD hK hΔ0 hnJ hnE
  have hHη := hH η hη
  have hRM := R.repMatConcl (H := {η}) hHη.1 hHη.2.1 (fun e he => by rw [Set.mem_singleton_iff.1 he]; exact hHη)
  have hW := P2CovData.l2Rep_whitens C Bs (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
    (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z))
  have hW' := P2CovData.l2Rep_whitens C' Bs' (P'.noisyDr Δ σ0sq) (P'.noisyD2r Δ σ0sq)
    (fun n a z => P'.nCs * (Δ n a * P'.noisyEnv σ0sq n a z))
  -- (B) at `η`: the representation of the re-based family
  have hL' : R'.LocalM := P'.noisyRepM_localM K x Δ hΔ σ0sq hσ
    (P'.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hR' : R'.Reg := P'.noisyRepM_reg K x Δ hΔ σ0sq hσ
  have hRM' : RepMatConcl R'.E R'.D R'.Eeta R'.Beta (∅ : Set (P2Vec r)) :=
    R'.repMatConcl (w := fun _ => 0) (C₀ := 0) (d := 0) hL' hR' (fun e he => absurd he (Set.notMem_empty e))
  have h0 : P1PaperHyp0L2 C.covData Bs.W R.E R.D R.Eeta R.Beta {η} :=
    ⟨fun n => ⟨Bs.unit n, Bs.eq n⟩, fun n u => (hW n).2.2 u C.η0,
      Eventually.of_forall fun n a => P.noisy_repB_52f K x Δ hΔ σ0sq hσ P.η0_mem n a, hRM⟩
  have hn : P1PaperHypNuisL2 C.covData Bs.W R.Eeta R.Beta {η} η := by
    refine ⟨Set.mem_singleton η, fun n => ?_, Eventually.of_forall fun n a =>
      P.noisy_repB_52f K x Δ hΔ σ0sq hσ hη n a, R'.E, R'.D, Bs'.W, R'.Eeta, R'.Beta,
      fun n => ⟨Bs'.unit n, Bs'.eq n⟩, fun n u => (hW' n).2.2 u η, Eventually.of_forall fun n a => ?_, hRM'⟩
    · have h := (hW n).2.2 0 η
      simp only [WithLp.toLp_zero] at h
      exact h
    · have h := P'.noisy_repB_52f K x Δ hΔ σ0sq hσ P'.η0_mem n a
      rw [P.covData_rebase_dSig K x Δ hΔ σ0sq hσ hη] at h
      exact h
  exact nuisCondEigen_of_repMatL2 h0 hn

include hσ in
/-- **The one-step estimator with the nuisance held at `η* ∈ H'`, data from the truth** (`thm:lk-main`(b) with (c5)):
with the norming `Δ` satisfying (V3), `U ∈ 𝓝ϑ₀`, locations in a bounded set, `θ ↦ ∂²log f_{θ,η*}` continuous on `U`
(`ass:score`(a): `log f` is `C²`), `Γₙ(η₀)` with eigenvalues bounded above and below (field (F4)), a pilot
`T = Δ⁻¹(ϑ̃ - ϑ₀) = O_P(1)` under the truth and an admissible `Î` (`Î - Iₙ(T,η*) → 0` in probability): the one-step
estimator `T + Î⁻¹scₙ(T,η*)` expands as `Γₙ⁻¹Zₙ + o_P(1)` under the truth and attains the bound there. -/
theorem noisy_onestep_star_52f [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) {ηs : P2Vec r} (hηs : ηs ∈ P.H')
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : BddP (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper P.η0) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hadm : ∀ i j, ConvP (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper P.η0)
      (fun n ω => Ihat n ω i j - (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.I n (T n ω) ηs i j)) :
    ExpandsUnder (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
        (oneStepEst (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.sc Ihat T ηs) P.η0 P.η0 ∧
      AttainsAt (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
        (oneStepEst (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.sc Ihat T ηs) P.η0 := by
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set X := C.covData.toExper
  set P' := P.rebase hηs
  set C' := P'.noisyCov K x Δ hΔ σ0sq hσ
  set Bs' := P'.noisyBase K x Δ hΔ σ0sq hσ
  set R' := P'.noisyRep K x Δ hΔ σ0sq hσ
  have hX : IsCovExper X C.covData := C.covData.isCovExper_toExper
  have h0 : GaussCond0 C.covData := C.gaussCond0_covData (P2Atoms.triv (q + 1) r K)
    (P.noisy_gaussCond0 K x Δ hΔ σ0sq hσ (P2Atoms.triv (q + 1) r K) hU hD hxD hK hΔ0 hnJ hnE)
  have hη0 : NuisCondEigen C.covData C.covData.η₀ := nuisCondEigen_base C.covData h0.lan h0.hnorm
  have hηs' : NuisCondEigen C.covData ηs := P.noisy_nuisCondEigen_52f K x Δ hΔ σ0sq hσ hU hd hD hxD hK hΔ0 hnJ hnE hηs
  have hW : R'.WhitensAt C.covData.Sig Bs'.W :=
    L2Rep.whitensAt_of_whitensCov (C'.l2Rep_whitens Bs' (P'.noisyDr Δ σ0sq) (P'.noisyD2r Δ σ0sq) _)
  have hL : R'.LocalM := P'.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE
  have hR : R'.Reg := P'.noisyRepM_reg K x Δ hΔ σ0sq hσ
  have hC2 := P'.noisy_D2r_continuousOn K x Δ hΔ σ0sq hσ hU hΔ0 hD2c
  have hH : ∀ η, HypC X (trivRep (q + 1) (P2Vec r) d) η := hypC_trivRep hEig
  exact onestep_of_l2RepAt (R := R') hX C.covData_isDeriv hW hL hR hC2 h0 hη0 hηs' _ (hH _) (hH _) hT hadm hη0 (hH _)

end P1ScoreFamily

end

end MLEJets.Bridge
