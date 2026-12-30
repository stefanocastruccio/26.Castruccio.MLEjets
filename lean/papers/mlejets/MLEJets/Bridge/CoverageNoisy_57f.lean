import MLEJets.Bridge.CoverageExper_57f
import MLEJets.Bridge.InfoUnifNoisy_57f
import MLEJets.Bridge.ThmPart2Lin_55i

/-!
# standard errors and coverage with measurement error, smoothness known (`thm:part2`(b), `thm:efficiency`(b))

**`P1ScoreFamily.part2_b_secov_57f`**: hypotheses of `part2_b_onestep_lin_55i`, every efficient estimator.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## (iii) Measurement error, smoothness known -/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.Skeleton.LK ProbabilityTheory

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Δw" => P1ScoreFamily.natΔ P K x σ0sq
local notation "Cw" => P1ScoreFamily.noisyCov P K x (P1ScoreFamily.natΔ P K x σ0sq)
  (P1ScoreFamily.natΔ_pos P K x σ0sq) σ0sq hσ

/-- `sup_{|v|≤T}|Δ_nI_n(v,η*)Δ_n - Γ_n| → 0`, noisy data, noise variance linear, smoothness known; and `Γ_n(η) - Γ_n → 0`. -/
theorem infoUnif_noisy_57f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq) :
    EigBdd (fun n => (Cw).covData.info n P.η0) ∧
    (∀ η ∈ P.H', ∀ i j, Tendsto (fun n => (Cw).covData.info n η i j - (Cw).covData.info n P.η0 i j) atTop (𝓝 0)) ∧
    ∀ ηs ∈ P.H', (∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U) → (Cw).linExper_55i.InfoUnif ηs := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hj := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hj)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  have hjη := P.jetInfoLower_rebase_52f K x σ0sq hσ hU hd hγd hD hxD hK hj P.η0_mem
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hj hD hxD P.η0_mem hjη
  obtain ⟨h1, h2⟩ := P.noisy_infoUnif_star_57f K x (Δw) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hd hD hxD hK1 hΔ0 hnJ hnE hEig
  exact ⟨hEig, h1, fun ηs hηs hD2c => infoUnif_lin_57f (Cw) (h2 ηs hηs hD2c) hEig (hΔ0 _)⟩

/-- **Setting (iii)** (`thm:part2`(b)): hypotheses of `part2_b_onestep_lin_55i`. For every estimator efficient under `P_{ϑ₀,η}` (`EffK_55i`:
the one-step and the maximum likelihood estimators), standard errors from the information about `(ϑ,σ_ε²)` at the estimate, nuisance at any
`η* ∈ H'`: `SECov_57f` for the experiment in the paper's coordinate; in particular the coverage of `Δ_{n,a}T_{n,a}` with the standard error
in the original scale. -/
theorem part2_b_secov_57f (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq) {η : P2Vec r} (hη : η ∈ P.H')
    {ηs : P2Vec r} (hηs : ηs ∈ P.H') (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {T : ∀ n, EuclideanSpace ℝ (Fin ((Cw).K n)) → Fin (q + 1) → ℝ} (hT : P.EffK_55i K x σ0sq hσ T η) (hTm : ∀ n, Measurable (T n)) :
    SECov_57f (Cw).linExper_55i T ηs η ∧
    ∀ (a : Fin (q + 1)) (z : ℝ), Tendsto (fun n => Pb (Cw).linExper_55i η n {ω | |(Δw) n a * T n ω a| ≤
      z * Real.sqrt (((diagonal ((Δw) n))⁻¹ᵀ * (Cw).linExper_55i.I n (T n ω) ηs * (diagonal ((Δw) n))⁻¹)⁻¹ a a)}) atTop
      (𝓝 (gaussianReal 0 1 (Icc (-z) z))) := by
  obtain ⟨hE, hc1, hI⟩ := P.infoUnif_noisy_57f K x σ0sq hσ hU hd hγd hK hD hxD hjet
  have hb : ∀ n, Pb (Cw).linExper_55i η n = Pb (Cw).covData.toExper η n := fun n => by
    show (Cw).covData.toExper.P n (P1ScoreFamily.noisyLinG (Cw).Δ (Cw).σ0sq n 0) η = (Cw).covData.toExper.P n 0 η
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [P1ScoreFamily.noisyLinG]
  have hP0' : ∀ n, IsProbabilityMeasure (Pb (Cw).covData.toExper η n) := fun n =>
    (Cw).covData.isCovExper_toExper.isProbabilityMeasure_all n 0 η
  have hP0 : ∀ n, IsProbabilityMeasure (Pb (Cw).linExper_55i η n) := fun n => by rw [hb]; exact hP0' n
  have h := secov_of_57f (X := (Cw).linExper_55i) (η := η) (ηs := ηs)
    (fun n => (CovData.info_posSemidef (Cw).covData n (Cw).covData.η₀).isHermitian) hE (hc1 η hη) (hI ηs hηs hD2c) (T := T)
    fun φ Γ hφ hΓ hpd => by
      have h1 := hT.2.2 hTm φ Γ hφ hΓ
      refine ⟨fun k => (hTm (φ k)).aemeasurable.congr (by rfl) |> fun h => (WithLp.measurable_toLp 2 _).comp_aemeasurable h, h1.aemeasurable_limit, ?_⟩
      have h2 := h1.tendsto
      simpa only [hb] using h2
  refine ⟨h, fun a z => (h.coord (fun n => diagonal ((Δw) n)) (Eventually.of_forall fun n => ?_) a z).congr fun n => ?_⟩
  · rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun a _ => (P.natΔ_pos K x σ0sq n a).ne'
  · congr 1; ext ω
    simp only [Set.mem_ofPred_eq, mulVec_diagonal]

end P1ScoreFamily

end MLEJets.Bridge
