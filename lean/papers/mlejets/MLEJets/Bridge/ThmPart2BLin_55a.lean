import MLEJets.Bridge.ThmPart2BTruth_52f
import MLEJets.Bridge.NoisyOneStepStar_52f
import MLEJets.Bridge.SemiparNoisyKL_52l
import MLEJets.Bridge.SemiparNoisyOneStepLin_53p

/-!
# `thm:part2`(b) (smoothness known) in the paper's coordinates (noise variance linear)

`part2_b_Sc_paper_52f` and `noisy_mle_sub_eta_Sc_paper_52f` state the expansion and the limit law in the chart
`σ_ε² = σ₀²exp(cₙuₑ)`. The paper's local parameter is `Δₙ⁻¹(ϑ − ϑ₀)` with `σ_ε²` itself (`noisyLinH`, 53p). Same
hypotheses, conclusions for the paper's estimators:

* **`part2_b_ml_lin_55a`**: maximum likelihood over `Θ × H₁ × S`, any nonempty `H₁ ⊆ H` (`H₁ = {η*}`: nuisance fixed
  at any value; `H₁ = H`: joint), data from `P_{ϑ₀,η}`, any `η ∈ H`; `ass:infoeps` at the truth only;
* **`part2_b_onestep_lin_55a`**: the paper's one-step estimator (pilot, score and information in the paper's
  coordinate), nuisance held at ANY `η* ∈ H'`, not necessarily the truth.

Conclusions: `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`; for a measurable estimator, the limit law `N(0,Γ⁻¹)` along every
subsequence with `Γₙ → Γ`; attainment of the bound under local alternatives.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `Γₙ(η)⁻¹Zₙ(η) = O_P(1)` under `P_{0,η}` (`bddP_inv_score_52l` with reference point `η`). -/
theorem bddP_inv_score_eta_55a {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N) {η : N}
    (hEig : EigBdd fun n => C.toExper.Γ n η) :
    AsymptoticStats.BddP (Pb C.toExper η) (fun n ω => ‖(C.toExper.Γ n η)⁻¹ *ᵥ C.toExper.Z n η ω‖) :=
  bddP_inv_score_52l ({ C with η₀ := η } : CovData m q N) hEig

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Δw" => P1ScoreFamily.natΔ P K x σ0sq
local notation "Cw" => P1ScoreFamily.noisyCov P K x (P1ScoreFamily.natΔ P K x σ0sq)
  (P1ScoreFamily.natΔ_pos P K x σ0sq) σ0sq hσ

/-- **Efficiency under `P_{ϑ₀,η}`** of a sequence of local estimators `Tₙ = Δₙ⁻¹(ϑ̂ − ϑ₀)` (paper's coordinate,
noise variance linear), smoothness known: the expansion, the attainment under local alternatives and the limit law. -/
def EffK_55a (T : ∀ n, EuclideanSpace ℝ (Fin ((Cw).K n)) → Fin (q + 1) → ℝ) (η : P2Vec r) : Prop :=
  AsymptoticStats.ConvP (Pb (Cw).covData.toExper η) (fun n ω =>
    ‖T n ω - ((Cw).covData.toExper.Γ n η)⁻¹ *ᵥ (Cw).covData.toExper.Z n η ω‖) ∧
  AttainsAt (Cw).covData.toExper T η ∧
  ((∀ n, Measurable (T n)) →
    ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => (Cw).covData.toExper.Γ (φ k) η) atTop (𝓝 Γ) →
      TendstoInDistribution (fun k ω => WithLp.toLp 2 (T (φ k) ω)) atTop id
        (fun k => Pb (Cw).covData.toExper η (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))

/-- From the expansion of `T` around `Γₙ(η)⁻¹Zₙ(η)` to `EffK_55a`. -/
theorem effK_of_expand_55a (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hjet : P.JetInfoLower K x σ0sq)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    {T : ∀ n, EuclideanSpace ℝ (Fin ((Cw).K n)) → Fin (q + 1) → ℝ}
    (hT : AsymptoticStats.ConvP (Pb (Cw).covData.toExper η) (fun n ω =>
      ‖T n ω - ((Cw).covData.toExper.Γ n η)⁻¹ *ᵥ (Cw).covData.toExper.Z n η ω‖)) :
    P.EffK_55a K x σ0sq hσ T η := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  have hjη := P.jetInfoLower_rebase_52f K x σ0sq hσ hU hd hγd hD hxD hK hjet hη
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjet hD hxD hη hjη
  have hatt := P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD hK1
    hΔ0 hnJ hnE hη hT
  exact ⟨hT, hatt, fun hTm => law_of_attainsAt_52f _ hatt hEig hTm⟩

set_option maxHeartbeats 1600000 in
/-- **`thm:part2`(b), maximum likelihood over `Θ × H₁ × S`, paper's coordinates, "whatever the value of the
nuisance"**: `ass:infoeps` at the truth (`InfoEpsJet`), `H ⊆ H'` compact convex, `∅ ≠ H₁ ⊆ H`, data from
`P_{ϑ₀,η}`, `η ∈ H`; `ass:identeps` (`hkl`, "no distant near-maximisers") at the truth of the data, in the paper's
direction `KL(P_ϑ ‖ P₀)` and local coordinate. -/
theorem part2_b_ml_lin_55a (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq) (hJ : P.JointC2)
    {H H₁ : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hH : H ⊆ P.H') (hH₁ : H₁ ⊆ H) (hne : H₁.Nonempty)
    {η : P2Vec r} (hηH : η ∈ H) {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ P.noisyLinSet (Δw) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((Cw).covData.Sig n (noisyLinG (Δw) σ0sq n v) η))
        (multivariateGaussian 0 ((Cw).covData.Sig n 0 η))).toReal)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((Cw).K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (Cw).covData.toExper.L (Pb (Cw).covData.toExper η) (P.noisyLocSetS (Δw) σ0sq Θ Sσ) H₁ S) :
    P.EffK_55a K x σ0sq hσ (fun n ω => noisyLinH (Δw) σ0sq n (S n ω).1) η := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hj := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  have hjη := P.jetInfoLower_rebase_52f K x σ0sq hσ hU hd hγd hD hxD hK hj (hH hηH)
  obtain ⟨hΔa, -, -⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hj)
  have hkl' := (P.rebase (hH hηH)).hkl_locS_of_klFwd_lin_52l K x σ0sq hσ (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq)
    hΔa hΘU hSc hSpos hkl
  obtain ⟨hML, -, -⟩ := P.noisy_mle_sub_eta_Sc_paper_52f K x σ0sq hσ hJ hHc hHv hH hH₁ hne hU hd hγd hK hj hD hxD
    hηH hjη hΘ hΘU hSc hSpos hS0 hkl' hS
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hj hD hxD (hH hηH) hjη
  have hB := bddP_inv_score_eta_55a (Cw).covData (η := η) hEig
  have hΔ0 := P.natΔ_last_tendsto_53p K x σ0sq hσ hd hD hxD hK
  have hself : AsymptoticStats.ConvP (Pb (Cw).covData.toExper η) (fun n ω =>
      ‖((Cw).covData.toExper.Γ n η)⁻¹ *ᵥ (Cw).covData.toExper.Z n η ω -
        ((Cw).covData.toExper.Γ n η)⁻¹ *ᵥ (Cw).covData.toExper.Z n η ω‖) := by
    exact AsymptoticStats.ConvP.of_abs_le (AsymptoticStats.ConvP.const_mul hML (0 : ℝ)) fun n ω => by
      simp only [sub_self, norm_zero, abs_zero]; exact abs_nonneg _
  exact P.effK_of_expand_55a K x σ0sq hσ hU hd hγd hK hj hD hxD (hH hηH)
    (convP_lin_of_expand_53p (Δw) hσ (fun n => P.natΔ_pos K x σ0sq n (Fin.last q)) hΔ0 hML hself hB)

set_option maxHeartbeats 1600000 in
/-- **`thm:part2`(b), the paper's one-step estimator, nuisance held at ANY `η* ∈ H'`** (`thm:efficiency`(b)):
pilot `ṽ` in the paper's coordinate, `O_P(1)` under the truth; `Î` admissible for the information in the paper's
coordinate, `diag(k)⁻¹Iₙ(noisyLinG ṽ,η*)diag(k)⁻¹` (the exact information is admissible: the difference is `0`). -/
theorem part2_b_onestep_lin_55a (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq) {ηs : P2Vec r} (hηs : ηs ∈ P.H')
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {Tl : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : AsymptoticStats.BddP (Pb (Cw).covData.toExper P.η0) (fun n ω => ‖Tl n ω‖))
    {Il : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hadm : ∀ i j, AsymptoticStats.ConvP (Pb (Cw).covData.toExper P.η0)
      (fun n (ω : EuclideanSpace ℝ (Fin (K n))) => Il n ω i j -
        (kLin_53p (Δw) σ0sq n (Tl n ω) i)⁻¹ * (Cw).covData.toExper.I n (noisyLinG (Δw) σ0sq n (Tl n ω)) ηs i j *
          (kLin_53p (Δw) σ0sq n (Tl n ω) j)⁻¹)) :
    P.EffK_55a K x σ0sq hσ (fun n ω => oneStepLin_53p (Δw) σ0sq n (Tl n ω) (Il n ω)
      ((Cw).covData.toExper.sc n (noisyLinG (Δw) σ0sq n (Tl n ω)) ηs ω)) P.η0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hj := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hj)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  have hEig := P.noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hj hD hxD P.η0_mem hj
  have hΔp : ∀ n, 0 < (Δw) n (Fin.last q) := fun n => P.natΔ_pos K x σ0sq n (Fin.last q)
  have hTw := bddP_noisyLinG_53p (Δw) hσ hΔp (hΔ0 _) hT
  have hadm' := convP_admissible_lin_53p (Δw) hσ hΔp (hΔ0 _) hT hadm
  obtain ⟨hlog, -⟩ := P.noisy_onestep_star_52f K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hd hD hxD hK1
    hΔ0 hnJ hnE hηs hD2c hEig hTw hadm'
  have hB := bddP_inv_score_eta_55a (Cw).covData (η := P.η0) hEig
  have hself : AsymptoticStats.ConvP (Pb (Cw).covData.toExper P.η0) (fun n ω =>
      ‖((Cw).covData.toExper.Γ n P.η0)⁻¹ *ᵥ (Cw).covData.toExper.Z n P.η0 ω -
        ((Cw).covData.toExper.Γ n P.η0)⁻¹ *ᵥ (Cw).covData.toExper.Z n P.η0 ω‖) := by
    exact AsymptoticStats.ConvP.of_abs_le (AsymptoticStats.ConvP.const_mul hlog (0 : ℝ)) fun n ω => by
      simp only [sub_self, norm_zero, abs_zero]; exact abs_nonneg _
  refine P.effK_of_expand_55a K x σ0sq hσ hU hd hγd hK hj hD hxD P.η0_mem ?_
  exact convP_onestep_lin_53p (Δw) hσ hΔp (hΔ0 _) hT
    (fun n ω hv => onestep_conj_eq_53p (Δw) hσ n (hΔp n) (Tl n ω) hv _ _) hlog hself hB

end P1ScoreFamily

end MLEJets.Bridge
