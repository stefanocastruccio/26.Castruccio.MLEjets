import MLEJets.Bridge.SemiparNoisyII_52f
import MLEJets.Bridge.P2NoisyMinimax

/-!
# `thm:semipar`(a), measurement error: the score difference for the experiment's own score

 stated the score clause of `thm:semipar`(a) for branches (ii), (iii) in the skeleton form
`Zₙ(ι(η*,0)) − Zₙ(truth) → 0` in `(M.QM M.η0)`-measure, `M = (noisyCov …).toModel …` (sample space `∏ₙ ℝ^{Kₙ}`).
Here it is restated for the score `X.Z` of the noisy Gaussian experiment `X = (noisyCov …).covData.toExper` itself,
under its own law `Pb X X.η₀ = N(0, Σₙ(truth))`, in the `ConvP` form used by every other clause:

* `P2CovData.toModel_Z_eq_52l`: the skeleton score is the experiment's score of the `n`-th coordinate, pathwise;
* `P2CovData.continuous_score_52l`: `y ↦ X.Z n η y` is continuous;
* `P2CovData.map_toLp_QM_52l`: the `n`-th coordinate of the skeleton sample has law `Pb X η n`;
* **`P2CovData.convP_score_sub_of_model_52l`**: skeleton `TendstoInMeasure` ⇒ `ConvP` for `‖X.Z n η − X.Z n η'‖`;
* **`semipar_noisy_score_ii_52l`**, **`semipar_noisy_score_iii_52l`**: branches (ii), (iii), the score clause of
  `thm:semipar`(a) for the experiment's score: `‖Zₙ(ι(η*,0)) − Zₙ⋆‖ → 0` in `P⋆`-probability.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace P2CovData

variable {q r d : ℕ} (C : P2CovData q r d) (A : P2Atoms q r C.K)

/-- The skeleton score of the noisy model is, pathwise, the score of the noisy Gaussian experiment evaluated at the
`n`-th coordinate of the sample. -/
lemma toModel_Z_eq_52l (n : ℕ) (η : P2Vec r) (ω : (C.toModel A).Ω) :
    (C.toModel A).Z n η ω = WithLp.toLp 2 (C.covData.toExper.Z n η (WithLp.toLp 2 ((C.toModel A).data n ω))) := by
  show (C.toGauss.toModel A).score n 0 η ω = _
  rw [C.toGauss.score_zero A n η ω]
  rfl

/-- The score of the noisy Gaussian experiment is continuous in the data. -/
lemma continuous_score_52l (n : ℕ) (η : P2Vec r) : Continuous fun y => C.covData.toExper.Z n η y := by
  refine continuous_pi fun a => ?_
  show Continuous fun y => (quadForm ((C.covData.Sig n 0 η)⁻¹ * C.covData.dSig n η a * (C.covData.Sig n 0 η)⁻¹) y -
    ((C.covData.Sig n 0 η)⁻¹ * C.covData.dSig n η a).trace) / 2
  exact ((continuous_quadForm _).sub continuous_const).div_const _

lemma aemeasurable_toLp_data_52l (n : ℕ) (η : P2Vec r) :
    AEMeasurable (fun ω => (WithLp.toLp 2 ((C.toModel A).data n ω) : EuclideanSpace ℝ (Fin (C.K n))))
      ((C.toModel A).QM η) :=
  (WithLp.measurable_toLp 2 _).comp_aemeasurable ((C.isCovModel A).data_measN n η)

/-- The `n`-th coordinate of the skeleton sample, under the skeleton law at `η`, has the law `Pb X η n` of the
noisy Gaussian experiment. -/
lemma map_toLp_QM_52l (n : ℕ) (η : P2Vec r) :
    ((C.toModel A).QM η).map (fun ω => (WithLp.toLp 2 ((C.toModel A).data n ω) : EuclideanSpace ℝ (Fin (C.K n)))) =
      Pb C.covData.toExper η n := by
  have hm2 := WithLp.measurable_toLp 2 (Fin ((C.toModel A).N n) → ℝ)
  have hm3 := WithLp.measurable_ofLp 2 (Fin ((C.toModel A).N n) → ℝ)
  have h1 := (C.toModel A).Q_data n η
  have e := AEMeasurable.map_map_of_aemeasurable hm2.aemeasurable ((C.isCovModel A).data_measN n η)
  change Measure.map (WithLp.toLp 2) (((C.toModel A).QM η).map ((C.toModel A).data n)) = _ at e
  rw [h1] at e
  change Measure.map (WithLp.toLp 2) ((multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp) = _ at e
  erw [Measure.map_map hm2 hm3, Measure.map_id] at e
  exact e.symm

/-- **Skeleton convergence in measure of a score difference gives `ConvP` for the experiment's score difference**,
under the experiment's own law at `η''`. -/
theorem convP_score_sub_of_model_52l {η η' η'' : P2Vec r}
    (h : TendstoInMeasure ((C.toModel A).QM η'') (fun n ω => (C.toModel A).Z n η ω - (C.toModel A).Z n η' ω)
      atTop 0) :
    ConvP (Pb C.covData.toExper η'')
      (fun n y => ‖C.covData.toExper.Z n η y - C.covData.toExper.Z n η' y‖) := by
  rw [tendstoInMeasure_iff_norm] at h
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => zero_le) fun n => ?_
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin (C.K n)) |
      ε ≤ |‖C.covData.toExper.Z n η y - C.covData.toExper.Z n η' y‖|} :=
    measurableSet_le measurable_const
      (((C.continuous_score_52l n η).sub (C.continuous_score_52l n η')).norm.abs.measurable)
  change Pb C.covData.toExper η'' n {y | ε ≤ |‖C.covData.toExper.Z n η y - C.covData.toExper.Z n η' y‖|} ≤ _
  rw [← C.map_toLp_QM_52l A n η'', Measure.map_apply_of_aemeasurable (C.aemeasurable_toLp_data_52l A n η'') hmeas]
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_norm] at hω
  show ε ≤ ‖(C.toModel A).Z n η ω - (C.toModel A).Z n η' ω - 0‖
  rw [sub_zero, C.toModel_Z_eq_52l A n η ω, C.toModel_Z_eq_52l A n η' ω, ← WithLp.toLp_sub]
  refine hω.trans ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
  have := PiLp.norm_apply_le (WithLp.toLp 2 (C.covData.toExper.Z n η (WithLp.toLp 2 ((C.toModel A).data n ω)) -
    C.covData.toExper.Z n η' (WithLp.toLp 2 ((C.toModel A).data n ω)))) a
  simpa using this

end P2CovData

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

local notation "PA" => P.augN A hs

local notation "CA" => P1ScoreFamily.noisyCov (P.augN A hs) K x (P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq)
  (P1ScoreFamily.natΔ_pos (P.augN A hs) K x σ0sq) σ0sq hσ

/-- The working family at `η* ∈ H'` is a nuisance value `ι(η*,0)` of the augmented family. -/
lemma augN_slice_mem_H'_52l {ηs : P2Vec r} (hηs : ηs ∈ P.H') : A.ι (ηs, 0) ∈ (PA).H' := by
  have := hs.δ_pos
  refine ⟨by rw [A.π₁_ι]; exact hηs, ?_⟩
  rw [A.π₂_ι]
  exact ⟨by simp only; linarith, by simp only; linarith⟩

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(a), score clause, measurement error, for the experiment's own score**, from `ass:infoeps` of the
`h*`-model at the truth (`hjetA`): for every `η* ∈ H'`, the score of the working family at `(ϑ₀,η*)` (the score of
the augmented family at `ι(η*,0)`) differs from the score `Zₙ⋆` of the `h*`-model at the truth by `o_P(1)`, under
`P⋆` and under the working law at `(ϑ₀,η*)`. -/
theorem semipar_noisy_score_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjetA : (PA).JetInfoLower K x σ0sq)
    {ηs : P2Vec r} (hηs : ηs ∈ P.H') :
    let X := (CA).covData.toExper
    ConvP (Pb X (PA).η0) (fun n y => ‖X.Z n (A.ι (ηs, 0)) y - X.Z n (PA).η0 y‖) ∧
      ConvP (Pb X (A.ι (ηs, 0))) (fun n y => ‖X.Z n (A.ι (ηs, 0)) y - X.Z n (PA).η0 y‖) := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := (PA).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r' K) hD hxD hK hγd
    ((PA).hinfo_of_jetInfoLower K x σ0sq hjetA)
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  have hst := (PA).noisy_stab_eta_52f K x _ ((PA).natΔ_pos K x σ0sq) σ0sq hσ
    (P2Atoms.triv (q + 1) r' K) hU hd hD hxD hK1 hΔ0 hnJ hnE (P.augN_slice_mem_H'_52l A hs hηs)
  exact ⟨(CA).convP_score_sub_of_model_52l (P2Atoms.triv (q + 1) r' K) hst.2.1,
    (CA).convP_score_sub_of_model_52l (P2Atoms.triv (q + 1) r' K) hst.2.2.2⟩

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(a), score clause, branch (ii)**: `semipar_noisy_score_52l` from `ass:infoeps` of the working
family at its truth (`InfoEpsJet`), via (c1) (`augN_jetInfoLower_of_c1_52f`). -/
theorem semipar_noisy_score_ii_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    {ηs : P2Vec r} (hηs : ηs ∈ P.H') :
    let X := (CA).covData.toExper
    ConvP (Pb X (PA).η0) (fun n y => ‖X.Z n (A.ι (ηs, 0)) y - X.Z n (PA).η0 y‖) ∧
      ConvP (Pb X (A.ι (ηs, 0))) (fun n y => ‖X.Z n (A.ι (ηs, 0)) y - X.Z n (PA).η0 y‖) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  exact P.semipar_noisy_score_52l K x σ0sq hσ A hs hU hd hγd hK hD hxD
    (P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK
      (P.jetInfoLower_of_infoEpsJet hK hγd hjet)) hηs

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(a), score clause, branch (iii)** (designs without large gaps, `ass:nlnondeg` at the truth):
`semipar_noisy_score_52l`, `ass:infoeps` of the `h*`-model derived (`augN_jetInfoLower_52f`). -/
theorem semipar_noisy_score_iii_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {ηs : P2Vec r} (hηs : ηs ∈ P.H') :
    let X := (CA).covData.toExper
    ConvP (Pb X (PA).η0) (fun n y => ‖X.Z n (A.ι (ηs, 0)) y - X.Z n (PA).η0 y‖) ∧
      ConvP (Pb X (A.ι (ηs, 0))) (fun n y => ‖X.Z n (A.ι (ηs, 0)) y - X.Z n (PA).η0 y‖) :=
  P.semipar_noisy_score_52l K x σ0sq hσ A hs hU hd hγd hK hD hQ.1
    (P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK) hηs

end P1ScoreFamily

end

end MLEJets.Bridge
