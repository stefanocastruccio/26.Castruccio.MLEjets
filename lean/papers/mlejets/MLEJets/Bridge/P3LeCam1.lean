import MLEJets.Bridge.ComposeP3
import AsymptoticStats.ContigLowerTight
import GaussianLean.Densities.Likelihood

/-!
# `P3HypLeCam1` discharged (Le Cam's first lemma, lower-tightness form)

`supp/part3.tex`, proof of `thm:jointbeta` (the parenthesis on the comparison point): mutual contiguity of
`P_{ϑ₀,η*}` and `P₀` makes `Lₙ(0,η*)` lower tight under `P₀`. For the Gaussian model:

* under the alternative `N(0,Σₙ(0,η*))`, `P(Lₙ(0,η*) < -K) ≤ e^{-K}` (`withDensity_lt_neg_le_exp` with the
  likelihood ratio `φ_{Σ(0,η*)}/φ_{Σ(0,η₀)}`, `multivariateGaussian_eq_withDensity_ratio`);
* `P₀ ◁ P_{η*}` transfers the lower tightness to `P₀` (`AsymptoticStats.lowerTight_of_contig`).

`p3HypLeCam1_of_gauss` (the laws at `(0,η₀)`, `(0,η*)` are the centred Gaussian laws with the model covariances),
`p3HypLeCam1_of_covModel` (from `P3IsCovModel`). No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology ProbabilityTheory GaussianLean GaussianLean.Skeleton GaussianLean.Density
open scoped ENNReal

variable {q r : ℕ}

/-- **`P3HypLeCam1` for the Gaussian model**: if the law of the data at `(0,η*)` is `N(0, Σₙ(0,η*))`, the
covariances at `(0,η₀)` and `(0,η*)` are positive definite and the data are measurable, then mutual contiguity of
`P_{0,η*}` and `P₀` makes `Lₙ(0,η*)` lower tight under `P₀`. -/
theorem p3HypLeCam1_of_gauss {M : P3Model q r} {ηc : P3Vec r} (hpd0 : ∀ n, (M.Sig n 0 M.η0).PosDef)
    (hpdc : ∀ n, (M.Sig n 0 ηc).PosDef)
    (hPc : ∀ n, M.Pn n 0 ηc = (multivariateGaussian 0 (M.Sig n 0 ηc)).map WithLp.ofLp)
    (hmeas : ∀ n, AEMeasurable (M.data n) (M.QM M.η0)) : P3HypLeCam1 M ηc := by
  intro hmc
  set X : ∀ n, (Fin (M.N n) → ℝ) → ℝ := fun n x => M.logLikY n 0 ηc (WithLp.toLp 2 x) with hXdef
  have hℓ : ∀ n, Measurable (fun y : EuclideanSpace ℝ (Fin (M.N n)) => M.logLikY n 0 ηc y) := fun n => by
    unfold P3Model.logLikY
    exact (Real.measurable_log.comp (measurable_mvGaussianPDFReal _)).sub
      (Real.measurable_log.comp (measurable_mvGaussianPDFReal _))
  have hX : ∀ n, Measurable (X n) := fun n => (hℓ n).comp (WithLp.measurable_toLp 2 _)
  have hν : ∀ ε > 0, ∃ K : ℝ, ∀ᶠ n in atTop, M.Pn n 0 ηc {x | X n x < -K} ≤ ENNReal.ofReal ε := by
    intro ε hε
    refine ⟨-Real.log ε, Eventually.of_forall fun n => ?_⟩
    rw [hPc n, Measure.map_apply (WithLp.measurable_ofLp 2 _) (measurableSet_lt (hX n) measurable_const),
      multivariateGaussian_eq_withDensity_ratio (hpd0 n) (hpdc n)]
    have hset : WithLp.ofLp ⁻¹' {x | X n x < -(-Real.log ε)} =
        {y : EuclideanSpace ℝ (Fin (M.N n)) | M.logLikY n 0 ηc y < -(-Real.log ε)} := by
      ext y; simp [hXdef]
    rw [hset]
    refine (AsymptoticStats.withDensity_lt_neg_le_exp _ (hℓ n) _ fun y _ => le_of_eq ?_).trans_eq ?_
    · congr 1
      unfold P3Model.logLikY
      rw [Real.exp_sub, Real.exp_log (mvGaussianPDFReal_pos (hpdc n) _),
        Real.exp_log (mvGaussianPDFReal_pos (hpd0 n) _)]
    · rw [neg_neg, Real.exp_log hε]
  have hμ := AsymptoticStats.lowerTight_of_contig (fun n => M.Pn n 0 M.η0) (fun n => M.Pn n 0 ηc) X hX
    hmc.1 hν
  intro ε hε
  obtain ⟨K, hK⟩ := hμ ε hε
  refine ⟨K, hK.mono fun n hn => ?_⟩
  have hs : MeasurableSet {x | X n x < -K} := measurableSet_lt (hX n) measurable_const
  calc M.QM M.η0 {ω | M.L n 0 ηc ω < -K} = (M.QM M.η0).map (M.data n) {x | X n x < -K} := by
        rw [Measure.map_apply_of_aemeasurable (hmeas n) hs]; rfl
    _ = M.Pn n 0 M.η0 {x | X n x < -K} := by rw [M.Q_data]
    _ ≤ _ := hn

/-- **`P3HypLeCam1` from `P3IsCovModel`** (the laws at `(0,η)` are `N(0, SigN(0,η))` for every `η`). -/
theorem p3HypLeCam1_of_covModel {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    (hc : P3IsCovModel M Sig dSig SigN dSigN) (ηc : P3Vec r) : P3HypLeCam1 M ηc :=
  p3HypLeCam1_of_gauss (fun n => by rw [hc.SigN_eq]; exact hc.SigN_pd n 0 _)
    (fun n => by rw [hc.SigN_eq]; exact hc.SigN_pd n 0 _) (fun n => by rw [hc.SigN_eq]; exact hc.Pn_eqN n ηc)
    hc.data_meas

end MLEJets.Bridge
