import MLEJets.Bridge.ComposeP2
import AsymptoticStats.QuadFormCLT
import AsymptoticStats.ScoreInformation
import Mathlib.Probability.ProductMeasure

/-!
# The concrete Part 2 Gaussian model: `P2IsCovAt`, `P2IsCovModel` discharged

The Part 2 analogue of `CovData.toExper` (`MLEJets.Bridge.IdentifyExper`) and of the identification part of
`MLEJets.Bridge.ConcreteLinks`. The skeleton `P2Model` carries a sample space `Ω` with laws `Q η` and a data sequence;
the links `P2IsCovAt M Sig dSig` / `P2IsCovModel M Sig dSig SigN dSigN` of `MLEJets.Bridge.IdentifyP2`,
`MLEJets.Bridge.ComposeP2` state that `M` is the paper's Gaussian model with measurement error. Here the model is **built** from its
covariance data and the links are **proved**:

* `P2GaussCovData q r`: the covariances `Σₙ(ϑ₀+Δₙu, η)` (positive definite) on `ℝ^{Nₙ}`, the norming `Δₙ > 0`, their
  `ϑ_a`-derivatives `Σ'ₐ(η)` (symmetric, `∂_{u_a}Σₙ(u,η)|_{u=0} = Δₙₐ Σ'ₐ(η)`, the form of `P2PaperHyp0.deriv`);
* `P2Atoms`: the remaining opaque atoms of `P2Model` (spectra, restricted norms, envelope integrals, ...) and the REML
  log-likelihood, carried unchanged (their readings are the separate links `P2RepMatches`, `P2AllMatches`, ...);
* `P2GaussCovData.toModel`: `Ω = ∏ₙ ℝ^{Nₙ}` with `Q η = ⊗ₙ N(0,Σₙ(0,η))` (`Measure.infinitePi`), data the coordinates,
  `Pₙ(u,η) = N(0,Σₙ(u,η))`, the score the pathwise `u`-gradient of the log-likelihood ratio and the information
  `Δₙ⁻¹ E_{u,η}[scₐ sc_b] Δₙ⁻¹` (the Fisher information in `ϑ` at `ϑ₀+Δₙu`);
* `P2GaussCovData.isCovModel_toModel`: **`P2IsCovModel`** (hence `P2IsCovAt`) holds for it, with `Sig = Σₙ(·,η₀)`,
  `dSig = Σ'(η₀)`, `SigN = Σₙ`, `dSigN η a = Δₙₐ Σ'ₐ(η)`. Proof: Jacobi's formula
  (`hasDerivAt_log_mvGaussianPDFReal`) for the score, and `E[(yᵀAy - tr AS)(yᵀBy - tr BS)] = 2tr(ASBS)`
  (`AsymptoticStats.integral_quadForm_mul`) for the information.

The general Gaussian score lemmas used here (`AsymptoticStats.deriv_log_mvGaussianPDFReal_sub`, `gaussScore_smul`,
`gaussScore_info`) are in the library. All class 1.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Density
open scoped Matrix.Norms.L2Operator

/-! The Gaussian score `AsymptoticStats.gaussScore`, its pathwise form `AsymptoticStats.deriv_log_mvGaussianPDFReal_sub`
and its covariance `AsymptoticStats.gaussScore_info` are in the library (`AsymptoticStats/ScoreInformation.lean`). -/

/-! ### Covariance data and the concrete model -/

/-- **Covariance data of the Part 2 Gaussian model with measurement error** (`sec:lk-setting`, any design, local coordinates
`ϑ = ϑ₀ + Δₙu`): covariances `Sig n u η = Σₙ(ϑ₀+Δₙu, η)` on `ℝ^{Nₙ}` (positive definite), the norming `Δₙ > 0`, the
`ϑ_a`-derivatives `dSig n η a = Σ'ₐ(η)` (symmetric) with `∂_{u_a}Σₙ(u,η)|_{u=0} = Δₙₐ Σ'ₐ(η)` (`L²` operator norm),
the true nuisance `η₀` and the noise coordinate. -/
structure P2GaussCovData (q r : ℕ) where
  N : ℕ → ℕ
  η0 : P2Vec r
  Δ : ℕ → Fin q → ℝ
  noise : Option (Fin q)
  Sig : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ
  dSig : ∀ n, P2Vec r → Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ
  Δ_pos : ∀ n a, 0 < Δ n a
  Sig_pd : ∀ n u η, (Sig n u η).PosDef
  dSig_symm : ∀ n η a, (dSig n η a)ᵀ = dSig n η a
  hasDeriv : ∀ n η a, HasDerivAt (fun t : ℝ => Sig n (t • EuclideanSpace.single a 1) η) (Δ n a • dSig n η a) 0

/-- The opaque atoms of `P2Model` (trace-representation objects of `sec:lk-setting`) and the REML log-likelihood of
the data vector, carried as given (their readings are the separate links `P2RepMatches`, `P2AllMatches`). -/
structure P2Atoms (q r : ℕ) (N : ℕ → ℕ) where
  Lreml : ∀ n, P2Vec q → P2Vec r → (Fin (N n) → ℝ) → ℝ
  specLo : ℕ → P2Vec q → P2Vec r → ℝ
  specHi : ℕ → P2Vec q → P2Vec r → ℝ
  sigR : ℕ → P2Vec q → P2Vec r → ℝ
  sigD : ℕ → P2Vec q → P2Vec r → Fin q → ℝ
  bessel : ℕ → Prop
  envL2 : ℕ → Fin q → ℝ
  envL4 : ℕ → Fin q → ℝ
  envSup : ℕ → Fin q → ℝ → ℝ
  lowFreq : ℕ → ℝ → Prop
  envE : ℕ → P2Vec q → P2Vec r → Prop
  nuis1 : ℕ → P2Vec q → P2Vec r → Prop
  nuis2 : ℕ → P2Vec q → P2Vec r → Prop
  baseB : P2Vec r → Prop

namespace P2GaussCovData

variable {q r : ℕ} (D : P2GaussCovData q r)

/-- The law `N(0,Σₙ(u,η))` of the `n`-th data vector, on `Fin (Nₙ) → ℝ`. -/
noncomputable def law (n : ℕ) (u : P2Vec q) (η : P2Vec r) : Measure (Fin (D.N n) → ℝ) :=
  (multivariateGaussian 0 (D.Sig n u η)).map WithLp.ofLp

instance (n : ℕ) (u : P2Vec q) (η : P2Vec r) : IsProbabilityMeasure (D.law n u η) :=
  (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_ofLp 2 _).measurable.aemeasurable).2 inferInstance

/-- The sample space `∏ₙ ℝ^{Nₙ}` of the data sequence. -/
abbrev Ω := ∀ n, Fin (D.N n) → ℝ

/-- The law of the data sequence at `(ϑ₀,η)`: independent `N(0,Σₙ(0,η))` (`Measure.infinitePi`). -/
noncomputable def seqLaw (η : P2Vec r) : ProbabilityMeasure D.Ω :=
  ⟨Measure.infinitePi fun n => D.law n 0 η, inferInstance⟩

/-- The Gaussian log-likelihood ratio of a data vector (as `P2Model.logLikY`). -/
noncomputable def logLikY (n : ℕ) (u : P2Vec q) (η : P2Vec r) (y : EuclideanSpace ℝ (Fin (D.N n))) : ℝ :=
  Real.log (mvGaussianPDFReal (D.Sig n u η) y) - Real.log (mvGaussianPDFReal (D.Sig n 0 D.η0) y)

/-- The Fisher information at `(u,η)` in the normalized coordinates `u`: `E_{u,η}[scₐ sc_b]`, `sc` the `u`-gradient of
the log-likelihood. -/
noncomputable def infoU (n : ℕ) (u : P2Vec q) (η : P2Vec r) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => ∫ y, deriv (fun t : ℝ => D.logLikY n (u + t • EuclideanSpace.single a 1) η y) 0 *
    deriv (fun t : ℝ => D.logLikY n (u + t • EuclideanSpace.single b 1) η y) 0 ∂(multivariateGaussian 0 (D.Sig n u η))

/-- **The concrete Part 2 Gaussian model** built from the covariance data `D` and the atoms `A`. -/
noncomputable def toModel (A : P2Atoms q r D.N) : P2Model q r where
  Ω := D.Ω
  N := D.N
  data n ω := ω n
  η0 := D.η0
  Q := D.seqLaw
  Pn := D.law
  Q_data n η := by
    show (Measure.infinitePi fun n => D.law n 0 η).map (fun ω => ω n) = D.law n 0 η
    exact Measure.infinitePi_map_eval _ n
  Δ := D.Δ
  Sig := D.Sig
  Lreml n u η ω := A.Lreml n u η (ω n)
  score n u η ω := WithLp.toLp 2 fun a =>
    deriv (fun t : ℝ => D.logLikY n (u + t • EuclideanSpace.single a 1) η (WithLp.toLp 2 (ω n))) 0
  Info n u η := Matrix.of fun a b => D.infoU n u η a b / (D.Δ n a * D.Δ n b)
  noise := D.noise
  specLo := A.specLo
  specHi := A.specHi
  sigR := A.sigR
  sigD := A.sigD
  bessel := A.bessel
  envL2 := A.envL2
  envL4 := A.envL4
  envSup := A.envSup
  lowFreq := A.lowFreq
  envE := A.envE
  nuis1 := A.nuis1
  nuis2 := A.nuis2
  baseB := A.baseB

variable (A : P2Atoms q r D.N)

/-- The `u_a`-derivative of the log-likelihood at `(0,η)` is the Gaussian score of `Σₙ(0,η)` in the direction
`Δₙₐ Σ'ₐ(η)`, for every data vector. -/
lemma deriv_logLikY (n : ℕ) (η : P2Vec r) (a : Fin q) (y : EuclideanSpace ℝ (Fin (D.N n))) :
    deriv (fun t : ℝ => D.logLikY n (0 + t • EuclideanSpace.single a 1) η y) 0 =
      AsymptoticStats.gaussScore (D.Sig n 0 η) (D.Δ n a • D.dSig n η a) y := by
  have h := AsymptoticStats.deriv_log_mvGaussianPDFReal_sub (Sig := fun t : ℝ => D.Sig n (t • EuclideanSpace.single a 1) η)
    (D.hasDeriv n η a) (by simpa using D.Sig_pd n 0 η) y (Real.log (mvGaussianPDFReal (D.Sig n 0 D.η0) y))
  simp only [zero_smul] at h
  simpa only [logLikY, zero_add] using h

/-- The score of the concrete model at `(0,η)`, pathwise. -/
lemma score_zero (n : ℕ) (η : P2Vec r) (ω : D.Ω) :
    (D.toModel A).score n 0 η ω = WithLp.toLp 2 fun a =>
      (quadForm ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a) * (D.Sig n 0 η)⁻¹) (WithLp.toLp 2 (ω n)) -
        ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a)).trace) / 2 := by
  show WithLp.toLp 2 (fun a => deriv (fun t : ℝ => D.logLikY n (0 + t • EuclideanSpace.single a 1) η
    (WithLp.toLp 2 (ω n))) 0) = _
  simp_rw [D.deriv_logLikY, AsymptoticStats.gaussScore_eq_div]

lemma symm_smul_dSig (n : ℕ) (η : P2Vec r) (a : Fin q) : (D.Δ n a • D.dSig n η a)ᵀ = D.Δ n a • D.dSig n η a := by
  rw [transpose_smul, D.dSig_symm]

/-- The normalized information of the concrete model at `(0,η)`: `½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)`, `Σ'ₐ = Δₙₐ Σ'ₐ(η)`. -/
lemma infoU_zero (n : ℕ) (η : P2Vec r) (a b : Fin q) :
    D.infoU n 0 η a b = ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a) * (D.Sig n 0 η)⁻¹ *
      (D.Δ n b • D.dSig n η b)).trace / 2 := by
  simp only [infoU, Matrix.of_apply, D.deriv_logLikY]
  rw [AsymptoticStats.gaussScore_info (D.Sig_pd n 0 η) (D.symm_smul_dSig n η a) (D.symm_smul_dSig n η b)]
  ring

lemma Γn_toModel (n : ℕ) (η : P2Vec r) :
    (D.toModel A).Γn n η = Matrix.of fun a b => ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a) *
      (D.Sig n 0 η)⁻¹ * (D.Δ n b • D.dSig n η b)).trace / 2 := by
  ext a b
  rw [P2Model.Γn, P2norm_apply]
  show D.Δ n a * (D.infoU n 0 η a b / (D.Δ n a * D.Δ n b)) * D.Δ n b = _
  have ha := (D.Δ_pos n a).ne'
  have hb := (D.Δ_pos n b).ne'
  rw [D.infoU_zero, Matrix.of_apply]
  field_simp

/-- **`P2IsCovModel` holds for the concrete model**: it is the paper's Gaussian model at every nuisance value, with
`Sig = Σₙ(·,η₀)`, `dSig = Σ'(η₀)`, `SigN = Σₙ`, `dSigN η a = Δₙₐ Σ'ₐ(η)`. -/
theorem isCovModel_toModel :
    P2IsCovModel (D.toModel A) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) D.Sig
      (fun n η a => D.Δ n a • D.dSig n η a) where
  Sig_pd n u := D.Sig_pd n u D.η0
  dSig_symm n a := D.dSig_symm n D.η0 a
  data_meas n := (measurable_pi_apply n).aemeasurable
  Pn_eq _ _ := rfl
  Sig_eq _ _ := rfl
  score_eq n := Eventually.of_forall fun ω => by
    show (D.toModel A).score n 0 D.η0 ω = _
    refine (D.score_zero A n D.η0 ω).trans ?_
    congr 1; funext a
    rw [← AsymptoticStats.gaussScore_eq_div, AsymptoticStats.gaussScore_smul, AsymptoticStats.gaussScore_eq_div]
    rfl
  Info_eq n := by
    ext a b
    show D.infoU n 0 D.η0 a b / (D.Δ n a * D.Δ n b) = _
    have ha := (D.Δ_pos n a).ne'
    have hb := (D.Δ_pos n b).ne'
    rw [D.infoU_zero, Matrix.of_apply]
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    field_simp
    rfl
  SigN_pd := D.Sig_pd
  dSigN_symm n η a := D.symm_smul_dSig n η a
  data_measN n _ := (measurable_pi_apply n).aemeasurable
  Pn_eqN _ _ := rfl
  SigN_eq _ _ _ := rfl
  score_eqN _ _ _ _ := rfl
  Info_eqN n u η := by
    ext a b
    rw [P2norm_apply]
    show D.Δ n a * (D.infoU n u η a b / (D.Δ n a * D.Δ n b)) * D.Δ n b = _
    have ha := (D.Δ_pos n a).ne'
    have hb := (D.Δ_pos n b).ne'
    field_simp
    rfl
  scoreN n η := Eventually.of_forall fun ω => (D.score_zero A n η ω).trans rfl
  scoreN0 n η := Eventually.of_forall fun ω => (D.score_zero A n η ω).trans rfl
  score0N n η := Eventually.of_forall fun ω => by
    show (D.toModel A).score n 0 D.η0 ω = _
    refine (D.score_zero A n D.η0 ω).trans ?_
    congr 1; funext a
    rw [← AsymptoticStats.gaussScore_eq_div, AsymptoticStats.gaussScore_smul, AsymptoticStats.gaussScore_eq_div]
    rfl
  Γn_eqN n η := D.Γn_toModel A n η

/-- **`P2IsCovAt` holds for the concrete model** (the part of `isCovModel_toModel` at `η₀`). -/
theorem isCovAt_toModel :
    P2IsCovAt (D.toModel A) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) :=
  (D.isCovModel_toModel A).toP2IsCovAt

end P2GaussCovData

end MLEJets.Bridge
