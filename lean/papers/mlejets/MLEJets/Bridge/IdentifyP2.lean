import MLEJets.Bridge.IdentifyLikThm
import MLEJets.GaussianP2

/-!
# Part 2 skeleton: the Gaussian model identified, `P2LkMain.a` derived

In the Part 2 skeleton (`MLEJets.Skeleton.Part2`) a model `M : P2Model q r` carries its data `M.data n : M.Ω → ℝ^{Nₙ}`,
the laws `M.Pn n u η` of the data on `Fin (Nₙ) → ℝ`, the covariances `M.Sig n u η`, the log-likelihood ratio `M.L`
defined pathwise as the Gaussian log-likelihood ratio of the data for `M.Sig`, the normalized score `M.score` and the
Fisher information `M.Info`.

`P2IsCovAt M Sig dSig` says that, **at the true nuisance `η₀`**, the model is the paper's Gaussian model:
`M.Pn n u η₀ = N(0, Σₙ(u))` and `M.Sig n u η₀ = Σₙ(u)` (`Σₙ(u) = Sig n u`, transported to `Fin Nₙ → ℝ`), the score at `(ϑ₀,η₀)` is
`Δₙₐ · ½(yᵀΣ⁻¹Σ'ₐΣ⁻¹y - tr(Σ⁻¹Σ'ₐ))` (a.e.; `y` the data, `Σ = Σₙ(0)`, `Σ'ₐ = dSig n a = ∂_{ϑₐ}Σ`) and the information
is `½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'ᵦ)`. Then (`P2IsCovAt.isGaussian`) `M` is a whitened Gaussian model in the builder's sense
(`P2Model.IsGaussian`, `MLEJets.GaussianP2`) with whitened data `zₙ = Σₙ(0)^{-1/2}y`, `Eₙ(v) = Σ^{-1/2}Σₙ(v)Σ^{-1/2} - I`
and `Dₙₐ = Δₙₐ Σ^{-1/2}Σ'ₐΣ^{-1/2}`; the log-likelihood identity is pathwise (`log_ratio_whiten`).

Consequences:
* `P2IsCovAt.lan`: the conclusion `M.LAN M.η0` of the field `P2LkMain.a` (premise unused) under `P2GaussCond0` ((H1)–(H3) and `‖Dₙₐ‖_op → 0`);
* `P2LkMainRest`, `p2LkMain_of_gaussian`: `P2LkMain` from the matrix conditions and the remaining fields
  `b_unif`, `b_onestep`, `c`, `d1`, `e`;
* `P2_thm_nugget_gauss`: `thm:nugget` with **no** field of `P2LkMain` assumed.

The generic lemmas of the first section (whitening of a data vector whose law is Gaussian) are reused for Part 3.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Density
open AsymptoticStats (gLogLik gScore gInfo gInfo_apply gRem)
open scoped Matrix.Norms.L2Operator

/-! ### Whitening a Gaussian data vector (generic) -/

section DataWhitening

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

/-- The whitened data `B y` of a data vector `y : Ω → ℝ^k`. -/
noncomputable def wdata (B : Matrix (Fin k) (Fin k) ℝ) (y : Ω → Fin k → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
  toEuclideanCLM (𝕜 := ℝ) B (WithLp.toLp 2 (y ω))

lemma aemeasurable_wdata {μ : Measure Ω} {y : Ω → Fin k → ℝ} (hy : AEMeasurable y μ)
    (B : Matrix (Fin k) (Fin k) ℝ) : AEMeasurable (wdata B y) μ :=
  ((toEuclideanCLM (𝕜 := ℝ) B).continuous.measurable.comp (PiLp.continuous_toLp 2 _).measurable).comp_aemeasurable hy

/-- **Law of the whitened data**: if `y ~ N(0,S)` and `B S Bᵀ = I`, then `B y ~ N(0, I)`. -/
lemma map_wdata {μ : Measure Ω} {S B : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) {y : Ω → Fin k → ℝ}
    (hy : AEMeasurable y μ) (hmap : μ.map y = (multivariateGaussian 0 S).map WithLp.ofLp) (h : B * S * Bᵀ = 1) :
    μ.map (wdata B y) = multivariateGaussian 0 1 := by
  have hg : Measurable fun x : Fin k → ℝ => toEuclideanCLM (𝕜 := ℝ) B (WithLp.toLp 2 x) :=
    (toEuclideanCLM (𝕜 := ℝ) B).continuous.measurable.comp (PiLp.continuous_toLp 2 _).measurable
  have e1 : μ.map (wdata B y) = (μ.map y).map fun x => toEuclideanCLM (𝕜 := ℝ) B (WithLp.toLp 2 x) :=
    (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hy).symm
  rw [e1, hmap, Measure.map_map hg (PiLp.continuous_ofLp 2 _).measurable]
  have : ((fun x : Fin k → ℝ => toEuclideanCLM (𝕜 := ℝ) B (WithLp.toLp 2 x)) ∘ WithLp.ofLp) =
      toEuclideanCLM (𝕜 := ℝ) B := by funext v; rfl
  rw [this, map_multivariateGaussian _ _ hS.posSemidef, h]

/-- **Likelihood ratio of the data**: if `y ~ N(0,S₀)` (law `P₀`), `P₁ = N(0,S₁)` (both transported to `Fin k → ℝ`) and
`B S₀ Bᵀ = I`, then a.e. `log (dP₁/dP₀)(y) = log(φ_{BS₁Bᵀ}(By)/φ_I(By))`. -/
lemma ae_log_rnDeriv_data {μ : Measure Ω} {S₀ S₁ B : Matrix (Fin k) (Fin k) ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    {y : Ω → Fin k → ℝ} (hy : AEMeasurable y μ) (hmap : μ.map y = (multivariateGaussian 0 S₀).map WithLp.ofLp)
    (h : B * S₀ * Bᵀ = 1) :
    ∀ᵐ ω ∂μ, Real.log ((((multivariateGaussian 0 S₁).map WithLp.ofLp).rnDeriv
        ((multivariateGaussian 0 S₀).map WithLp.ofLp) (y ω)).toReal) =
      Real.log (mvGaussianPDFReal (B * S₁ * Bᵀ) (wdata B y ω) / mvGaussianPDFReal 1 (wdata B y ω)) := by
  set e : EuclideanSpace ℝ (Fin k) ≃ᵐ (Fin k → ℝ) := (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm
  have he : (⇑e : EuclideanSpace ℝ (Fin k) → Fin k → ℝ) = WithLp.ofLp := rfl
  have h1 := e.measurableEmbedding.rnDeriv_map (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₀)
  have h2 := rnDeriv_multivariateGaussian hS₀ hS₁
  have h3 : ∀ᵐ x ∂((multivariateGaussian 0 S₀).map WithLp.ofLp),
      (((multivariateGaussian 0 S₁).map WithLp.ofLp).rnDeriv
        ((multivariateGaussian 0 S₀).map WithLp.ofLp)) x =
      ENNReal.ofReal (mvGaussianPDFReal S₁ (WithLp.toLp 2 x) / mvGaussianPDFReal S₀ (WithLp.toLp 2 x)) := by
    rw [← he, e.measurableEmbedding.ae_map_iff]
    filter_upwards [h1, h2] with z hz1 hz2
    rw [he] at hz1
    rw [he, hz1, hz2]
  have h4 : ∀ᵐ x ∂(μ.map y), (((multivariateGaussian 0 S₁).map WithLp.ofLp).rnDeriv
        ((multivariateGaussian 0 S₀).map WithLp.ofLp)) x =
      ENNReal.ofReal (mvGaussianPDFReal S₁ (WithLp.toLp 2 x) / mvGaussianPDFReal S₀ (WithLp.toLp 2 x)) := by
    rw [hmap]; exact h3
  filter_upwards [ae_of_ae_map hy h4] with ω hω
  rw [hω, ENNReal.toReal_ofReal (div_pos (mvGaussianPDFReal_pos hS₁ _) (mvGaussianPDFReal_pos hS₀ _)).le,
    log_ratio_whiten hS₀ hS₁ h]
  rfl

/-- `quadForm (c • A) x = c * quadForm A x`. -/
lemma quadForm_smul (c : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    quadForm (c • A) x = c * quadForm A x := by
  simp [quadForm, smul_mulVec, dotProduct_smul]

/-- **Normalized score in whitened coordinates**: with `D = c • (BS'Bᵀ)` and `B S Bᵀ = I`,
`½(zᵀDz - tr D) = c · ½(yᵀS⁻¹S'S⁻¹y - tr(S⁻¹S'))` at `z = By`. -/
lemma scaled_score_whiten {S S' B : Matrix (Fin k) (Fin k) ℝ} (h : B * S * Bᵀ = 1) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) :
    (quadForm (c • (B * S' * Bᵀ)) (toEuclideanCLM (𝕜 := ℝ) B y) - (c • (B * S' * Bᵀ)).trace) / 2 =
      c * ((quadForm (S⁻¹ * S' * S⁻¹) y - (S⁻¹ * S').trace) / 2) := by
  rw [quadForm_smul, trace_smul, quadForm_whiten h, trace_whiten h, smul_eq_mul]
  ring

/-- **Normalized information in whitened coordinates**: `½tr((cₐBS'ₐBᵀ)(cᵦBS'ᵦBᵀ)) = cₐ · ½tr(S⁻¹S'ₐS⁻¹S'ᵦ) · cᵦ`. -/
lemma scaled_info_whiten {S S₁ S₂ B : Matrix (Fin k) (Fin k) ℝ} (h : B * S * Bᵀ = 1) (c₁ c₂ : ℝ) :
    ((c₁ • (B * S₁ * Bᵀ)) * (c₂ • (B * S₂ * Bᵀ))).trace / 2 =
      c₁ * ((S⁻¹ * S₁ * S⁻¹ * S₂).trace / 2) * c₂ := by
  rw [smul_mul_smul_comm, trace_smul, trace_whiten₂ h, smul_eq_mul]
  ring

end DataWhitening

/-! ### The Part 2 Gaussian model -/

section P2Defs

variable {q r : ℕ}

/-- **`M` is the paper's Gaussian model at the true nuisance** (`sec:lk-setting`), with covariances
`Sig n u = Σₙ(ϑ₀ + Δₙu, η₀)` (positive definite) and `dSig n a = ∂_{ϑₐ}Σₙ(ϑ₀, η₀)` (symmetric): the data are a.e.-measurable, the law of the data at
`(u,η₀)` is `N(0,Σₙ(u))`, the model's covariances at `η₀` are `Σₙ(u)` (`Sig_eq`, so `M.L` at `η₀` is the Gaussian
log-likelihood ratio for `Σₙ`), the normalized score at `(ϑ₀,η₀)` is a.e. `Δₙₐ·½(yᵀΣ⁻¹Σ'ₐΣ⁻¹y - tr(Σ⁻¹Σ'ₐ))` and the Fisher
information is `½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'ᵦ)` (`Σ = Σₙ(0)`). -/
structure P2IsCovAt (M : P2Model q r) (Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) : Prop where
  Sig_pd : ∀ n u, (Sig n u).PosDef
  dSig_symm : ∀ n a, (dSig n a)ᵀ = dSig n a
  data_meas : ∀ n, AEMeasurable (M.data n) (M.QM M.η0)
  Pn_eq : ∀ n u, M.Pn n u M.η0 = (multivariateGaussian 0 (Sig n u)).map WithLp.ofLp
  Sig_eq : ∀ n u, M.Sig n u M.η0 = Sig n u
  score_eq : ∀ n, M.score n 0 M.η0 =ᵐ[M.QM M.η0] fun ω => WithLp.toLp 2 fun a =>
    M.Δ n a * ((quadForm ((Sig n 0)⁻¹ * dSig n a * (Sig n 0)⁻¹) (WithLp.toLp 2 (M.data n ω)) -
      ((Sig n 0)⁻¹ * dSig n a).trace) / 2)
  Info_eq : ∀ n, M.Info n 0 M.η0 = Matrix.of fun a b => ((Sig n 0)⁻¹ * dSig n a * (Sig n 0)⁻¹ * dSig n b).trace / 2

variable (M : P2Model q r) (Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
  (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)

/-- Whitened data `zₙ = Σₙ(0)^{-1/2} yₙ`. -/
noncomputable def p2CovZ (n : ℕ) : M.Ω → EuclideanSpace ℝ (Fin (M.N n)) := wdata (invSqrt (Sig n 0)) (M.data n)

/-- Perturbations `Eₙ(v) = Σₙ(0)^{-1/2}Σₙ(v)Σₙ(0)^{-1/2} - I`. -/
noncomputable def p2CovE (n : ℕ) (v : Fin q → ℝ) : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  invSqrt (Sig n 0) * Sig n (WithLp.toLp 2 v) * (invSqrt (Sig n 0))ᵀ - 1

/-- Normalized derivative matrices `Dₙₐ = Δₙₐ Σₙ(0)^{-1/2}Σ'ₐΣₙ(0)^{-1/2}`. -/
noncomputable def p2CovD (n : ℕ) (a : Fin q) : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  M.Δ n a • (invSqrt (Sig n 0) * dSig n a * (invSqrt (Sig n 0))ᵀ)

variable {M Sig dSig}

/-- **Identification**: the Gaussian model is a whitened Gaussian model in the builder's sense. -/
theorem P2IsCovAt.isGaussian (h : P2IsCovAt M Sig dSig) :
    M.IsGaussian (p2CovZ M Sig) (p2CovE M Sig) (p2CovD M Sig dSig) := by
  have hw : ∀ n, invSqrt (Sig n 0) * Sig n 0 * (invSqrt (Sig n 0))ᵀ = 1 := fun n => invSqrt_whiten (h.Sig_pd n 0)
  have hmap : ∀ n, (M.QM M.η0).map (M.data n) = (multivariateGaussian 0 (Sig n 0)).map WithLp.ofLp := fun n => by
    rw [M.Q_data, h.Pn_eq]
  have hsymS : ∀ n u, (Sig n u)ᵀ = Sig n u := fun n u => by
    have := (h.Sig_pd n u).isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨fun n => aemeasurable_wdata (h.data_meas n) _,
    fun n => map_wdata (h.Sig_pd n 0) (h.data_meas n) (hmap n) (hw n),
    fun n u => ?_, fun n => ?_, fun n => ?_, fun n u => ?_, fun n a => ?_⟩
  · -- the log-likelihood ratio (pathwise)
    refine Eventually.of_forall fun ω => ?_
    show M.L n u M.η0 ω = _
    rw [P2Model.L, P2Model.logLikY, h.Sig_eq, h.Sig_eq, ← Real.log_div
      (mvGaussianPDFReal_pos (h.Sig_pd n u) _).ne' (mvGaussianPDFReal_pos (h.Sig_pd n 0) _).ne',
      log_ratio_whiten (h.Sig_pd n 0) (h.Sig_pd n u) (hw n), gLogLik, p2CovE]
    simp only [wdata]
    congr 3
    abel
  · -- the score
    filter_upwards [h.score_eq n] with ω hω
    show M.score n 0 M.η0 ω = _
    rw [hω]
    congr 1
    funext a
    simp only [gScore, p2CovD, p2CovZ, wdata]
    rw [scaled_score_whiten (hw n)]
  · -- the information
    ext a b
    rw [P2Model.Γn, P2norm_apply, h.Info_eq, gInfo_apply, p2CovD, p2CovD, scaled_info_whiten (hw n)]
    rfl
  · rw [p2CovE, transpose_sub, transpose_one, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      hsymS, Matrix.mul_assoc]
  · rw [p2CovD, transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, h.dSig_symm,
      Matrix.mul_assoc]

/-- **Conditions at the truth** for the Part 2 Gaussian model: (H1)–(H3) for `p2CovE`, `p2CovD` and `‖Dₙₐ‖_op → 0`. -/
structure P2GaussCond0 (M : P2Model q r) (Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) : Prop where
  lan : LANCond (p2CovE M Sig) (p2CovD M Sig dSig)
  hnorm : ∀ a, Tendsto (fun n => ‖p2CovD M Sig dSig n a‖) atTop (𝓝 0)

/-- **`P2LkMain.a` for the Gaussian model**: `M.LAN M.η0` from the matrix conditions (no premise needed). -/
theorem P2IsCovAt.lan (h : P2IsCovAt M Sig dSig) (h0 : P2GaussCond0 M Sig dSig) : M.LAN M.η0 :=
  h.isGaussian.lan h0.lan.h1 h0.lan.h2 h0.lan.h3 h0.hnorm

end P2Defs

/-- **The fields of `P2LkMain` not derived for Gaussian models**: `b_unif`, `b_onestep`, `c`, `d1`, `e`. -/
structure P2LkMainRest {q r : ℕ} (M : P2Model q r) (nobs : ℕ → ℝ) : Prop where
  b_unif : M.Local nobs → ∀ T : ℝ,
    (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ u : P2Vec q, ‖u‖ ≤ T ∧
      ε ≤ ‖M.score n u M.η0 ω - M.Z n M.η0 ω + P2act (M.Γn n M.η0) u‖}) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ u : P2Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P2norm (M.Δ n) (M.Info n u M.η0) - M.Γn n M.η0) i j| ≤ ε)
  b_onestep : M.Local nobs → ∀ (ηs : P2Vec r) (calU : ℕ → Set (P2Vec q)),
    (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
    M.HypC nobs ηs → ∀ (ut : ℕ → M.Ω → P2Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
      (T : ℕ → M.Ω → P2Vec q), P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat →
      M.IsOneStep ηs calU ut Ihat T → ∀ η, M.HypC nobs η → M.Expand T η
  c : ∀ η, M.HypC nobs η →
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
    M.LAN η ∧
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    (∀ ηs, M.HypC nobs ηs → ∀ T : ℕ → M.Ω → P2Vec q, M.Expand T ηs → M.Expand T η)
  d1 : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.L U H1 uh eh →
      M.Expand uh M.η0
  e : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.Lreml U H1 uh eh →
      M.Expand uh M.η0

section P2Main

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`P2LkMain` for the Gaussian model** from the matrix conditions and the remaining fields. -/
theorem p2LkMain_of_gaussian (h : P2IsCovAt M Sig dSig) (h0 : P2GaussCond0 M Sig dSig) {nobs : ℕ → ℝ}
    (hR : P2LkMainRest M nobs) : P2LkMain M nobs :=
  ⟨fun _ => h.lan h0, hR.b_unif, hR.b_onestep, hR.c, hR.d1, hR.e⟩

open P2Model P2Design in
/-- **`thm:nugget`** for the Gaussian model, with **no** field of `P2LkMain` assumed: LAN is derived from the
matrix conditions `P2GaussCond0`. Of the named hypotheses of `P2_thm_nugget` only `HypNuggetInfo` remains;
`HypNuggetLocal` (and `Γ.PosDef`) served only to supply the premise `M.Local nobs` of `P2LkMain.a`, which the Gaussian
derivation does not use (the paper's local hypotheses enter instead through `P2GaussCond0`). -/
theorem P2_thm_nugget_gauss (h : P2IsCovAt M Sig dSig) (h0 : P2GaussCond0 M Sig dSig) (D : P2Design M)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (hinfo : D.HypNuggetInfo) (hS : D.AssStd) (hC : D.AssCeps)
    (hJ : Tendsto (fun n => P2norm (M.Δ n) (D.Jeps n)) atTop (𝓝 Γ)) :
    Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) ∧ M.LAN M.η0 ∧
    (∀ u : P2Vec q, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
      (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P2qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ) := by
  have hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) :=
    P2_Gamma_tendsto M.Δ (fun n => M.Info n 0 M.η0) D.Jeps Γ (hinfo hS hC) hJ
  have hLAN := h.lan h0
  exact ⟨hΓn, hLAN, fun u => M.LAN_limit hLAN hΓn u, M.clt_of_LAN hLAN hΓn⟩

end P2Main

end MLEJets.Bridge
