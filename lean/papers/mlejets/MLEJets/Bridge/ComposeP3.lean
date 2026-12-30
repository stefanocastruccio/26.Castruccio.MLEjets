import MLEJets.Bridge.ComposeP2
import MLEJets.Bridge.IdentifyP3
import MLEJets.GaussianEAbstract

/-!
# Composition of the two bridges for the Part 3 skeleton (`P3LkMain`, fields `a` and `c`)

The Part 3 analogue of `ComposeP2`. The model `M : P3Model q r` is the paper's Gaussian model at `η₀`
(`P3IsCovAt M Sig dSig`, `IdentifyP3`); the paper's hypotheses in finite whitened form are `P3PaperHyp0` (at `η₀`)
and `P3PaperHypNuis` (hypotheses of (c) at `η`), with the same content as their Part 2 versions. The generic transfer
lemmas `lanCond_of_rep_gen`, `nuisConds_of_rep_gen` (with the consistency identity proved by uniqueness of
derivatives) give:

* `p3GaussCond0_of_paperHyps`: the conditions of field `a`;
* `p3GaussianNearEigen_of_paperHyps`: the conditions `P3Model.GaussianNearEigen` of field `c` (spectral,
  `W`-invariant form), given the **identification at `η`** (`P3IdentAt`: `M` is Gaussian at `η` in the builder's
  sense, `P3Model.IsGaussianAt`, with `W = Σ₀^{-1/2}Σ_η^{1/2}`, `E'`, `D'` the `η`-whitened perturbations and
  derivatives, and the data map `x ↦ Σ₀^{1/2}x`);
* `P3IsCovModel.identAt`: `P3IdentAt` at every `η` is **proved** from `P3IsCovModel` (`M` is the paper's Gaussian model
  at every nuisance value: laws, covariances, scores and information at `(ϑ₀,η)` given by the Gaussian formulas,
  score/information links), which replaces `P3IsCovAt` in the theorems using field `c`;
* `hcond_of_p3RepMatches`: the hypotheses `P3PaperHypNuis` at every `η` with `M.HypC nobs η`, from the link `P3RepMatches`
  between the skeleton's opaque atoms and `F` (as `P2RepMatches`); it replaces `hcond` in the theorems below;
* `p3LkMain_of_paperHyps`: `P3LkMain` from these and the remaining fields `b_unif`, `b_onestep`, `d1`, `e`
  (plus the absolute continuity `hac` of the library theorem `p3LkMain_c_of_gaussian_eigen`);
* the downstream theorems `P3_thm_lan_paper` (no field), `P3_thm_nuislan_paper` (no field).

**Moved**: `P3_thm_mle_paper`, `P3_thm_grid_b_paper`, `P3_thm_grid_d_paper` are in the leaf module
`MLEJets.DeriveP23Paper`, where the analysis inputs ((d3), Step 1, Step 2, `P3Model.InfoUnif`) are derived.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open AsymptoticStats (gLogLik gScore gInfo gInfo_apply gRem)
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

/-! ### Definitions -/

section P3Defs

variable {q r : ℕ} (M : P3Model q r) (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
  (SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
  (dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)

/-- `Wₙ(η) = Σₙ(0,η₀)^{-1/2}Σₙ(0,η)^{1/2}`. -/
noncomputable def p3W (η : P3Vec r) (n : ℕ) : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  invSqrt (Sig n 0) * (invSqrt (SigN n 0 η))⁻¹

/-- `E'ₙ(u) = Σ_η^{-1/2}Σₙ(u,η)Σ_η^{-1/2} - I`. -/
noncomputable def p3E' (η : P3Vec r) (n : ℕ) (v : Fin q → ℝ) : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  invSqrt (SigN n 0 η) * SigN n (WithLp.toLp 2 v) η * (invSqrt (SigN n 0 η))ᵀ - 1

/-- `D'ₙₐ = Σ_η^{-1/2}Σ'ₐ(η)Σ_η^{-1/2}`. -/
noncomputable def p3D' (η : P3Vec r) (n : ℕ) (a : Fin q) : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  invSqrt (SigN n 0 η) * dSigN n η a * (invSqrt (SigN n 0 η))ᵀ

/-- The data map `x ↦ Σₙ(0)^{1/2}x`. -/
noncomputable def p3G (n : ℕ) (x : EuclideanSpace ℝ (Fin (M.N n))) : Fin (M.N n) → ℝ :=
  WithLp.ofLp (toEuclideanCLM (𝕜 := ℝ) (invSqrt (Sig n 0))⁻¹ x)

end P3Defs

/-- **The paper's local hypotheses for Part 3, finite whitened form** (as `P2PaperHyp0`). -/
structure P3PaperHyp0 {q r : ℕ} (M : P3Model q r) (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (F : FinRep q (P3Vec r) M.N)
    (V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) : Prop where
  η₀_eq : F.η₀ = M.η0
  whitens : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = Sig n 0
  rep : ∀ n (u : Fin q → ℝ), (V n)⁻¹ * Sig n (WithLp.toLp 2 u) * ((V n)⁻¹)ᵀ = 1 + symMat (F.Φ n) (F.r n u F.η₀)
  deriv : ∀ n a, HasDerivAt (fun t : ℝ => Sig n (WithLp.toLp 2 (t • Pi.single a 1))) (M.Δ n a • dSig n a) 0
  loc : F.LocalM

/-- **The paper's hypotheses of `thm:lk-main`(c) at `η` for Part 3, finite whitened form** (as `P2PaperHypNuis`). -/
structure P3PaperHypNuis {q r : ℕ} (M : P3Model q r)
    (SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (F : FinRep q (P3Vec r) M.N)
    (V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (η : P3Vec r) : Prop where
  hypC : ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d : ℕ), F.HypCM lam w C₀ d η
  envE : ∀ᶠ n in atTop, F.Ept n 0 η
  rep : ∀ n (u : Fin q → ℝ), (V n)⁻¹ * SigN n (WithLp.toLp 2 u) η * ((V n)⁻¹)ᵀ = 1 + symMat (F.Φ n) (F.r n u η)
  deriv : ∀ n a, HasDerivAt (fun t : ℝ => SigN n (WithLp.toLp 2 (t • Pi.single a 1)) η) (dSigN n η a) 0
  pd : ∀ n, (SigN n 0 η).PosDef
  repB : ∃ (F' : FinRep q (P3Vec r) M.N) (V' : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ),
    (∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = SigN n 0 η) ∧
    (∀ n (u : Fin q → ℝ), (V' n)⁻¹ * SigN n (WithLp.toLp 2 u) η * ((V' n)⁻¹)ᵀ =
      1 + symMat (F'.Φ n) (F'.r n u F'.η₀)) ∧ F'.LocalM

/-- **Identification of the Part 3 model at `η`** (proved from `P3IsCovModel`, `P3IsCovModel.identAt`): `M` is Gaussian at `η` in the builder's sense
(`P3Model.IsGaussianAt`) with the `η₀`-whitened data `p3CovZ`, `D = p3CovD`, the data map `p3G`, `W = p3W`,
`E' = p3E'`, `D' = p3D'`. -/
def P3IdentAt {q r : ℕ} (M : P3Model q r) (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (η : P3Vec r) : Prop :=
  M.IsGaussianAt (p3CovZ M Sig) (p3CovD M Sig dSig) (p3G M Sig) η (p3W M Sig SigN η) (p3E' M SigN η)
    (p3D' M SigN dSigN η)

/-! ### The identification at a general `η`, proved from the Gaussian model at every nuisance value -/

/-- **The Part 3 model is the paper's Gaussian model at every nuisance value** (verbatim analogue of
`P2IsCovModel`): `P3IsCovAt` at `η₀`, and for every `η` the law of the data under `P_{ϑ₀,η}` is `N(0,Σₙ(0,η))`
(`SigN n u η = Σₙ(ϑ₀+Δₙu, η)` positive definite, `u`-derivatives `dSigN n η a` symmetric), the model's covariances are
`SigN` (`SigN_eq`; so the pathwise `Lₙ(u,η) - Lₙ(0,η)` is `log(φ_{Σₙ(u,η)}/φ_{Σₙ(0,η)})` of the data,
`P3IsCovModel.L_eqN`, proved), the score at `(ϑ₀,η)` has its Gaussian formula a.e. under `P_{ϑ₀,η}` and
`P_{ϑ₀,η₀}`, the score at `(ϑ₀,η₀)` has its formula a.e. under `P_{ϑ₀,η}`, the normalized information at `(ϑ₀,η)` is
`½tr(Σ_η⁻¹Σ'ₐΣ_η⁻¹Σ'ᵦ)`, and the score/information links `score_eqN`, `Info_eqN` at every `(u,η)` (as in
`P2IsCovModel`). -/
structure P3IsCovModel {q r : ℕ} (M : P3Model q r) (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) : Prop
    extends P3IsCovAt M Sig dSig where
  SigN_pd : ∀ n u η, (SigN n u η).PosDef
  dSigN_symm : ∀ n η a, (dSigN n η a)ᵀ = dSigN n η a
  data_measN : ∀ n η, AEMeasurable (M.data n) (M.QM η)
  Pn_eqN : ∀ n η, M.Pn n 0 η = (multivariateGaussian 0 (SigN n 0 η)).map WithLp.ofLp
  SigN_eq : ∀ n u η, M.Sig n u η = SigN n u η
  score_eqN : ∀ n (u : P3Vec q) η ω, M.score n u η ω =
    WithLp.toLp 2 fun a => deriv (fun t : ℝ => M.L n (u + t • EuclideanSpace.single a 1) η ω) 0
  Info_eqN : ∀ n (u : P3Vec q) η, P3norm (M.Δ n) (M.Info n u η) = Matrix.of fun a b =>
    ∫ y, deriv (fun t : ℝ => M.logLikY n (u + t • EuclideanSpace.single a 1) η y) 0 *
      deriv (fun t : ℝ => M.logLikY n (u + t • EuclideanSpace.single b 1) η y) 0 ∂(multivariateGaussian 0 (SigN n u η))
  scoreN : ∀ n η, M.score n 0 η =ᵐ[M.QM η] fun ω => WithLp.toLp 2 fun a =>
    (quadForm ((SigN n 0 η)⁻¹ * dSigN n η a * (SigN n 0 η)⁻¹) (WithLp.toLp 2 (M.data n ω)) -
      ((SigN n 0 η)⁻¹ * dSigN n η a).trace) / 2
  scoreN0 : ∀ n η, M.score n 0 η =ᵐ[M.QM M.η0] fun ω => WithLp.toLp 2 fun a =>
    (quadForm ((SigN n 0 η)⁻¹ * dSigN n η a * (SigN n 0 η)⁻¹) (WithLp.toLp 2 (M.data n ω)) -
      ((SigN n 0 η)⁻¹ * dSigN n η a).trace) / 2
  score0N : ∀ n η, M.score n 0 M.η0 =ᵐ[M.QM η] fun ω => WithLp.toLp 2 fun a =>
    M.Δ n a * ((quadForm ((Sig n 0)⁻¹ * dSig n a * (Sig n 0)⁻¹) (WithLp.toLp 2 (M.data n ω)) -
      ((Sig n 0)⁻¹ * dSig n a).trace) / 2)
  Γn_eqN : ∀ n η, M.Γn n η =
    Matrix.of fun a b => ((SigN n 0 η)⁻¹ * dSigN n η a * (SigN n 0 η)⁻¹ * dSigN n η b).trace / 2

section P3IdentAt

variable {q r : ℕ} {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

lemma measurable_p3G (n : ℕ) : Measurable (p3G M Sig n) :=
  (PiLp.continuous_ofLp 2 _).measurable.comp (toEuclideanCLM (𝕜 := ℝ) (invSqrt (Sig n 0))⁻¹).continuous.measurable

/-- The data map recovers the data from the whitened data: `p3G (p3CovZ ω) = y(ω)`. -/
lemma p3G_p3CovZ (hpd : ∀ n, (Sig n 0).PosDef) (n : ℕ) (ω : M.Ω) :
    p3G M Sig n (p3CovZ M Sig n ω) = M.data n ω := by
  simp only [p3G, p3CovZ, wdata]
  rw [AsymptoticStats.toEuclideanCLM_toEuclideanCLM, nonsing_inv_mul _ (isUnit_det_invSqrt (hpd n)), map_one]
  rfl

/-- **The rebased log-likelihood is the Gaussian log-likelihood ratio at `η`, pathwise** (proved from the definition
`P3Model.L` and the link `SigN_eq`): `Lₙ(u,η) - Lₙ(0,η) = log(φ_{Σₙ(u,η)}/φ_{Σₙ(0,η)})` of the data, for every `ω`. -/
theorem P3IsCovModel.L_eqN (h : P3IsCovModel M Sig dSig SigN dSigN) (n : ℕ) (u : P3Vec q) (η : P3Vec r) (ω : M.Ω) :
    M.L n u η ω - M.L n 0 η ω =
      Real.log (GaussianLean.Density.mvGaussianPDFReal (SigN n u η) (WithLp.toLp 2 (M.data n ω)) /
        GaussianLean.Density.mvGaussianPDFReal (SigN n 0 η) (WithLp.toLp 2 (M.data n ω))) := by
  simp only [P3Model.L, P3Model.logLikY, h.SigN_eq]
  rw [Real.log_div (GaussianLean.Density.mvGaussianPDFReal_pos (h.SigN_pd n u η) _).ne' (GaussianLean.Density.mvGaussianPDFReal_pos (h.SigN_pd n 0 η) _).ne']
  ring

/-- **`P3IdentAt` is proved** (as `P2IsCovModel.identAt`): the Gaussian model at every nuisance value is Gaussian at
every `η` in the builder's sense (`P3Model.IsGaussianAt`) with the data map `p3G`, `W = p3W`, `E' = p3E'`,
`D' = p3D'`. -/
theorem P3IsCovModel.identAt (h : P3IsCovModel M Sig dSig SigN dSigN) (η : P3Vec r) :
    P3IdentAt M Sig dSig SigN dSigN η := by
  have hB : ∀ n, IsUnit (invSqrt (Sig n 0)).det := fun n => isUnit_det_invSqrt (h.Sig_pd n 0)
  have hR : ∀ n, IsUnit (invSqrt (SigN n 0 η)).det := fun n => isUnit_det_invSqrt (h.SigN_pd n 0 η)
  have hw : ∀ n, invSqrt (Sig n 0) * Sig n 0 * (invSqrt (Sig n 0))ᵀ = 1 := fun n => invSqrt_whiten (h.Sig_pd n 0)
  have hwR : ∀ n, invSqrt (SigN n 0 η) * SigN n 0 η * (invSqrt (SigN n 0 η))ᵀ = 1 :=
    fun n => invSqrt_whiten (h.SigN_pd n 0 η)
  have hz : ∀ n ω, toEuclideanCLM (𝕜 := ℝ) (p3W M Sig SigN η n)⁻¹ (p3CovZ M Sig n ω) =
      wdata (invSqrt (SigN n 0 η)) (M.data n) ω := fun n ω => inv_apply_wdata (hB n) (hR n) _ ω
  have hsymS : ∀ n u, (SigN n u η)ᵀ = SigN n u η := fun n u => by
    have := (h.SigN_pd n u η).isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hsc : ∀ n (μ : Measure M.Ω), (M.score n 0 η =ᵐ[μ] fun ω => WithLp.toLp 2 fun a =>
      (quadForm ((SigN n 0 η)⁻¹ * dSigN n η a * (SigN n 0 η)⁻¹) (WithLp.toLp 2 (M.data n ω)) -
        ((SigN n 0 η)⁻¹ * dSigN n η a).trace) / 2) →
      M.Z n η =ᵐ[μ] fun ω => WithLp.toLp 2
        (gScore (p3D' M SigN dSigN η) n (toEuclideanCLM (𝕜 := ℝ) (p3W M Sig SigN η n)⁻¹ (p3CovZ M Sig n ω))) :=
    fun n μ hs => by
      filter_upwards [hs] with ω hω
      show M.score n 0 η ω = _
      rw [hω, hz]
      exact congrArg (WithLp.toLp 2) (score_whiten_gScore (hwR n) _ _ (fun _ => rfl) _)
  refine ⟨fun n => ?_, fun n => aemeasurable_wdata (h.data_measN n η) _, fun n => ?_, measurable_p3G,
    fun n => Eventually.of_forall fun ω => (p3G_p3CovZ (fun n => h.Sig_pd n 0) n ω).symm,
    fun n => Eventually.of_forall fun ω => (p3G_p3CovZ (fun n => h.Sig_pd n 0) n ω).symm,
    fun n u => ?_, fun n => hsc n _ (h.scoreN n η), fun n => hsc n _ (h.scoreN0 n η), fun n => ?_,
    fun n => ?_, fun n u => ?_, fun n a => ?_⟩
  · rw [p3W, det_mul, det_nonsing_inv]
    exact (hB n).mul (hR n).ringInverse
  · have hmap : (M.QM η).map (M.data n) = (multivariateGaussian 0 (SigN n 0 η)).map WithLp.ofLp := by
      rw [M.Q_data, h.Pn_eqN]
    rw [p3CovZ, map_wdata_gen (h.SigN_pd n 0 η) (h.data_measN n η) hmap,
      map_multivariateGaussian _ _ PosSemidef.one, Matrix.mul_one, p3W,
      whiten_change_mul_transpose (h.SigN_pd n 0 η)]
  · filter_upwards with ω
    rw [h.L_eqN, hz, log_ratio_whiten (h.SigN_pd n 0 η) (h.SigN_pd n u η) (hwR n), gLogLik, p3E']
    simp only [wdata]
    congr 3
    abel
  · filter_upwards [h.score0N n η] with ω hω
    show M.score n 0 M.η0 ω = _
    rw [hω]
    congr 1
    funext a
    simp only [gScore, p3CovD, p3CovZ, wdata]
    rw [scaled_score_whiten (hw n)]
  · rw [h.Γn_eqN]
    ext a b
    rw [gInfo_apply, p3D', p3D', ← trace_whiten₂ (hwR n)]
    rfl
  · rw [p3E', transpose_sub, transpose_one, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      hsymS, Matrix.mul_assoc]
  · rw [p3D', Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, h.dSigN_symm, Matrix.mul_assoc]

end P3IdentAt

/-! ### Fields `a` and `c` -/

section P3Main

variable {q r : ℕ} {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

lemma p3CovD_eq (n : ℕ) (a : Fin q) :
    p3CovD M Sig dSig n a = invSqrt (Sig n 0) * (M.Δ n a • dSig n a) * (invSqrt (Sig n 0))ᵀ := by
  rw [p3CovD, Matrix.mul_smul, Matrix.smul_mul]

/-- The Bridge's `P3IsGaussian` is the library's `P3Model.IsGaussian`. -/
lemma P3IsGaussian.toModel {m : ℕ → ℕ} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (h : P3IsGaussian M z E D) : M.IsGaussian z E D :=
  ⟨h.z_meas, h.law, h.L_eq, h.Z_eq, h.Γ_eq, h.E_symm, h.D_symm⟩

/-- **`P3GaussCond0` from the paper's local hypotheses** (conditions of field `a`, end to end). -/
theorem p3GaussCond0_of_paperHyps (hc : P3IsCovAt M Sig dSig) (h : P3PaperHyp0 M Sig dSig F V) :
    P3GaussCond0 M Sig dSig := by
  obtain ⟨hlan, hn⟩ := lanCond_of_rep_gen F (fun n u => Sig n (WithLp.toLp 2 u)) (fun n a => M.Δ n a • dSig n a)
    V (fun n => invSqrt (Sig n 0)) h.whitens h.rep (fun n => invSqrt_whiten (hc.Sig_pd n 0)) h.deriv h.loc
  have e : (fun n a => invSqrt (Sig n 0) * (M.Δ n a • dSig n a) * (invSqrt (Sig n 0))ᵀ) = p3CovD M Sig dSig := by
    funext n a; rw [p3CovD_eq]
  rw [e] at hlan
  exact ⟨hlan, fun a => (hn a).congr fun n => by rw [p3CovD_eq]⟩

/-- **The conditions of `P3LkMain.c` at `η` from the paper's hypotheses** (`P3Model.GaussianNearEigen`), given the
identification `P3IdentAt` at `η`. -/
theorem p3GaussianNearEigen_of_paperHyps (hc : P3IsCovAt M Sig dSig) (h0 : P3PaperHyp0 M Sig dSig F V)
    {η : P3Vec r} (hη : P3PaperHypNuis M SigN dSigN F V η) (hI : P3IdentAt M Sig dSig SigN dSigN η) :
    M.GaussianNearEigen (p3CovZ M Sig) (p3CovD M Sig dSig) η := by
  obtain ⟨lam, w, C₀, d, hC⟩ := hη.hypC
  obtain ⟨F', V', hV', hrep', hL'⟩ := hη.repB
  obtain ⟨hlan, hnD⟩ := lanCond_of_rep_gen F' (fun n u => SigN n (WithLp.toLp 2 u) η) (fun n a => dSigN n η a) V'
    (fun n => invSqrt (SigN n 0 η)) hV' hrep' (fun n => invSqrt_whiten (hη.pd n)) hη.deriv hL'
  obtain ⟨-, hspec, htrF, htrM, hshift, hΔ⟩ := nuisConds_of_rep_gen F hC (fun n u => Sig n (WithLp.toLp 2 u))
    (fun n u => SigN n (WithLp.toLp 2 u) η) (fun n a => M.Δ n a • dSig n a) (fun n a => dSigN n η a) V
    (fun n => invSqrt (Sig n 0)) (fun n => invSqrt (SigN n 0 η)) h0.whitens h0.rep hη.rep
    (fun n => invSqrt_whiten (hc.Sig_pd n 0)) (fun n => invSqrt_whiten (hη.pd n)) h0.deriv hη.deriv hη.envE
    (p3W M Sig SigN η) (p3D' M SigN dSigN η) (p3CovD M Sig dSig) (fun _ => rfl) (fun _ _ => rfl)
    (fun n a => p3CovD_eq n a)
  exact ⟨p3G M Sig, p3W M Sig SigN η, p3E' M SigN η, p3D' M SigN dSigN η,
    { toIsGaussianAt := hI
      h1 := hlan.h1
      h2 := hlan.h2
      hC := hlan.h3
      hnormD := hnD
      hspec := hspec
      htrF := htrF
      hΔinv := ⟨_, _, fun _ => rfl, fun _ _ => rfl, hΔ⟩
      htrM := htrM
      hshift := hshift }⟩

/-- **Field `c` of `P3LkMain` from the paper's hypotheses** (through `p3LkMain_c_of_gaussian_eigen`). -/
theorem p3LkMain_c_of_paperHyps (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    {nobs : ℕ → ℝ}
    (hcond : ∀ η, M.HypC nobs η → P3PaperHypNuis M SigN dSigN F V η)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs) :
    ∀ η, M.HypC nobs η →
      Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      P3MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
      M.LAN η ∧
      TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
      (∀ ηs, M.HypC nobs ηs → ∀ T : ℕ → M.Ω → P3Vec q, M.Expand T ηs → M.Expand T η) :=
  p3LkMain_c_of_gaussian_eigen hc.toP3IsCovAt.isGaussian.toModel
    (p3GaussCond0_of_paperHyps hc.toP3IsCovAt h0).lan.h3 nobs
    (fun η hH => p3GaussianNearEigen_of_paperHyps hc.toP3IsCovAt h0 (hcond η hH) (hc.identAt η)) hac

end P3Main

/-! ### The link between the skeleton's atoms and the finite representation -/

/-- **The Part 3 skeleton's atoms mean the finite matrix-form conditions** (verbatim analogue of `P2RepMatches`). The
skeleton's `P3Model` carries opaque atoms (`sigD`, `bessel`, `envL2`/`envL4`/`envSup`, `lowFreq`, `specLo`/`specHi`,
`envE`, `nuis1`, `baseB`), so `M.HypC nobs η` cannot by itself give `P3PaperHypNuis`. Each field reads one atom, or one
skeleton hypothesis, as its finite form for the representation `F` (local coordinates `u ↦ WithLp.toLp 2 u`):
* `sigD_eq`: `σ(∂_{u_a}R_{u,η})` is the restricted norm `‖diag(∂_{u_a}r_{u,η})Φ‖` ((F2), pointwise);
* `bessel`: (F3) at `n` is the Bessel bound for `F` (pointwise in `n`);
* `hf4`: (F4) for `M` gives (F4), envelope part, for `F` (aggregated: the atoms `envL2`, `envL4`, `envSup` become
  sums against `F.μ`);
* `envE`: (E) at a point is `F.Ept` at that point (pointwise);
* `specLo_le`, `le_specHi`: `specLo`/`specHi` at `(0,η)` bound the spectrum of `I + E_{0,η}` (pointwise);
* `nuis`: (F5) and the first-order bounds of (N) on `{0} × [η₀,η]` give `F.HF5`, `F.HN1seg` with a nuisance envelope
  `w` satisfying `F.HW` (aggregated, as in `RepMatches`);
* `bpt`: (B) at `η` gives (E) at `(0,η)` for `F` and a representation `F'` of `Σₙ(·,η)` with `F'.LocalM` and, as in
  `RepMatches.bpt` ((E) makes the symbols `C²`), continuous second `u`-derivatives `D2r` of `F'` at its base point on
  every ball `‖u‖ ≤ T` (eventually in `n`; what `RepC2At` needs for the score analysis of (b));
* `repN`, `derivN`: `F` represents the covariances `SigN n u η = Σₙ(ϑ₀+Δₙu, η)` at every `η` in the coordinates `Vₙ`
  of `η₀`, and `dSigN n η a` is their `u_a`-derivative (modelling facts, the analogue of `F.WhitensCov C.Sig V` and
  `C.IsDeriv` in `PaperHyp0`; not hypotheses of `HypC`). -/
structure P3RepMatches {q r : ℕ} (M : P3Model q r) (nobs : ℕ → ℝ)
    (SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (F : FinRep q (P3Vec r) M.N)
    (V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) : Prop where
  sigD_eq : ∀ n (u : Fin q → ℝ) η a, M.sigD n (WithLp.toLp 2 u) η a = sig (F.Φ n) (F.dr n a u η)
  bessel : ∀ n, M.bessel n → ∀ g : Fin (F.K n) → ℝ,
    ((diagonal g * F.Φ n)ᵀ * (diagonal g * F.Φ n)).trace ≤ ∑ j, g j ^ 2 * F.μ n j ∧
    (symMat (F.Φ n) (fun j => |g j|)).trace ≤ ∑ j, |g j| * F.μ n j
  hf4 : M.HypF4 nobs → F.HF4
  envE : ∀ n (u : Fin q → ℝ) η, M.envE n (WithLp.toLp 2 u) η → F.Ept n u η
  specLo_le : ∀ n η i, M.specLo n 0 η ≤ 1 + (symMat_isHermitian (F.Φ n) (F.r n 0 η)).eigenvalues i
  le_specHi : ∀ n η i, 1 + (symMat_isHermitian (F.Φ n) (F.r n 0 η)).eigenvalues i ≤ M.specHi n 0 η
  nuis : ∀ η, M.HypF5 → (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ M.η0 η, M.nuis1 n 0 η') →
    ∃ (lam : ∀ n, Fin (F.K n) → ℝ) (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ), F.HF5 lam C₀ d' ∧ F.HW w lam ∧ F.HN1seg w η
  bpt : ∀ η, M.baseB η → (∀ᶠ n in atTop, F.Ept n 0 η) ∧
    ∃ (F' : FinRep q (P3Vec r) M.N) (V' : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ),
      (∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = SigN n 0 η) ∧
      (∀ n (u : Fin q → ℝ), (V' n)⁻¹ * SigN n (WithLp.toLp 2 u) η * ((V' n)⁻¹)ᵀ =
        1 + symMat (F'.Φ n) (F'.r n u F'.η₀)) ∧ F'.LocalM ∧
      ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a j, ContinuousOn (fun u => F'.D2r n a u F'.η₀ j) (Metric.closedBall 0 T)
  repN : ∀ η n (u : Fin q → ℝ),
    (V n)⁻¹ * SigN n (WithLp.toLp 2 u) η * ((V n)⁻¹)ᵀ = 1 + symMat (F.Φ n) (F.r n u η)
  derivN : ∀ η n a, HasDerivAt (fun t : ℝ => SigN n (WithLp.toLp 2 (t • Pi.single a 1)) η) (dSigN n η a) 0

/-- **`hcond` is proved for Part 3**: under the link `P3RepMatches` (with `F.η₀ = η₀` and `Σₙ(0,η)` positive
definite), the skeleton's hypotheses of `thm:lk-main`(c) at `η` give `P3PaperHypNuis` at `η`. -/
theorem hcond_of_p3RepMatches {q r : ℕ} {M : P3Model q r} {nobs : ℕ → ℝ}
    {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
    {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hM : P3RepMatches M nobs SigN dSigN F V)
    (hη₀ : F.η₀ = M.η0) (hpd : ∀ n η, (SigN n 0 η).PosDef) :
    ∀ η, M.HypC nobs η → P3PaperHypNuis M SigN dSigN F V η := by
  rintro η ⟨⟨h2, h3, h4, hE⟩, h5, ⟨c, C', hc, hF1⟩, hN, hB⟩
  obtain ⟨K, hK0, hK⟩ := exists_norm_toLp_le q
  obtain ⟨lam, w, C₀, d', h5', hW, hN'⟩ := hM.nuis η h5 hN
  obtain ⟨hEη, F', V', hV', hrep', hL', -⟩ := hM.bpt η hB
  have hloc : F.LocalM := by
    refine ⟨fun T ε hε => ?_, h3.mono fun n hn => hM.bessel n hn, hM.hf4 h4, fun T => ?_⟩
    · filter_upwards [Filter.eventually_all.2 fun a => h2 (K * T) a ε hε] with n hn u hu η' hη' a
      rw [← hM.sigD_eq]
      exact hn a _ ((hK u).trans (mul_le_mul_of_nonneg_left hu hK0)) η' (by rwa [hη₀] at hη')
    · filter_upwards [hE (K * T)] with n hn u hu η' hη'
      refine hM.envE n u η' (hn _ ?_ η' (by rwa [hη₀] at hη'))
      show WithLp.toLp 2 u ∈ Metric.closedBall (0 : P3Vec q) (K * T)
      rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
      exact (hK u).trans (mul_le_mul_of_nonneg_left hu hK0)
  exact ⟨⟨lam, w, C₀, d', hloc, h5', hW, ⟨c, C', hc, hF1.mono fun n hn i =>
    ⟨hn.1.trans (hM.specLo_le n η i), (hM.le_specHi n η i).trans hn.2⟩⟩, hN'⟩, hEη, hM.repN η, hM.derivN η,
    fun n => hpd n η, ⟨F', V', hV', hrep', hL'⟩⟩

/-- **The fields of `P3LkMain` not derived from the paper's hypotheses**: `b_unif`, `b_onestep`, `d1`, `e`. -/
structure P3LkMainRestBDE {q r : ℕ} (M : P3Model q r) (nobs : ℕ → ℝ) : Prop where
  b_unif : M.Local nobs → ∀ T : ℝ,
    (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ u : P3Vec q, ‖u‖ ≤ T ∧
      ε ≤ ‖M.score n u M.η0 ω - M.Z n M.η0 ω + P3act (M.Γn n M.η0) u‖}) atTop (𝓝 0)) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P3norm (M.Δ n) (M.Info n u M.η0) - M.Γn n M.η0) i j| ≤ ε)
  b_onestep : M.Local nobs → ∀ (ηs : P3Vec r) (calU : ℕ → Set (P3Vec q)),
    (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n) →
    M.HypC nobs ηs → ∀ (ut : ℕ → M.Ω → P3Vec q) (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
      (T : ℕ → M.Ω → P3Vec q), P3OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat →
      M.IsOneStep ηs calU ut Ihat T → ∀ η, M.HypC nobs η → M.Expand T η
  d1 : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.L U H1 uh eh →
      M.Expand uh M.η0
  e : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.Lreml U H1 uh eh →
      M.Expand uh M.η0

/-! ### Downstream theorems -/

section P3Thms

open P3Model P3Grid

variable {q r : ℕ} {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`P3LkMain` from the paper's hypotheses** (fields `a`, `c` derived) and the remaining fields. -/
theorem p3LkMain_of_paperHyps (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    {nobs : ℕ → ℝ}
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hR : P3LkMainRestBDE M nobs) : P3LkMain M nobs :=
  ⟨fun _ => hc.toP3IsCovAt.lan (p3GaussCond0_of_paperHyps hc.toP3IsCovAt h0), hR.b_unif, hR.b_onestep,
    p3LkMain_c_of_paperHyps hc h0
      (hcond_of_p3RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η) hac, hR.d1, hR.e⟩

/-- **`thm:lan`/`thm:lanS`** from the paper's local hypotheses, no field of `P3LkMain` assumed. -/
theorem P3_thm_lan_paper (hc : P3IsCovAt M Sig dSig) (h0 : P3PaperHyp0 M Sig dSig F V) (G : P3Grid M)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hC2 : G.AssC2 Γ) :
    Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) ∧ M.Local nobs ∧ M.HypF5 ∧ M.baseB M.η0 ∧
    (∀ u : P3Vec q, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
      (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0)
      (multivariateGaussian 0 Γ) :=
  P3_thm_lan_gauss hc (p3GaussCond0_of_paperHyps hc h0) G nobs Γ hfold henv hinfo hloc hnorm hA hC1 hC2

/-- **`thm:nuislan`** from the paper's hypotheses, **no** field of `P3LkMain` assumed (fields `a`, `c` derived;
named hypotheses besides those of `P3_thm_nuislan`: `P3IsCovModel` (Gaussian model at every `η`, giving
`P3IdentAt`), and `hac`). -/
theorem P3_thm_nuislan_paper (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (G : P3Grid M)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) :
    ∀ η ∈ H,
      Tendsto (fun n => P3norm (M.Δ n) (G.Jw n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ) ∧ M.LAN η ∧
      TendstoInDistribution (fun n => M.Z n η) atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  intro η hη
  have hI := P3_thm_info G hfold henv hinfo hnorm hA hC1
  obtain ⟨hΓn, -⟩ := P3_thm_lan_paper hc.toP3IsCovAt h0 G nobs Γ hfold henv hinfo hloc hnorm hA hC1 hC2
  obtain ⟨hc1, hc2, -, hc4, -, -⟩ := p3LkMain_c_of_paperHyps hc h0
      (hcond_of_p3RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η) hac η (hnv hH η hη)
  have hIJ : Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) := by
    have := hc1.add hI
    rw [add_zero] at this
    refine this.congr fun n => ?_
    simp only [P3Model.Γn, P3norm_sub]; abel
  have hΓη : Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ) := by
    have := hc1.add hΓn
    rw [zero_add] at this
    exact this.congr fun n => by abel
  exact ⟨hwn hH η hη, hIJ, hΓη, hc4, M.clt_of_LAN hc4 hΓη, hc2⟩

end P3Thms

end MLEJets.Bridge
