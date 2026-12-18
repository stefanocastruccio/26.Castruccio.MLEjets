import MLEJets.Bridge.IdentifyP2
import MLEJets.Skeleton.Part3

/-!
# Part 3 skeleton: the Gaussian model identified, `P3LkMain.a` derived

The Part 3 analogue of `MLEJets.GaussianP2` and `MLEJets.Bridge.IdentifyP2`, for `P3Model` (`MLEJets.Skeleton.Part3`,
whose experiment interface is a copy of Part 2's):

* `P3IsGaussian M z E D`: the whitened Gaussian model (verbatim analogue of `P2Model.IsGaussian`), and
  `P3IsGaussian.lan`: `M.LAN M.η0` under (H1)–(H3) and `‖Dₙₐ‖_op → 0` (same proof as `P2Model.IsGaussian.lan`, via
  `AsymptoticStats.convP_gLogLik_sub` and `AsymptoticStats.tendstoInDistribution_gScore_comp`);
* `P3IsCovAt M Sig dSig`: `M` is the paper's Gaussian model at `η₀`; `P3IsCovAt.isGaussian`: identification with
  whitened data `Σₙ(0)^{-1/2}y` (generic lemmas of `IdentifyP2`: `map_wdata`; the log-likelihood identity pathwise, `log_ratio_whiten`);
* `P3LkMainRest`, `p3LkMain_of_gaussian`; `P3_thm_lan_gauss`: `thm:lan`/`thm:lanS` with no field of `P3LkMain`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Density
open AsymptoticStats (gLogLik gScore gInfo gInfo_apply gRem convP_gLogLik_sub tendstoInDistribution_gScore_comp
  convP_const_iff_tendstoInMeasure)
open scoped Matrix.Norms.L2Operator

section P3Gaussian

variable {q r : ℕ}

/-- A Part 3 model is a **whitened Gaussian model at `η₀`** (verbatim analogue of `P2Model.IsGaussian`). -/
structure P3IsGaussian (M : P3Model q r) {m : ℕ → ℕ} (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n)))
    (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop where
  z_meas : ∀ n, AEMeasurable (z n) (M.QM M.η0)
  law : ∀ n, (M.QM M.η0).map (z n) = multivariateGaussian 0 1
  L_eq : ∀ n (u : P3Vec q), ∀ᵐ ω ∂M.QM M.η0, M.L n u M.η0 ω = gLogLik E n (WithLp.ofLp u) (z n ω)
  Z_eq : ∀ n, M.Z n M.η0 =ᵐ[M.QM M.η0] fun ω => WithLp.toLp 2 (gScore D n (z n ω))
  Γ_eq : ∀ n, M.Γn n M.η0 = gInfo D n
  E_symm : ∀ n u, (E n u)ᵀ = E n u
  D_symm : ∀ n a, (D n a)ᵀ = D n a

lemma inner_sub_P3qf {m : ℕ → ℕ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (u : P3Vec q) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (m n))) :
    inner ℝ u (WithLp.toLp 2 (gScore D n x)) - 1 / 2 * P3qf (gInfo D n) u =
      WithLp.ofLp u ⬝ᵥ gScore D n x - (WithLp.ofLp u ⬝ᵥ (gInfo D n *ᵥ WithLp.ofLp u)) / 2 := by
  simp only [PiLp.inner_apply, P3qf, dotProduct, RCLike.inner_apply, conj_trivial]
  ring_nf
  simp [mul_comm]
  ring

variable {M : P3Model q r} {m : ℕ → ℕ} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **LAN at `η₀`** for a whitened Gaussian Part 3 model under (H1)–(H3) and `‖Dₙₐ‖_op → 0`. -/
theorem P3IsGaussian.lan (hG : P3IsGaussian M z E D) (h : LANCond E D)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) : M.LAN M.η0 := by
  refine ⟨fun u hu => ?_, fun φ Γ hφ hΓ => ?_⟩
  · obtain ⟨T, hT⟩ := hu
    set v : ℕ → Fin q → ℝ := fun n => WithLp.ofLp (u n) with hv
    have hvT : ∃ T, ∀ n, ‖v n‖ ≤ T := ⟨T, fun n => (norm_ofLp_le_P2Vec (u n)).trans (hT n)⟩
    have hconv := convP_gLogLik_sub hG.D_symm hG.E_symm hvT (h.h1 v hvT) (h.h2 v hvT) h.h3
    have hP : (fun n => (M.QM M.η0).map (z n)) = fun n => multivariateGaussian 0 1 := funext hG.law
    rw [← hP] at hconv
    have hpull := convP_comp_of_map (M.QM M.η0) hG.z_meas hconv
    have hfin := hpull.congr_abs (X := fun n ω => M.L n (u n) M.η0 ω - M.L n 0 M.η0 ω -
          (inner ℝ (u n) (M.Z n M.η0 ω) - (1 / 2) * P3qf (M.Γn n M.η0) (u n))) <|
      Eventually.of_forall fun n => by
        filter_upwards [hG.L_eq n (u n), hG.Z_eq n] with ω hL hZ
        rw [hL, hZ, M.L_base, hG.Γ_eq, inner_sub_P3qf, sub_zero]
    exact (convP_const_iff_tendstoInMeasure _ _).1 hfin
  · have hΓ' : Tendsto (fun k => gInfo D (φ k)) atTop (𝓝 Γ) := by
      simpa only [hG.Γ_eq] using hΓ
    have h1 := tendstoInDistribution_gScore_comp D hG.D_symm hnorm h.h3 hφ hΓ'
      (HasLaw.id (μ := multivariateGaussian 0 Γ))
    have h' := tendstoInDistribution_comp_of_map_eq (μ := M.QM M.η0) (z := fun k => z (φ k))
      (fun k => hG.z_meas (φ k)) (fun k => hG.law (φ k)) h1
    exact tendstoInDistribution_congr_ae (fun k => (hG.Z_eq (φ k)).symm) h'

end P3Gaussian

/-! ### The Part 3 Gaussian model -/

section P3Defs

variable {q r : ℕ}

/-- **`M` is the paper's Gaussian model at the true nuisance** (as `P2IsCovAt`). -/
structure P3IsCovAt (M : P3Model q r) (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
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

variable (M : P3Model q r) (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
  (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)

/-- Whitened data `zₙ = Σₙ(0)^{-1/2} yₙ`. -/
noncomputable def p3CovZ (n : ℕ) : M.Ω → EuclideanSpace ℝ (Fin (M.N n)) := wdata (invSqrt (Sig n 0)) (M.data n)

/-- Perturbations `Eₙ(v) = Σₙ(0)^{-1/2}Σₙ(v)Σₙ(0)^{-1/2} - I`. -/
noncomputable def p3CovE (n : ℕ) (v : Fin q → ℝ) : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  invSqrt (Sig n 0) * Sig n (WithLp.toLp 2 v) * (invSqrt (Sig n 0))ᵀ - 1

/-- Normalized derivative matrices `Dₙₐ = Δₙₐ Σₙ(0)^{-1/2}Σ'ₐΣₙ(0)^{-1/2}`. -/
noncomputable def p3CovD (n : ℕ) (a : Fin q) : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  M.Δ n a • (invSqrt (Sig n 0) * dSig n a * (invSqrt (Sig n 0))ᵀ)

variable {M Sig dSig}

/-- **Identification**: the Part 3 Gaussian model is a whitened Gaussian model. -/
theorem P3IsCovAt.isGaussian (h : P3IsCovAt M Sig dSig) :
    P3IsGaussian M (p3CovZ M Sig) (p3CovE M Sig) (p3CovD M Sig dSig) := by
  have hw : ∀ n, invSqrt (Sig n 0) * Sig n 0 * (invSqrt (Sig n 0))ᵀ = 1 := fun n => invSqrt_whiten (h.Sig_pd n 0)
  have hmap : ∀ n, (M.QM M.η0).map (M.data n) = (multivariateGaussian 0 (Sig n 0)).map WithLp.ofLp := fun n => by
    rw [M.Q_data, h.Pn_eq]
  have hsymS : ∀ n u, (Sig n u)ᵀ = Sig n u := fun n u => by
    have := (h.Sig_pd n u).isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨fun n => aemeasurable_wdata (h.data_meas n) _,
    fun n => map_wdata (h.Sig_pd n 0) (h.data_meas n) (hmap n) (hw n),
    fun n u => ?_, fun n => ?_, fun n => ?_, fun n u => ?_, fun n a => ?_⟩
  · refine Eventually.of_forall fun ω => ?_
    show M.L n u M.η0 ω = _
    rw [P3Model.L, P3Model.logLikY, h.Sig_eq, h.Sig_eq, ← Real.log_div
      (mvGaussianPDFReal_pos (h.Sig_pd n u) _).ne' (mvGaussianPDFReal_pos (h.Sig_pd n 0) _).ne',
      log_ratio_whiten (h.Sig_pd n 0) (h.Sig_pd n u) (hw n), gLogLik, p3CovE]
    simp only [wdata]
    congr 3
    abel
  · filter_upwards [h.score_eq n] with ω hω
    show M.score n 0 M.η0 ω = _
    rw [hω]
    congr 1
    funext a
    simp only [gScore, p3CovD, p3CovZ, wdata]
    rw [scaled_score_whiten (hw n)]
  · ext a b
    rw [P3Model.Γn, P3norm_apply, h.Info_eq, gInfo_apply, p3CovD, p3CovD, scaled_info_whiten (hw n)]
    rfl
  · rw [p3CovE, transpose_sub, transpose_one, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      hsymS, Matrix.mul_assoc]
  · rw [p3CovD, transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, h.dSig_symm,
      Matrix.mul_assoc]

/-- **Conditions at the truth** for the Part 3 Gaussian model: (H1)–(H3) for `p3CovE`, `p3CovD`, `‖Dₙₐ‖_op → 0`. -/
structure P3GaussCond0 (M : P3Model q r) (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) : Prop where
  lan : LANCond (p3CovE M Sig) (p3CovD M Sig dSig)
  hnorm : ∀ a, Tendsto (fun n => ‖p3CovD M Sig dSig n a‖) atTop (𝓝 0)

/-- **`P3LkMain.a` for the Gaussian model**: `M.LAN M.η0` from the matrix conditions. -/
theorem P3IsCovAt.lan (h : P3IsCovAt M Sig dSig) (h0 : P3GaussCond0 M Sig dSig) : M.LAN M.η0 :=
  h.isGaussian.lan h0.lan h0.hnorm

end P3Defs

/-- **The fields of `P3LkMain` not derived for Gaussian models**: `b_unif`, `b_onestep`, `c`, `d1`, `e`. -/
structure P3LkMainRest {q r : ℕ} (M : P3Model q r) (nobs : ℕ → ℝ) : Prop where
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
  c : ∀ η, M.HypC nobs η →
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    P3MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
    M.LAN η ∧
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    (∀ ηs, M.HypC nobs ηs → ∀ T : ℕ → M.Ω → P3Vec q, M.Expand T ηs → M.Expand T η)
  d1 : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.L U H1 uh eh →
      M.Expand uh M.η0
  e : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.Lreml U H1 uh eh →
      M.Expand uh M.η0

section P3Main

variable {q r : ℕ} {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`P3LkMain` for the Gaussian model** from the matrix conditions and the remaining fields. -/
theorem p3LkMain_of_gaussian (h : P3IsCovAt M Sig dSig) (h0 : P3GaussCond0 M Sig dSig) {nobs : ℕ → ℝ}
    (hR : P3LkMainRest M nobs) : P3LkMain M nobs :=
  ⟨fun _ => h.lan h0, hR.b_unif, hR.b_onestep, hR.c, hR.d1, hR.e⟩

open P3Model P3Grid in
/-- **`thm:lan`** (and **`thm:lanS`**) for the Gaussian model, with **no** field of `P3LkMain` assumed (LAN from the
matrix conditions `P3GaussCond0`); the other named hypotheses of `P3_thm_lan` remain. -/
theorem P3_thm_lan_gauss (h : P3IsCovAt M Sig dSig) (h0 : P3GaussCond0 M Sig dSig) (G : P3Grid M) (nobs : ℕ → ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (hfold : G.HypFold) (henv : G.HypPcEnv) (hinfo : G.HypPcInfo)
    (hloc : G.HypPcLocal nobs Γ) (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) :
    Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) ∧ M.Local nobs ∧ M.HypF5 ∧ M.baseB M.η0 ∧
    (∀ u : P3Vec q, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
      (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0)
      (multivariateGaussian 0 Γ) := by
  have hI := P3_thm_info G hfold henv hinfo hnorm hA hC1
  have hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) :=
    P3_Gamma_tendsto M.Δ (fun n => M.Info n 0 M.η0) (fun n => G.Jw n 0 M.η0) Γ hI hC2.1
  obtain ⟨hL, hF5, hB⟩ := hloc hA hC1 hC2 hΓn
  have hLAN := h.lan h0
  exact ⟨hΓn, hL, hF5, hB, fun u => M.LAN_limit hLAN hΓn u, M.clt_of_LAN hLAN hΓn⟩

end P3Main

end MLEJets.Bridge
