import MLEJets.Bridge.P3MleL2Paper
import MLEJets.Bridge.L2InfoUnif

/-!
# Part 3: `thm:onestep`, `prop:uniform` (known smoothness, no nuisance) on the `L²` route

* `nuisCondEigen_base`: (c) at the base point `η₀` itself (`W = I`) from the (a)-conditions (H1)–(H3) and
  `‖Dₐ‖ → 0` (general);
* `P3IsCovModel.nuisCondEigen_of_gaussCond0`: the same from the Part 3 matrix conditions `P3GaussCond0`;
* `P3CovData.p3CovD_eq_Dw_toModel`: `p3CovD = Dw(η₀)` for the concrete model (`L²` analogue of `p3CovD_eq_Dw`;
  no representation needed: both are `Σₙ(0)^{-1/2}(Δₙₐ∂ₐΣ)Σₙ(0)^{-1/2}`);
* `P3FoldModelAB.l2RepN_D2r_contOn`: the `C²` of (E) for `l2RepN`: `u ↦ ∂ₐ∂r_u(x)` is continuous on balls, from
  the `C²` clause of Assumption B (`AssBC2.cont2`) through the fold (dominated lattice sum, `assAB_dom`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

section Base

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ}

/-- `W(η₀) = I`. -/
lemma CovData.W_base (C : CovData m q N) (n : ℕ) : C.W n C.η₀ = 1 :=
  Matrix.mul_nonsing_inv _ (C.isUnit_det_wh n C.η₀)

/-- **(c) at the base point** (`W = I`): `NuisCondEigen C C.η₀` from (H1)–(H3) and `‖Dₐ‖ → 0` at `η₀`. -/
theorem nuisCondEigen_base (C : CovData m q N)
    (hlan : LANCond (fun n u => C.Ew n C.η₀ u) (fun n a => C.Dw n C.η₀ a))
    (hnorm : ∀ a, Tendsto (fun n => ‖C.Dw n C.η₀ a‖) atTop (𝓝 0)) : NuisCondEigen C C.η₀ := by
  have hW := C.W_base
  refine ⟨hlan, ⟨1, 1, one_pos, Eventually.of_forall fun n x => ?_⟩, ⟨0, Eventually.of_forall fun n => ?_⟩,
    fun a => ?_, fun a => ?_, fun a => ?_, hnorm⟩
  · simp [hW]
  · simp [hW]
  · simp [hW]
  · simp [hW]
  · simp [hW]

end Base

section P3Gen

variable {q r : ℕ} {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- `p3CovE = Ew(η₀)`. -/
lemma P3IsCovModel.p3CovE_eq_Ew (hc : P3IsCovModel M Sig dSig SigN dSigN) :
    p3CovE M Sig = fun n u => hc.cov.Ew n hc.cov.η₀ u := by
  funext n u
  simp only [p3CovE, CovData.Ew, hc.wh_eq]
  rw [hc.Sig_eq_SigN n (WithLp.toLp 2 u)]
  rfl

/-- **`NuisCondEigen` at `η₀` from the Part 3 matrix conditions** `P3GaussCond0` (and `p3CovD = Dw(η₀)`). -/
theorem P3IsCovModel.nuisCondEigen_of_gaussCond0 (hc : P3IsCovModel M Sig dSig SigN dSigN)
    (hD : p3CovD M Sig dSig = fun n a => hc.cov.Dw n hc.cov.η₀ a) (h : P3GaussCond0 M Sig dSig) :
    NuisCondEigen hc.cov hc.cov.η₀ := by
  have hl := h.lan
  have hn := h.hnorm
  rw [hc.p3CovE_eq_Ew, hD] at hl
  rw [hD] at hn
  exact nuisCondEigen_base hc.cov hl hn

end P3Gen

namespace P3CovData

variable {q r : ℕ} (D : P3CovData q r) (A : P3Atoms q r D.N)

/-- **`p3CovD = Dw(η₀)` for the concrete model** (the `L²`-route analogue of `p3CovD_eq_Dw`). -/
lemma p3CovD_eq_Dw_toModel :
    p3CovD (D.toModel A) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) =
      fun n a => (D.isCovModel_toModel A).cov.Dw n (D.isCovModel_toModel A).cov.η₀ a := by
  funext n a
  unfold p3CovD CovData.Dw
  rw [(D.isCovModel_toModel A).wh_eq]
  show D.Δ n a • (invSqrt (D.Sig n 0 D.η0) * D.dSig n D.η0 a * (invSqrt (D.Sig n 0 D.η0))ᵀ) =
    invSqrt (D.Sig n 0 D.η0) * (D.Δ n a • D.dSig n D.η0 a) * (invSqrt (D.Sig n 0 D.η0))ᵀ
  rw [Matrix.mul_smul, Matrix.smul_mul]

end P3CovData

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- **The `C²` of (E) for `l2RepN`**: eventually, on every ball, `u ↦ ∂ₐ∂r_u(x)` (at `η₀`) is continuous, from the
`C²` clause of Assumption B through the fold (the lattice sum is dominated uniformly on `Θ'` by `assAB_dom`). -/
theorem l2RepN_D2r_contOn (hB : M.AssBC2) (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) (Cs T : ℝ) :
    ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => (M.l2RepN Cs).D2r n a u (M.l2RepN Cs).η₀ x)
      (Metric.closedBall 0 T) := by
  filter_upwards [ball_sub_Uc hΔ T] with n hn a x
  have hfold : ∀ b, ContinuousOn (fun u => foldSum (M.h n)
      (M.d2c (p3Loc M.θc (M.Δ n) u, M.η0) a b) (WithLp.ofLp x.1)) (M.Uc n) := fun b =>
    continuousOn_foldSumV_param (G := fun u ξ => M.d2c (p3Loc M.θc (M.Δ n) u, M.η0) a b ξ)
      (B := max 1 M.A * |M.C|) M.hAB.s_gt (M.hh n)
      (fun ξ => (hB.cont2 M.η0 a b ξ).comp (continuous_p3Loc _ _).continuousOn fun u hu => hu)
      (fun t ht ξ => by rw [Real.norm_eq_abs]; exact (assAB_dom M.hABc ht ξ).2.2 a b) _
  have hg : ContinuousOn (fun u => ∑ b, (M.Δ n a * M.Δ n b * foldSum (M.h n)
      (M.d2c (p3Loc M.θc (M.Δ n) u, M.η0) a b) (WithLp.ofLp x.1) / M.Zc n (WithLp.ofLp x.1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) b) (M.Uc n) :=
    continuousOn_finsetSum _ fun b _ =>
      (((continuousOn_const.mul (hfold b)).div_const _).smul continuousOn_const)
  refine (hg.mono hn).congr fun u hu => ?_
  show M.D2rC n a u M.η0 x = _
  unfold D2rC
  rw [M.ptS_eq (hn hu)]
  rfl

/-- **The ingredients of `thm:onestep` / `prop:uniform` (known smoothness, no nuisance), `L²` route**: the local
hypotheses and (c) at `η₀`, `Γₙ → Γ`, the CLT for `Zₙ`, the local score condition of (b) (`ScoreCubeWithin`, from
`L2Rep.scoreUnifHS` with `NuisCondEigen` at `η₀` from `P3GaussCond0` and the `C²` of (E) from `l2RepN_D2r_contOn`) and
the uniform information approximation (`L2Rep.infoField_unif`, `P3IsCovModel.infoMatches`), from the hypotheses of
`thm:lan` on the `L²` route (`P3_thm_lan_paper_AB`). -/
theorem onestep_ingredients_noNuis (M : P3FoldModelAB q 0 d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q 0 M.N) (hB : M.AssBC2) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    P.Local nobs ∧ P.HypC nobs P.η0 ∧ Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) ∧
    TendstoInDistribution (fun n => P.Z n P.η0) atTop id (fun _ => P.QM P.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) ∧
    (∀ ηs, P.HypC nobs ηs → P.ScoreCubeWithin
      (p3CovZ P fun n u => M'.toFoldCov.toCovData.Sig n u M'.toFoldCov.toCovData.η0)
      (p3CovD P (fun n u => M'.toFoldCov.toCovData.Sig n u M'.toFoldCov.toCovData.η0)
        fun n a => M'.toFoldCov.toCovData.dSig n M'.toFoldCov.toCovData.η0 a) ηs (q + 2)) ∧
    (∀ ηs, P.HypC nobs ηs → P.InfoUnif ηs) := by
  intro M' P
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  obtain ⟨hΓn, hPP, hF1, hL, h5, hb, -, hclt⟩ := P3_thm_lan_paper_AB M hq hN (M'.nuisAtomsH M'.Uθ Set.univ A) hB
    hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
  have hG := hc.toP3IsCovAt.isGaussian.toModel
  have hLM : (M'.l2RepN (max M'.CbAB 1)).LocalM :=
    l2RepN_localM (M'.l2RepEnvC_localM hB hDd hDd0 hgrid' hAω hfω hfω' le_rfl hES) hΔs
  have hW : (M'.l2RepN (max M'.CbAB 1)).WhitensAt hc.cov.Sig M'.sqrtW :=
    L2Rep.whitensAt_of_whitensCov (l2RepN_whitens _)
  have hR := l2RepN_reg (M := M') (max M'.CbAB 1)
  have hdv : hc.cov.IsDeriv := M'.toFoldCov.toCovData.toCovData_isDeriv
  have h0 := p3PaperHyp0L2_paper (M := M') (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A) hB hDd hDd0 hgrid'
    hAω hfω hfω' hES
  have hD := P3CovData.p3CovD_eq_Dw_toModel M'.toFoldCov.toCovData (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
  have hη : NuisCondEigen hc.cov hc.cov.η₀ :=
    hc.nuisCondEigen_of_gaussCond0 hD (p3GaussCond0_of_repMat hc.toP3IsCovAt h0)
  have hc1 : ∀ i j, Tendsto (fun n => hc.cov.info n (M'.l2RepN (max M'.CbAB 1)).η₀ i j -
      hc.cov.info n hc.cov.η₀ i j) atTop (𝓝 0) := fun i j =>
    tendsto_const_nhds.congr fun n => (sub_self (hc.cov.info n hc.cov.η₀ i j)).symm
  have hscore : ∀ ηs, P.HypC nobs ηs → P.ScoreCubeWithin
      (p3CovZ P fun n u => M'.toFoldCov.toCovData.Sig n u M'.toFoldCov.toCovData.η0)
      (p3CovD P (fun n u => M'.toFoldCov.toCovData.Sig n u M'.toFoldCov.toCovData.η0)
        fun n a => M'.toFoldCov.toCovData.dSig n M'.toFoldCov.toCovData.η0 a) ηs (q + 2) := by
    intro ηs _
    rw [p3Vec0_eq ηs P.η0]
    exact p3ScoreCubeWithin_of_exper hc hD (L2Rep.scoreUnifHS hc.cov.isCovExper_toExper hdv hW hLM hR
      (fun T => l2RepN_D2r_contOn (M := M') hB hΔs _ T) hη hc1).toWithin
  have hinfo : ∀ ηs, P.HypC nobs ηs → P.InfoUnif ηs := by
    intro ηs _ T' ε hε
    rw [p3Vec0_eq ηs P.η0]
    filter_upwards [L2Rep.infoField_unif hdv hW hLM hR hc1 T' ε hε] with n hn u hu i j
    rw [hc.infoMatches n u P.η0, show P.Γn n P.η0 = hc.cov.info n hc.cov.η₀ from hc.Γn_eq_info n P.η0]
    exact hn u.ofLp ((norm_le_norm_toLp u.ofLp).trans (by simpa using hu)) i j
  have hθ0 : (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ 0) (0 : P3Vec q).ofLp), M'.η0) ∈ M'.Θ' := by
    have e : p3Loc M'.θc (M'.Δ 0) (0 : P3Vec q).ofLp = M'.θc := by
      ext b; simp [p3Loc]
    rw [e]; exact M'.mem0
  have hHC : P.HypC nobs P.η0 := by
    obtain ⟨c1, C1, hc1', hev⟩ := hF1
    refine ⟨hL, h5, ⟨c1, C1, hc1', ?_⟩, Eventually.of_forall fun n η' _ => ?_, hb⟩
    · filter_upwards [hev, hPP.calU_ball 0] with n hn h0n
      exact ⟨(hn 0 (h0n (Metric.mem_closedBall_self le_rfl)) P.η0 rfl).1,
        (hn 0 (h0n (Metric.mem_closedBall_self le_rfl)) P.η0 rfl).2.1⟩
    · rw [p3Vec0_eq η' M'.η0]
      have e : p3Loc M'.θc (M'.Δ n) (0 : P3Vec q).ofLp = M'.θc := by ext b; simp [p3Loc]
      have hm : (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) (0 : P3Vec q).ofLp), M'.η0) ∈ M'.Θ' := by
        rw [e]; exact M'.mem0
      exact ⟨⟨hm, Set.mem_univ _, hm⟩, M'.mem0⟩
  exact ⟨hL, hHC, hΓn, hclt, hscore, hinfo⟩

/-- **`thm:onestep` (known smoothness, no nuisance), `L²` route, for an admissible `Î`.** Folded model `M` without
nuisance (`r = 0`) with the hypotheses of `thm:lan` on the `L²` route (`P3_thm_lan_paper_AB`: Assumptions A–C, the
design, `h → 0`, no noise coordinate), the paper's norming `Δ_h = diag(J_h)^{-1/2}` and atoms read on
`l2RepN (max C_b 1)`. For convex `𝒰ₙ` containing every ball eventually, a pilot `ũ = Δₙ⁻¹(θ̃-θ₀) = O_P(1)` under
`P₀`, any `Î` with `Δₙ(Î - Iₙ(ũ))Δₙ → 0` in probability, the one-step estimator `T = ũ + (ΔÎΔ)⁻¹Δ∇ℓₙ(ũ)` satisfies
`T = Γₙ⁻¹Zₙ + o_P(1)` and, if measurable, `T ⇒ N(0,Γ⁻¹)`. Route: `p3LkMain_b_onestep_of_gaussian_within` with the
score part `L2Rep.scoreUnifHS` (`NuisCondEigen` at `η₀` from `P3GaussCond0`, `C²` from `l2RepN_D2r_contOn`), the
information part `L2Rep.infoField_unif`, `P3IsCovModel.infoMatches`. -/
theorem P3_thm_onestep_noNuis_adm (M : P3FoldModelAB q 0 d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q 0 M.N) (hB : M.AssBC2) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    ∀ (calU : ℕ → Set (P3Vec q)), (∀ n, Convex ℝ (calU n)) →
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n) →
      ∀ (ut : ℕ → P.Ω → P3Vec q) (Ihat : ℕ → P.Ω → Matrix (Fin q) (Fin q) ℝ) (T : ℕ → P.Ω → P3Vec q),
        P3OP (P.QM P.η0) ut → P.AdmissibleI P.η0 ut Ihat → P.IsOneStep P.η0 calU ut Ihat T →
        P.Expand T P.η0 ∧ ((∀ n, AEMeasurable (T n) (P.QM P.η0)) →
          TendstoInDistribution T atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro M' P calU hconv hballs ut Ihat T hpilot hadm hT
  obtain ⟨hL, hHC, hΓn, hclt, hscore, hinfo⟩ := onestep_ingredients_noNuis M hq hN A hB hd hDm hDd hDd0 hDf hgrid
    hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
  have htr : ∀ η, P.HypC nobs η → ∀ T' : ℕ → P.Ω → P3Vec q, P.Expand T' P.η0 → P.Expand T' η :=
    fun η _ T' h => by rwa [p3Vec0_eq η P.η0]
  have hexp := p3LkMain_b_onestep_of_gaussian_within hc.toP3IsCovAt.isGaussian.toModel nobs hscore hinfo htr hL
    P.η0 calU hconv hballs hHC ut Ihat T hpilot hadm hT P.η0 hHC
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩

end P3FoldModelAB

end MLEJets.Bridge
