import MLEJets.Bridge.GridJointRemlProf50e

/-!
# `thm:jointbeta` for REML and profile ML: the concrete model of covariance data

REML and profile counterparts of `covData_jointbeta` (`GridMaternJointNuis`): for the concrete model
`D.toModel A` of any `P3CovData D` with the REML atoms of contrasts `Aₙ` spanning `ker Xₙᵀ`
(`P3CovData.remlModel`), joint maximisation of the REML / profile criterion over `Uₙ × H₁`. Discharged:
`P3IsCovAt`, `P3CovLik`, the REML path, the REML / profile far bound from the far link (`farBound_reml`,
`farBound_prof`, contrasts over the far-link covariance data), and the contiguity of the contrast laws at the comparison
point from the contiguity of the data laws (`contig_map_of_p3Contig`).

* `contig_map_of_p3Contig` (general): contiguity of laws on `ℝ^{Nₙ}` passes to their images under measurable maps.
* `P3CovData.remlModel`, `P3CovData.contrast_law`, `P3CovData.remlModel_contig`.
* **`covData_jointbeta_reml`**, **`covData_jointbeta_prof`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton GaussianLean.Density
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **Contiguity passes to image laws** (all sets, through measurable hulls): if `P ◁`-relation `P3Contig P Q` holds
on `ℝ^{Nₙ}` and `μₙ = Pₙ ∘ gₙ⁻¹`, `νₙ = Qₙ ∘ gₙ⁻¹`, then `Contig μ ν`. -/
theorem contig_map_of_p3Contig {N : ℕ → ℕ} {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    {P Q : ∀ n, Measure (Fin (N n) → ℝ)} (h : P3Contig P Q) (g : ∀ n, (Fin (N n) → ℝ) → Y n)
    (hg : ∀ n, Measurable (g n)) {μ ν : ∀ n, Measure (Y n)} (hμ : ∀ n, μ n = (P n).map (g n))
    (hν : ∀ n, ν n = (Q n).map (g n)) : AsymptoticStats.Contig μ ν := by
  intro B hB
  have hTm : ∀ n, MeasurableSet (toMeasurable (μ n) (B n)) := fun n => measurableSet_toMeasurable _ _
  have h1 : Tendsto (fun n => P n (g n ⁻¹' toMeasurable (μ n) (B n))) atTop (𝓝 0) := by
    refine hB.congr fun n => (measure_toMeasurable (B n)).symm.trans
      ((congrArg (fun m : Measure (Y n) => m (toMeasurable (μ n) (B n))) (hμ n)).trans
        (Measure.map_apply (hg n) (hTm n)))
  have h2 := h (fun n => g n ⁻¹' toMeasurable (μ n) (B n)) (fun n => hg n (hTm n)) h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun n => ?_
  calc ν n (B n) ≤ ν n (toMeasurable (μ n) (B n)) := measure_mono (subset_toMeasurable _ _)
    _ = Q n (g n ⁻¹' toMeasurable (μ n) (B n)) := by rw [hν n, Measure.map_apply (hg n) (hTm n)]

variable {q r : ℕ}

namespace P3CovData

variable (D : P3CovData q r)

/-- **The concrete model with REML atoms** of contrasts `Aₙ` spanning `ker Xₙᵀ` (`Xₙ` injective, `kₙ + r₀ = Nₙ`). -/
abbrev remlModel (A0 : P3Atoms q r D.N) {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (D.N n)) (Fin r₀) ℝ)
    (hX : ∀ n, Function.Injective (X n).mulVec) (Ac : ∀ n, Matrix (Fin (D.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = D.N n) :
    P3Model q r :=
  D.toModel (A0.withReml D.toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))

/-- The contrast law at `(0,η)`: the image of `N(0, Σₙ(0,η))` under `y ↦ Aₙᵀy` is `N(0, AₙᵀΣₙ(0,η)Aₙ)`. -/
lemma contrast_law {k : ℕ → ℕ} (Ac : ∀ n, Matrix (Fin (D.N n)) (Fin (k n)) ℝ)
    (hAinj : ∀ n, Function.Injective (Ac n).mulVec) (n : ℕ) (η : P3Vec r) :
    multivariateGaussian 0 ((contrCov D.toCovData Ac hAinj).Sig n 0 η) =
      ((multivariateGaussian 0 (D.Sig n 0 η)).map WithLp.ofLp).map
        (fun x : Fin (D.N n) → ℝ => AsymptoticStats.matCLM (Ac n)ᵀ (WithLp.toLp 2 x)) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have e2 : (fun x : Fin (D.N n) → ℝ => AsymptoticStats.matCLM (Ac n)ᵀ (WithLp.toLp 2 x)) ∘ WithLp.ofLp =
      AsymptoticStats.matCLM (Ac n)ᵀ := by funext x; simp
  rw [e2, AsymptoticStats.map_multivariateGaussian_rect _ _ (D.Sig_pd n 0 η).posSemidef, map_zero,
    transpose_transpose]
  rfl

end P3CovData

section Joint

open P3Model P3Grid

variable {d : ℕ} {iβ : Fin q} {Lh : ℕ → ℝ} {h : ℕ → ℝ}
  {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}
  {Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)} {Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs : ℝ}

set_option maxHeartbeats 1600000 in
/-- **`thm:jointbeta` for REML, concrete model of covariance data** (REML counterpart of `covData_jointbeta`):
the model `D.remlModel A0 X hX Ac hspan hk` (REML atoms of contrasts `Aₙ` spanning `ker Xₙᵀ`). Hypotheses: the `L²`
links and `L2RemlSide` (in place of `hsup/hkl/htail`), the grid/near-link inputs and the far link of
`covData_jointbeta`, and contiguity `P_{0,η₀} ◁ P_{0,η₁}` of the data laws at the comparison point. Discharged: the
covariance-model identities, the REML path, the REML far bound (`farBound_reml`) and the contrast-law contiguity.
Every exact REML maximiser over `Uₙ × H₁` expands and is `⇒ N(0,Γ⁻¹)`. -/
theorem covData_jointbeta_reml (D : P3CovData q r) (A0 : P3Atoms q r D.N) {r₀ : ℕ} {k : ℕ → ℕ}
    (X : ∀ n, Matrix (Fin (D.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (D.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = D.N n)
    (nobs : ℕ → ℝ) {Xs : Type*} [MeasurableSpace Xs] {R : L2Rep q (P3Vec r) D.N Xs}
    {V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
    (hM : P3RepMatchesL2 (D.remlModel A0 X hX Ac hspan hk) nobs D.toCovData R V)
    (hA : P3AllMatchesL2 (D.remlModel A0 X hX Ac hspan hk) D.toCovData R)
    (hR : P3RegMatchesL2 (D.remlModel A0 X hX Ac hspan hk) R) (hS : L2RemlSide R)
    (G : P3Grid (D.remlModel A0 X hX Ac hspan hk)) (U calU : ℕ → Set (P3Vec q))
    (LN : P3GridNearLink G iβ Lh U) (LK : P3GridKLink G h fu) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓn : Tendsto (fun n => (D.remlModel A0 X hX Ac hspan hk).Γn n D.η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hL : (D.remlModel A0 X hX Ac hspan hk).Local nobs) (hF5 : (D.remlModel A0 X hX Ac hspan hk).HypF5)
    (hclt : TendstoInDistribution (fun n => (D.remlModel A0 X hX Ac hspan hk).Z n D.η0) atTop id
      (fun _ => (D.remlModel A0 X hX Ac hspan hk).QM D.η0) (multivariateGaussian 0 Γ))
    (H H1 : Set (P3Vec r)) (η₁ : P3Vec r)
    (hP : (D.remlModel A0 X hX Ac hspan hk).HypP calU U H H)
    (hglob : G.HypGlobalVerif nobs (P3near (D.remlModel A0 X hX Ac hspan hk) iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near (D.remlModel A0 X hX Ac hspan hk) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear (D.remlModel A0 X hX Ac hspan hk) iβ Lh U)
    (hlow : P3PcKLowerFrom G h fu (fun n u => D.Sig n u D.η0)
      (p3mbar (D.remlModel A0 X hX Ac hspan hk).Δ Mh Cs) (P3near (D.remlModel A0 X hX Ac hspan hk) iβ Lh 1 U))
    (hspec : P3PcKSpec G (fun n u => D.Sig n u D.η0) (P3near (D.remlModel A0 X hX Ac hspan hk) iβ Lh 1 U))
    {N' : Type*} (LF : P3GridFarLinkN G iβ Lh U H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hH : H = {D.η0} ∨ (G.AssH H ∧ G.AssH2)) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hη₁ : η₁ ∈ H1)
    (hmc : P3Contig (fun n => (D.remlModel A0 X hX Ac hspan hk).Pn n 0 η₁)
      (fun n => (D.remlModel A0 X hX Ac hspan hk).Pn n 0 D.η0)) :
    ∀ uh eh, (D.remlModel A0 X hX Ac hspan hk).IsMax (D.remlModel A0 X hX Ac hspan hk).Lreml U H1 uh eh →
      (D.remlModel A0 X hX Ac hspan hk).Expand uh D.η0 ∧
      ((∀ n, AEMeasurable (uh n) ((D.remlModel A0 X hX Ac hspan hk).QM D.η0)) →
        TendstoInDistribution uh atTop id (fun _ => (D.remlModel A0 X hX Ac hspan hk).QM D.η0)
          (multivariateGaussian 0 Γ⁻¹)) := by
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n =>
    contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  have hc := D.isCovModel_toModel (A0.withReml D.toCovData Ac hAinj)
  have hCv : P3CovLik (D.remlModel A0 X hX Ac hspan hk) D.toCovData := hc.covLik
  have hpath : P3RemlPath (D.remlModel A0 X hX Ac hspan hk) D.toCovData Ac hAinj := by intro n u η ω; rfl
  -- the far bound
  let DF : MLEJets.MeanE.MeanData (D.remlModel A0 X hX Ac hspan hk).N q N' r₀ :=
    { C := LF.C
      k := k
      Mx := X
      A := Ac
      AM := fun n => contrasts_kill_regressors (X n) (Ac n) (hspan n)
      A_inj := hAinj
      M_inj := hX
      card := hk }
  have hLr : ∀ n (p : P3Vec q × P3Vec r) (ω : (D.remlModel A0 X hX Ac hspan hk).Ω), (D.remlModel A0 X hX Ac hspan hk).Lreml n p.1 p.2 ω =
      Real.log (mvGaussianPDFReal (DF.contrastCov.Sig n (LF.φ n p).1 (LF.φ n p).2)
          (AsymptoticStats.matCLM (DF.A n)ᵀ (WithLp.toLp 2 ((D.remlModel A0 X hX Ac hspan hk).data n ω))) /
        mvGaussianPDFReal (DF.contrastCov.Sig n 0 DF.contrastCov.η₀)
          (AsymptoticStats.matCLM (DF.A n)ᵀ (WithLp.toLp 2 ((D.remlModel A0 X hX Ac hspan hk).data n ω)))) := by
    intro n p ω
    have h1 : D.toCovData.Sig n p.1.ofLp p.2 = LF.C.Sig n (LF.φ n p).1 (LF.φ n p).2 := LF.hφ n p
    have h2 : D.toCovData.Sig n 0 D.toCovData.η₀ = LF.C.Sig n 0 LF.C.η₀ := LF.hbase n
    show (contrCov D.toCovData Ac hAinj).logLik n p.1.ofLp p.2 _ = _
    simp only [CovData.logLik, contrCov, MLEJets.MeanE.MeanData.contrastCov, h1, h2]
    rfl
  have hfarR := LF.farBound_reml hc.toP3IsCovAt DF rfl hLr hAu hband 1 le_rfl
  -- contiguity of the contrast laws
  have hcontig : AsymptoticStats.Contig (fun n => multivariateGaussian 0 ((contrCov D.toCovData Ac hAinj).Sig n 0 η₁))
      (fun n => multivariateGaussian 0 ((contrCov D.toCovData Ac hAinj).Sig n 0 (D.remlModel A0 X hX Ac hspan hk).η0)) :=
    contig_map_of_p3Contig hmc (fun n x => AsymptoticStats.matCLM (Ac n)ᵀ (WithLp.toLp 2 x)) (fun n => by fun_prop)
      (fun n => D.contrast_law Ac hAinj n η₁) (fun n => D.contrast_law Ac hAinj n D.η0)
  exact P3_thm_jointbeta_reml_lan_dN hc.toP3IsCovAt hCv nobs hM hA hR hS Ac hAinj hk hpath G U calU LN LK hΓn hΓ
    hL hF5 hclt H H1 η₁ hP hglob hsymb hCs henv hraw hlow hspec hfarR hAu hKiii hH hH1 hcl hη₁ hcontig

set_option maxHeartbeats 1600000 in
/-- **`thm:jointbeta` for the profile likelihood, concrete model of covariance data** (profile counterpart of
`covData_jointbeta`; hypotheses of `covData_jointbeta_reml` plus envelopes uniformly small, `hMenv`):
the model `D.remlModel A0 X hX Ac hspan hk` (REML atoms of contrasts `Aₙ` spanning `ker Xₙᵀ`). Hypotheses: the `L²`
links and `L2RemlSide` (in place of `hsup/hkl/htail`), the grid/near-link inputs and the far link of
`covData_jointbeta`, and contiguity `P_{0,η₀} ◁ P_{0,η₁}` of the data laws at the comparison point. Discharged: the
covariance-model identities, the REML path, the REML far bound (`farBound_reml`) and the contrast-law contiguity.
Every exact REML maximiser over `Uₙ × H₁` expands and is `⇒ N(0,Γ⁻¹)`. -/
theorem covData_jointbeta_prof (D : P3CovData q r) (A0 : P3Atoms q r D.N) {r₀ : ℕ} {k : ℕ → ℕ}
    (X : ∀ n, Matrix (Fin (D.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (D.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = D.N n)
    (nobs : ℕ → ℝ) {Xs : Type*} [MeasurableSpace Xs] {R : L2Rep q (P3Vec r) D.N Xs}
    {V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
    (hM : P3RepMatchesL2 (D.remlModel A0 X hX Ac hspan hk) nobs D.toCovData R V)
    (hA : P3AllMatchesL2 (D.remlModel A0 X hX Ac hspan hk) D.toCovData R)
    (hR : P3RegMatchesL2 (D.remlModel A0 X hX Ac hspan hk) R) (hS : L2RemlSide R)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, R.M n a x ≤ ε)
    (G : P3Grid (D.remlModel A0 X hX Ac hspan hk)) (U calU : ℕ → Set (P3Vec q))
    (LN : P3GridNearLink G iβ Lh U) (LK : P3GridKLink G h fu) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓn : Tendsto (fun n => (D.remlModel A0 X hX Ac hspan hk).Γn n D.η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hL : (D.remlModel A0 X hX Ac hspan hk).Local nobs) (hF5 : (D.remlModel A0 X hX Ac hspan hk).HypF5)
    (hclt : TendstoInDistribution (fun n => (D.remlModel A0 X hX Ac hspan hk).Z n D.η0) atTop id
      (fun _ => (D.remlModel A0 X hX Ac hspan hk).QM D.η0) (multivariateGaussian 0 Γ))
    (H H1 : Set (P3Vec r)) (η₁ : P3Vec r)
    (hP : (D.remlModel A0 X hX Ac hspan hk).HypP calU U H H)
    (hglob : G.HypGlobalVerif nobs (P3near (D.remlModel A0 X hX Ac hspan hk) iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near (D.remlModel A0 X hX Ac hspan hk) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear (D.remlModel A0 X hX Ac hspan hk) iβ Lh U)
    (hlow : P3PcKLowerFrom G h fu (fun n u => D.Sig n u D.η0)
      (p3mbar (D.remlModel A0 X hX Ac hspan hk).Δ Mh Cs) (P3near (D.remlModel A0 X hX Ac hspan hk) iβ Lh 1 U))
    (hspec : P3PcKSpec G (fun n u => D.Sig n u D.η0) (P3near (D.remlModel A0 X hX Ac hspan hk) iβ Lh 1 U))
    {N' : Type*} (LF : P3GridFarLinkN G iβ Lh U H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hH : H = {D.η0} ∨ (G.AssH H ∧ G.AssH2)) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hη₁ : η₁ ∈ H1)
    (hmc : P3Contig (fun n => (D.remlModel A0 X hX Ac hspan hk).Pn n 0 η₁)
      (fun n => (D.remlModel A0 X hX Ac hspan hk).Pn n 0 D.η0)) :
    ∀ uh eh, (D.remlModel A0 X hX Ac hspan hk).IsMax
        (p3Lpr (M := D.remlModel A0 X hX Ac hspan hk) (meanDataOfSpan D.toCovData X hX Ac hspan hk)) U H1 uh eh →
      (D.remlModel A0 X hX Ac hspan hk).Expand uh D.η0 ∧
      ((∀ n, AEMeasurable (uh n) ((D.remlModel A0 X hX Ac hspan hk).QM D.η0)) →
        TendstoInDistribution uh atTop id (fun _ => (D.remlModel A0 X hX Ac hspan hk).QM D.η0)
          (multivariateGaussian 0 Γ⁻¹)) := by
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n =>
    contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  have hc := D.isCovModel_toModel (A0.withReml D.toCovData Ac hAinj)
  have hCv : P3CovLik (D.remlModel A0 X hX Ac hspan hk) D.toCovData := hc.covLik
  have hpath : P3RemlPath (D.remlModel A0 X hX Ac hspan hk) D.toCovData Ac hAinj := by intro n u η ω; rfl
  -- the far bound
  let DF : MLEJets.MeanE.MeanData (D.remlModel A0 X hX Ac hspan hk).N q N' r₀ :=
    { C := LF.C
      k := k
      Mx := X
      A := Ac
      AM := fun n => contrasts_kill_regressors (X n) (Ac n) (hspan n)
      A_inj := hAinj
      M_inj := hX
      card := hk }
  have hLr : ∀ n (p : P3Vec q × P3Vec r) (ω : (D.remlModel A0 X hX Ac hspan hk).Ω), (D.remlModel A0 X hX Ac hspan hk).Lreml n p.1 p.2 ω =
      Real.log (mvGaussianPDFReal (DF.contrastCov.Sig n (LF.φ n p).1 (LF.φ n p).2)
          (AsymptoticStats.matCLM (DF.A n)ᵀ (WithLp.toLp 2 ((D.remlModel A0 X hX Ac hspan hk).data n ω))) /
        mvGaussianPDFReal (DF.contrastCov.Sig n 0 DF.contrastCov.η₀)
          (AsymptoticStats.matCLM (DF.A n)ᵀ (WithLp.toLp 2 ((D.remlModel A0 X hX Ac hspan hk).data n ω)))) := by
    intro n p ω
    have h1 : D.toCovData.Sig n p.1.ofLp p.2 = LF.C.Sig n (LF.φ n p).1 (LF.φ n p).2 := LF.hφ n p
    have h2 : D.toCovData.Sig n 0 D.toCovData.η₀ = LF.C.Sig n 0 LF.C.η₀ := LF.hbase n
    show (contrCov D.toCovData Ac hAinj).logLik n p.1.ofLp p.2 _ = _
    simp only [CovData.logLik, contrCov, MLEJets.MeanE.MeanData.contrastCov, h1, h2]
    rfl
  have hpath' : P3RemlPath (D.remlModel A0 X hX Ac hspan hk) (meanDataOfSpan D.toCovData X hX Ac hspan hk).C
      (meanDataOfSpan D.toCovData X hX Ac hspan hk).A (meanDataOfSpan D.toCovData X hX Ac hspan hk).A_inj := by
    intro n u η ω; rfl
  have hLik : ∀ n (p : P3Vec q × P3Vec r) (ω : (D.remlModel A0 X hX Ac hspan hk).Ω),
      p3Lpr (M := D.remlModel A0 X hX Ac hspan hk) (meanDataOfSpan D.toCovData X hX Ac hspan hk) n p.1 p.2 ω ≤
        (D.remlModel A0 X hX Ac hspan hk).Lreml n p.1 p.2 ω + DF.Dpr n (LF.φ n p).1 (LF.φ n p).2 := by
    intro n p ω
    refine le_of_eq ((p3Lpr_eq (M := D.remlModel A0 X hX Ac hspan hk) _ hpath' n p.1 p.2 ω).trans ?_)
    have h1 : (meanDataOfSpan D.toCovData X hX Ac hspan hk).C.Sig n p.1.ofLp p.2 =
        DF.C.Sig n (LF.φ n p).1 (LF.φ n p).2 := LF.hφ n p
    have h2 : (meanDataOfSpan D.toCovData X hX Ac hspan hk).C.Sig n 0
        (meanDataOfSpan D.toCovData X hX Ac hspan hk).C.η₀ = DF.C.Sig n 0 DF.C.η₀ := LF.hbase n
    have hx : (meanDataOfSpan D.toCovData X hX Ac hspan hk).Mx = DF.Mx := rfl
    congr 1
    unfold MLEJets.MeanE.MeanData.Dpr
    rw [h1, h2, hx]
  have hfarP := LF.farBound_prof hc.toP3IsCovAt DF rfl hLr hLik hAu hband 1 le_rfl
  -- contiguity of the contrast laws
  have hcontig : AsymptoticStats.Contig (fun n => multivariateGaussian 0 ((contrCov D.toCovData Ac hAinj).Sig n 0 η₁))
      (fun n => multivariateGaussian 0 ((contrCov D.toCovData Ac hAinj).Sig n 0 (D.remlModel A0 X hX Ac hspan hk).η0)) :=
    contig_map_of_p3Contig hmc (fun n x => AsymptoticStats.matCLM (Ac n)ᵀ (WithLp.toLp 2 x)) (fun n => by fun_prop)
      (fun n => D.contrast_law Ac hAinj n η₁) (fun n => D.contrast_law Ac hAinj n D.η0)
  exact P3_thm_jointbeta_prof_lan_dN hc.toP3IsCovAt (meanDataOfSpan D.toCovData X hX Ac hspan hk) hCv nobs hM hA hR
    hS hpath' hMenv G U calU LN LK hΓn hΓ hL hF5 hclt H H1 η₁ hP hglob hsymb hCs henv hraw hlow hspec hfarP hAu hKiii
    hH hH1 hcl hη₁ hcontig

end Joint

end MLEJets.Bridge
