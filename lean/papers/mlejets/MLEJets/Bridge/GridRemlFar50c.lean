import MLEJets.GridTaper.CorFarGridAContrast50c
import MLEJets.Bridge.ComposePart3FarLinkN
import MLEJets.Bridge.P3RemlNuisL2

/-!
# The far bound for the REML criterion on grids (stage-dependent coordinates)

The global step of `thm:globalmle` (unknown smoothness) excludes the far region with the far bound of the data
(`P3FarBound`, `cor:far`(a) on grids through `P3GridFarLinkN`). For REML the criterion is the contrast log-likelihood
ratio; its far bound follows from `lem:far-contrast` along the same block data (`cor_far_grid_a_contrast`).

* `P3FarBoundLik`: the far bound for any criterion `Lik`.
* `max_in_near_lik`: `P3Model.max_in_near` for any criterion `Lik` (general).
* `p3FarBoundLik_of_farDensProb`: transport of a density far bound for a covariance model `C'` reached from a
  statistic `zₙ` of the data with law `N(0, C'.Σₙ(0,ν₀))` (general).
* `lreml_base`: the REML criterion vanishes at `(0, η₀)` (`P3RemlPath`).
* `contrast_law`: the law of the contrasts `Aₙᵀyₙ` under `P₀`.
* **`P3GridFarLinkN.farBound_reml`**: from a far link `L` (the data of `cor:far`(a) on grids) and contrasts `Aₙ` of a
  `MeanData` over `L.C` agreeing with the REML path of the model: the REML far bound on `P3far M iβ Lh C₀ U H`.

All general. No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton GaussianLean.Density
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r : ℕ}

/-- The far bound for a criterion `Lik`: `P₀(∃ p ∈ farₙ, Likₙ(p) ≥ -K) → 0` for every `K`. -/
def P3FarBoundLik (M : P3Model q r) (Lik : ℕ → P3Vec q → P3Vec r → M.Ω → ℝ)
    (far : ℕ → Set (P3Vec q × P3Vec r)) : Prop :=
  ∀ K : ℝ, Tendsto (fun n => M.QM M.η0 {ω | ∃ p ∈ far n, -K ≤ Lik n p.1 p.2 ω}) atTop (𝓝 0)

/-- **`max_in_near` for any criterion**: an asymptotic maximiser of `Lik` over `Uₙ × H₁` lies in the near region with
probability tending to one, given the far bound for `Lik` and lower tightness of `Lik` at a comparison point. -/
theorem max_in_near_lik (M : P3Model q r) {Lik : ℕ → P3Vec q → P3Vec r → M.Ω → ℝ} {U Unear : ℕ → Set (P3Vec q)}
    {H1 : Set (P3Vec r)} {far : ℕ → Set (P3Vec q × P3Vec r)} {uh : ℕ → M.Ω → P3Vec q} {eh : ℕ → M.Ω → P3Vec r}
    {ηc : P3Vec r} (hcov : ∀ n, ∀ u ∈ U n, u ∉ Unear n → ∀ η ∈ H1, (u, η) ∈ far n)
    (h0 : ∀ᶠ n in atTop, (0 : P3Vec q) ∈ U n) (hηc : ηc ∈ H1)
    (hfar : P3FarBoundLik M Lik far) (hcmp : P3LowerTight (M.QM M.η0) (fun n ω => Lik n 0 ηc ω))
    (hmax : M.IsAsMax Lik U H1 uh eh) :
    Tendsto (fun n => M.QM M.η0 {ω | uh n ω ∉ Unear n}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * 3 ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · have hp := ENNReal.toReal_pos hε.ne' h
      refine ⟨ε.toReal / 3, by positivity, ?_⟩
      have e1 : ENNReal.ofReal (ε.toReal / 3) * 3 = ENNReal.ofReal (ε.toReal / 3 * 3) := by
        rw [ENNReal.ofReal_mul (by positivity)]; simp
      rw [e1, div_mul_cancel₀ _ (by norm_num), ENNReal.ofReal_toReal h]
  obtain ⟨K, hK⟩ := hcmp δ hδ
  have hf := (ENNReal.tendsto_nhds_zero.mp (hfar K)) (ENNReal.ofReal δ) (by simpa using hδ)
  have hm := (ENNReal.tendsto_nhds_zero.mp hmax) (ENNReal.ofReal δ) (by simpa using hδ)
  filter_upwards [hK, hf, hm, h0] with n hKn hfn hmn h0n
  have hsub : {ω | uh n ω ∉ Unear n} ⊆
      {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H1 ∧ ∀ u ∈ U n, ∀ η ∈ H1, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω)}
        ∪ {ω | ∃ p ∈ far n, -K ≤ Lik n p.1 p.2 ω} ∪ {ω | Lik n 0 ηc ω < -K} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    by_cases hA : uh n ω ∈ U n ∧ eh n ω ∈ H1 ∧ ∀ u ∈ U n, ∀ η ∈ H1, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω
    · by_cases hB : Lik n 0 ηc ω < -K
      · exact Or.inr hB
      · refine Or.inl (Or.inr ⟨(uh n ω, eh n ω), hcov n _ hA.1 hω _ hA.2.1, ?_⟩)
        push Not at hB
        exact hB.trans (hA.2.2 0 h0n ηc hηc)
    · exact Or.inl (Or.inl hA)
  calc M.QM M.η0 {ω | uh n ω ∉ Unear n}
      ≤ M.QM M.η0 _ + M.QM M.η0 _ + M.QM M.η0 _ :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ := by gcongr
    _ = ENNReal.ofReal δ * 3 := by ring
    _ ≤ ε := hδε

/-- **Transport of a density far bound to a criterion** (general): if `Likₙ(p)` is the Gaussian log-likelihood ratio of
`C'` at `φₙ(p)` against `(0, ν₀)`, evaluated at a statistic `zₙ` of the data whose `P₀`-law is `N(0, C'.Σₙ(0,ν₀))`,
then the far bound of `C'` at `κₙ/2 → ∞` gives the far bound for `Lik`. -/
theorem p3FarBoundLik_of_farDensProb (M : P3Model q r) {Lik : ℕ → P3Vec q → P3Vec r → M.Ω → ℝ} {k : ℕ → ℕ}
    {N' : Type*} (C' : CovData k q N') (z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (k n)))
    (hz : ∀ n, AEMeasurable (fun ω => WithLp.ofLp (z n ω)) (M.QM M.η0))
    (hlaw : ∀ n, (M.QM M.η0).map (fun ω => WithLp.ofLp (z n ω)) =
      (multivariateGaussian 0 (C'.Sig n 0 C'.η₀)).map WithLp.ofLp)
    (φ : ℕ → P3Vec q × P3Vec r → (Fin q → ℝ) × N')
    (hL : ∀ n p ω, Lik n p.1 p.2 ω = Real.log (mvGaussianPDFReal (C'.Sig n (φ n p).1 (φ n p).2) (z n ω) /
      mvGaussianPDFReal (C'.Sig n 0 C'.η₀) (z n ω)))
    {far : ℕ → Set (P3Vec q × P3Vec r)} {A : ℕ → Set ((Fin q → ℝ) × N')}
    (hA : ∀ n p, p ∈ far n → φ n p ∈ A n) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    (hD : Tendsto (fun n => farDensProb C' n (A n) (κ n / 2)) atTop (𝓝 0)) :
    P3FarBoundLik M Lik far := by
  intro K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD (Eventually.of_forall fun _ => zero_le)
    ?_
  filter_upwards [hκ.eventually_ge_atTop (2 * K)] with n hn
  have hS₀ := C'.Sig_pd n 0 C'.η₀
  rw [farDensProb, withDensity_gaussDens hS₀, ← hlaw n]
  refine le_trans (measure_mono ?_) (Measure.le_map_apply (hz n) _)
  rintro ω ⟨p, hp, hLp⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  set y := z n ω with hy
  have h0 := mvGaussianPDFReal_pos hS₀ y
  have h1 := mvGaussianPDFReal_pos (C'.Sig_pd n (φ n p).1 (φ n p).2) y
  have hle : Real.exp (-(κ n / 2)) * mvGaussianPDFReal (C'.Sig n 0 C'.η₀) y ≤
      mvGaussianPDFReal (C'.Sig n (φ n p).1 (φ n p).2) y := by
    have hL' : -(κ n / 2) ≤ Lik n p.1 p.2 ω := by linarith
    have := Real.exp_le_exp.2 hL'
    rw [hL n p ω, Real.exp_log (div_pos h1 h0), le_div_iff₀ h0] at this
    exact this
  refine le_trans ?_ (le_iSup₂_of_le (φ n p) (hA n p hp) le_rfl)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [gaussDens_eq_mvGaussianPDFReal, WithLp.toLp_ofLp] using hle

section Reml

variable {k : ℕ → ℕ} {M : P3Model q r} {C : CovData M.N q (P3Vec r)}

/-- The REML criterion vanishes at `(0, η₀)`. -/
lemma lreml_base {A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ} {hA : ∀ n, Function.Injective (A n).mulVec}
    (hLreml : P3RemlPath M C A hA) (hη : C.η₀ = M.η0) (n : ℕ) (ω : M.Ω) : M.Lreml n 0 M.η0 ω = 0 := by
  rw [hLreml n 0 M.η0 ω]
  have hpos := mvGaussianPDFReal_pos ((contrCov C A hA).Sig_pd n 0 C.η₀)
    (AsymptoticStats.matCLM (A n)ᵀ (WithLp.toLp 2 (M.data n ω)))
  simp only [CovData.logLik, WithLp.ofLp_zero, ← hη]
  have : (contrCov C A hA).η₀ = C.η₀ := rfl
  rw [this, div_self hpos.ne', Real.log_one]

/-- Lower tightness of the REML criterion at `(0, η₀)`. -/
lemma lowerTight_lreml {A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ} {hA : ∀ n, Function.Injective (A n).mulVec}
    (hLreml : P3RemlPath M C A hA) (hη : C.η₀ = M.η0) :
    P3LowerTight (M.QM M.η0) (fun n ω => M.Lreml n 0 M.η0 ω) := by
  intro ε hε
  refine ⟨1, Filter.Eventually.of_forall fun n => ?_⟩
  have : {ω | M.Lreml n 0 M.η0 ω < -1} = ∅ := by
    ext ω; simp [lreml_base hLreml hη n ω]
  simp [this]

end Reml

section FarLink

open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid Real P3Model

/-- **The REML far bound from the far link** (`cor:far`(a) on grids for the contrasts, `cor_far_grid_a_contrast`, and
`p3FarBoundLik_of_farDensProb`): for contrasts `Aₙ` of a `MeanData` `D` over the far-link covariance data `L.C`, if
the REML criterion of the model is the contrast log-likelihood ratio at `φₙ(p)` (`hL`), then under `AssABunif` and
`bandK` the REML far bound holds on `P3far M iβ Lh C₀ U H` for every `C₀ ≥ 1`. -/
theorem P3GridFarLinkN.farBound_reml {M : P3Model q r} {G : P3Grid M} {iβ : Fin q} {Lh : ℕ → ℝ}
    {U : ℕ → Set (P3Vec q)} {H : Set (P3Vec r)} {N' : Type*} (L : P3GridFarLinkN G iβ Lh U H N')
    {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hc : P3IsCovAt M Sig dSig)
    {r₀ : ℕ} (D : MLEJets.MeanE.MeanData M.N q N' r₀) (hDC : D.C = L.C)
    (hL : ∀ n p ω, M.Lreml n p.1 p.2 ω =
      Real.log (mvGaussianPDFReal (D.contrastCov.Sig n (L.φ n p).1 (L.φ n p).2)
          (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 (M.data n ω))) /
        mvGaussianPDFReal (D.contrastCov.Sig n 0 D.contrastCov.η₀)
          (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 (M.data n ω))))) :
    G.AssABunif → G.bandK → ∀ C0 : ℝ, 1 ≤ C0 → P3FarBoundLik M M.Lreml (P3far M iβ Lh C0 U H) := by
  intro hAu hbK C0 hC0
  obtain ⟨c, Cc, Acl, sm, sp, Msc, sexp, F', hc0, hcC, hsm, hA, hMsc, hclass, hF, hscore⟩ := L.class_of hAu
  obtain ⟨cb, hcb, hband⟩ := L.band_of hbK
  set A : ℕ → Set ((Fin q → ℝ) × N') := fun n =>
    {θ | ∃ p ∈ P3far M iβ Lh C0 U H n, θ = L.φ n p} with hAdef
  obtain ⟨κ, hκ, -, hD⟩ := FarGridA.cor_far_grid_a_contrast L.hd L.C D hDC L.B L.hBdot L.hh L.mdes L.hinj L.hDo
    L.hDne L.hdesign L.hRD L.hDb L.e L.f L.hSigGrid L.hFD L.hPU L.hRP L.hPb L.p₀ L.hp₀ L.he₀ hc0 hcC hsm hA sexp
    hclass L.hfpos L.hUc hF hMsc hscore L.iβ' hcb hband hC0 (A := A) (by
      rintro n θ ⟨p, hp, rfl⟩
      exact L.far_of C0 hC0 n p hp)
  have hlaw0 : ∀ n, (M.QM M.η0).map (M.data n) = (multivariateGaussian 0 (D.C.Sig n 0 D.C.η₀)).map WithLp.ofLp := by
    intro n
    have hS0' : Sig n 0 = D.C.Sig n 0 D.C.η₀ := by rw [← hc.Sig_eq, L.hbase, hDC]
    rw [M.Q_data n M.η0, hc.Pn_eq, hS0']
  have hmA : ∀ n, Measurable (fun x : Fin (M.N n) → ℝ =>
      WithLp.ofLp (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 x))) := fun n => by fun_prop
  have hlaw : ∀ n, (M.QM M.η0).map
      (fun ω => WithLp.ofLp (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 (M.data n ω)))) =
      (multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀)).map WithLp.ofLp := by
    intro n
    have e1 : (fun ω => WithLp.ofLp (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 (M.data n ω)))) =
        (fun x : Fin (M.N n) → ℝ => WithLp.ofLp (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 x))) ∘
          M.data n := rfl
    rw [e1, ← AEMeasurable.map_map_of_aemeasurable (hmA n).aemeasurable (hc.data_meas n), hlaw0 n,
      Measure.map_map (hmA n) (by fun_prop)]
    have e2 : ((fun x : Fin (M.N n) → ℝ => WithLp.ofLp (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 x))) ∘
        WithLp.ofLp) = WithLp.ofLp ∘ (AsymptoticStats.matCLM (D.A n)ᵀ) := by
      funext x; simp
    rw [e2, ← Measure.map_map (by fun_prop) (AsymptoticStats.matCLM (D.A n)ᵀ).continuous.measurable,
      AsymptoticStats.map_multivariateGaussian_rect _ _ (D.C.Sig_pd n 0 D.C.η₀).posSemidef, map_zero,
      transpose_transpose]
    rfl
  exact p3FarBoundLik_of_farDensProb M D.contrastCov
    (fun n ω => AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 (M.data n ω)))
    (fun n => (hmA n).comp_aemeasurable (hc.data_meas n)) hlaw L.φ hL (A := A)
    (fun n p hp => ⟨p, hp, rfl⟩) hκ hD

end FarLink

section GlobalReml

open P3Model P3Grid

variable {d : ℕ} {M : P3Model q r} {iβ : Fin q} {Lh : ℕ → ℝ} {h : ℕ → ℝ}
  {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}
  {Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)} {Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs : ℝ}
  {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`thm:globalmle` for REML (no nuisance) on grids** (REML counterpart of `P3_thm_globalmle_lan_dN`): the
near-region inputs of `P3_thm_globalmle_lan_dN` (giving `AllHyp` on the near region, `allHyp_near_one`), the `L²`
links and `L2RemlSide` of the REML route (`p3Reml_inputs_l2`), contrasts `Aₙ` of codimension `r₀` with the REML path,
and the **REML far bound** on the far region (`P3GridFarLinkN.farBound_reml`). Every exact maximiser of the REML
criterion over `Uₙ` satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable, `ûₙ ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_globalmle_reml_lan_dN (hcA : P3IsCovAt M Sig dSig) {C : CovData M.N q (P3Vec r)}
    (hCv : P3CovLik M C) (nobs : ℕ → ℝ) {X : Type*} [MeasurableSpace X] {R : L2Rep q (P3Vec r) M.N X}
    {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    (hM : P3RepMatchesL2 M nobs C R V) (hA : P3AllMatchesL2 M C R) (hR : P3RegMatchesL2 M R) (hS : L2RemlSide R)
    {k : ℕ → ℕ} {r₀ : ℕ} (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hAinj : ∀ n, Function.Injective (Ac n).mulVec) (hk : ∀ n, k n + r₀ = M.N n)
    (hLreml : P3RemlPath M C Ac hAinj)
    (G : P3Grid M) (U calU : ℕ → Set (P3Vec q)) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hL : M.Local nobs) (hF5 : M.HypF5)
    (hclt : TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ))
    (hP : M.HypP calU U {M.η0} {M.η0})
    (hglob : G.HypGlobalVerif nobs (P3near M iβ Lh (2 * 1) calU) {M.η0})
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * 1) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh 1 U))
    (hspec : P3PcKSpec G Sig (P3near M iβ Lh 1 U))
    (hfarR : P3FarBoundLik M M.Lreml (P3far M iβ Lh 1 U {M.η0}))
    (hAu : G.AssABunif) (hKiii : G.AssKiii) :
    ∀ uh eh, M.IsMax M.Lreml U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  intro uh eh hmax
  have hall := allHyp_near_one hcA LN LK nobs hP hL hF5 hglob hsymb hCs henv hraw hlow hspec hAu hKiii
    (Or.inl rfl) subset_rfl isClosed_singleton ⟨M.η0, rfl⟩
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P3near M iβ Lh 1 U n → ∀ η ∈ ({M.η0} : Set (P3Vec r)),
      (u, η) ∈ P3far M iβ Lh 1 U {M.η0} n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hη⟩
    by_contra hc'
    exact hnu ⟨hu, lt_of_not_ge hc'⟩
  have h0' : ∀ᶠ n in atTop, (0 : P3Vec q) ∈ U n := by
    filter_upwards [hall.1.U_ball 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := max_in_near_lik M hcov h0' rfl hfarR (lowerTight_lreml hLreml hCv.η₀_eq) (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P3near M iβ Lh 1 U n ⊆ U n := fun n u hu => hu.1
  have hm := M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin
  have hop := remlOpCond_of_l2 hM.whitens hM.η₀_eq hM.deriv hS.loc hS.reg hS.Mm
  have hΓA : ∀ i j, Tendsto (fun n => MLEJets.RemlFin.contrInfo C Ac n C.η₀ i j - M.Γn n M.η0 i j)
      atTop (𝓝 0) := fun i j =>
    (MLEJets.RemlFin.contrInfo_sub_tendsto C hAinj hk hop i j).congr fun n => by rw [hCv.Γ_eq n]
  obtain ⟨hd3A, hZA, hrateA⟩ := p3Reml_inputs_l2 hCv hM hA hR hS Ac hAinj hk hLreml hall
    (show M.η0 ∈ ({M.η0} : Set (P3Vec r)) from rfl) (fun _ h => h) hm
  obtain ⟨c, K, hc0, hev, -⟩ := hall.2.2.2.2.1
  have hexp : M.Expand uh M.η0 := MLEJets.MeanE.expand_euclid (M.QM M.η0) M.η0 hall.1.U_ball hm hd3A hZA hrateA
    (Eventually.of_forall fun n => MLEJets.RemlFin.contrInfo_isSymm C Ac n C.η₀)
    (MLEJets.MeanE.eigBdd_of_euclid hc0 hev) hΓA (hCv.convP_remlScore_sub hAinj hk hop)
  exact ⟨hexp, fun hm' => M.asN_of_expand hexp hclt hΓn hΓ hm'⟩

end GlobalReml

end MLEJets.Bridge
