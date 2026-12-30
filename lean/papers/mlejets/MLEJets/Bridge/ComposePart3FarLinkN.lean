import MLEJets.Bridge.ComposePart3FarLanD

/-!
# The far link of Part 3 with stage-dependent coordinates (`P3GridFarLinkN`)

`P3GridFarLink` asks for one embedding `e : (u, η) ↦ p` of the local coordinates in the paper's coordinates, with
`Σₙ(u, η) = Σ_{hₙ}[f_{e(u,η)}]` for every `n`. For the centred model of `thm:grid` the raw parameter of `u` is
`ϑ₀ + Δₙu`, which depends on `n`, so no such fixed `e` exists. Here the covariance data of `cor:far`(a) are a
separate `CovData` `C` over any nuisance type `N'`, reached from the model by a stage-dependent map
`φₙ : (u, η) ↦ (v, ν)` with `Σₙ(u, η) = C.Σₙ(φₙ(u, η))` and `Σₙ(0, η₀) = C.Σₙ(0, ν₀)`; the fixed embedding `e` is
applied to `φₙ(u, η)` (for the centred grid: `N' = Unit`, `φₙ(u, η)` the raw displacement `A_h(ϑᶜ₀+Δₙu) - ϑ₀`,
`e(v, ·) = ϑ₀ + v`, see `GridCentFarLink`).

* `p3FarBound_of_farDensProbN`: `p3FarBound_of_farDensProb` through `φₙ`;
* `P3GridFarLinkN.hypCorFarGrid`: `P3HypCorFarGrid` from the link (`cor_far_grid_a`);
* `P3_thm_globalmle_lan_dN`: `P3_thm_globalmle_lan_d` with the far link `P3GridFarLinkN`.

All general. No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton GaussianLean.Density
open scoped ENNReal

variable {q r : ℕ}

/-- **`p3FarBound_of_farDensProb` through a stage-dependent coordinate map** `φₙ`. -/
theorem p3FarBound_of_farDensProbN (M : P3Model q r) {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hcov : P3IsCovAt M Sig dSig) {N' : Type*}
    (C : CovData M.N q N') (φ : ℕ → P3Vec q × P3Vec r → (Fin q → ℝ) × N')
    (hφ : ∀ n p, M.Sig n p.1 p.2 = C.Sig n (φ n p).1 (φ n p).2) (hbase : ∀ n, M.Sig n 0 M.η0 = C.Sig n 0 C.η₀)
    {far : ℕ → Set (P3Vec q × P3Vec r)} {A : ℕ → Set ((Fin q → ℝ) × N')}
    (hA : ∀ n p, p ∈ far n → φ n p ∈ A n) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    (hD : Tendsto (fun n => farDensProb C n (A n) (κ n / 2)) atTop (𝓝 0)) :
    P3FarBound M far := by
  intro K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD (Eventually.of_forall fun _ => zero_le)
    ?_
  filter_upwards [hκ.eventually_ge_atTop (2 * K)] with n hn
  have hS₀ := C.Sig_pd n 0 C.η₀
  have hS0' : Sig n 0 = C.Sig n 0 C.η₀ := by rw [← hcov.Sig_eq, hbase]
  have hlaw : (M.QM M.η0).map (M.data n) = (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp := by
    rw [M.Q_data n M.η0, hcov.Pn_eq, hS0']
  rw [farDensProb, withDensity_gaussDens hS₀, ← hlaw]
  refine le_trans (measure_mono ?_) (Measure.le_map_apply (hcov.data_meas n) _)
  rintro ω ⟨p, hp, hL⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  set y : Fin (M.N n) → ℝ := M.data n ω
  have h0 := mvGaussianPDFReal_pos hS₀ (WithLp.toLp 2 y)
  have h1 := mvGaussianPDFReal_pos (C.Sig_pd n (φ n p).1 (φ n p).2) (WithLp.toLp 2 y)
  have hle : Real.exp (-(κ n / 2)) * mvGaussianPDFReal (C.Sig n 0 C.η₀) (WithLp.toLp 2 y) ≤
      mvGaussianPDFReal (C.Sig n (φ n p).1 (φ n p).2) (WithLp.toLp 2 y) := by
    have hL' : -(κ n / 2) ≤ M.L n p.1 p.2 ω := by linarith
    have := Real.exp_le_exp.2 hL'
    simp only [P3Model.L, P3Model.logLikY, hφ n p, hbase n] at this
    rw [← Real.log_div h1.ne' h0.ne', Real.exp_log (div_pos h1 h0), le_div_iff₀ h0] at this
    exact this
  refine le_trans ?_ (le_iSup₂_of_le (φ n p) (hA n p hp) le_rfl)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [gaussDens_eq_mvGaussianPDFReal] using hle

open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid Real in
/-- **The far link with stage-dependent coordinates** (as `P3GridFarLink`, with the covariance data `C` of
`cor:far`(a) over a nuisance type `N'` and the map `φₙ` from the model's coordinates). -/
structure P3GridFarLinkN {M : P3Model q r} (G : P3Grid M) (iβ : Fin q) (Lh : ℕ → ℝ) (U : ℕ → Set (P3Vec q))
    (H : Set (P3Vec r)) (N' : Type*) where
  C : CovData M.N q N'
  φ : ℕ → P3Vec q × P3Vec r → (Fin q → ℝ) × N'
  hφ : ∀ n p, M.Sig n p.1 p.2 = C.Sig n (φ n p).1 (φ n p).2
  hbase : ∀ n, M.Sig n 0 M.η0 = C.Sig n 0 C.η₀
  d : ℕ
  hd : 0 < d
  B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ
  hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j
  h : ℕ → ℝ
  hh : Tendsto h atTop (𝓝[>] 0)
  hLh : ∀ n, Lh n = Real.log (1 / h n)
  mdes : ∀ n, Fin (M.N n) → Fin d → ℤ
  hinj : ∀ n, Function.Injective (mdes n)
  Do : Set (EuclideanSpace ℝ (Fin d))
  hDo : IsOpen Do
  hDne : Do.Nonempty
  hdesign : ∀ n z, h n • zE z ∈ Do → z ∈ Set.range (mdes n)
  RD : ℝ
  hRD : 0 ≤ RD
  hDb : ∀ n i, ‖h n • zE (mdes n i)‖ ≤ RD
  q' : ℕ
  e : (Fin q → ℝ) × N' → (Fin q' → ℝ)
  f : (Fin q' → ℝ) → (Fin d → ℝ) → ℝ
  hSigGrid : ∀ n θ, C.Sig n θ.1 θ.2 = gridSig B (h n) (mdes n) (f (e θ))
  hFD : ∀ n θ, FoldDens (h n) (f (e θ))
  P : Set (Fin q' → ℝ)
  U' : Set (Fin q' → ℝ)
  hPU : P ⊆ U'
  hUc : Convex ℝ U'
  RP : ℝ
  hRP : 0 ≤ RP
  hPb : ∀ p ∈ P, ‖p‖ ≤ RP
  p₀ : Fin q' → ℝ
  hp₀ : p₀ ∈ U'
  he₀ : e (0, C.η₀) = p₀
  hfpos : ∀ p x, 0 < f p x
  iβ' : Fin q'
  class_of : G.AssABunif → ∃ (c Cc Acl sm sp Msc : ℝ) (sexp : (Fin q' → ℝ) → ℝ)
      (F' : (Fin d → ℝ) → (Fin q' → ℝ) → (Fin q' → ℝ) →L[ℝ] ℝ),
    0 < c ∧ c ≤ Cc ∧ (d : ℝ) < sm ∧ 0 ≤ Acl ∧ 0 ≤ Msc ∧
    (∀ p ∈ U', sm ≤ sexp p ∧ sexp p + 1 ≤ sp ∧ InFarClass c Cc Acl (sexp p) (f p)) ∧
    (∀ ω, ∀ x ∈ U', HasFDerivWithinAt (fun p => Real.log (f p ω)) (F' ω x) U' x) ∧
    (∀ ω, ∀ x ∈ U', ∀ a, |F' ω x (Pi.single a 1)| ≤
      Msc * (1 + Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖)))
  band_of : G.bandK → ∃ cb : ℝ, 0 < cb ∧ ∀ᶠ n in atTop, ∀ p ∈ P, 1 / Real.log (1 / h n) ≤ |p iβ' - p₀ iβ'| →
      cb * min ((p iβ' - p₀ iβ') ^ 2) 1 ≤ h n ^ d * ∫ ω in (closedAnnulus (π / (4 * h n)) (π / (2 * h n)) :
        Set (EuclideanSpace ℝ (Fin d))), min (logRatioFold (h n) (f p) (f p₀) ω ^ 2) 1
  far_of : ∀ C0 : ℝ, 1 ≤ C0 → ∀ n, ∀ p ∈ P3far M iβ Lh C0 U H n,
    e (φ n p) ∈ P ∧ C0 / Real.log (1 / h n) ≤ |e (φ n p) iβ' - p₀ iβ'|

/-- **`P3HypCorFarGrid` from `P3GridFarLinkN`** (`cor_far_grid_a` + `p3FarBound_of_farDensProbN`). -/
theorem P3GridFarLinkN.hypCorFarGrid {M : P3Model q r} {G : P3Grid M} {iβ : Fin q} {Lh : ℕ → ℝ}
    {U : ℕ → Set (P3Vec q)} {H : Set (P3Vec r)} {N' : Type*} (L : P3GridFarLinkN G iβ Lh U H N')
    {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (hc : P3IsCovAt M Sig dSig) :
    P3HypCorFarGrid G iβ Lh U H := by
  intro hAu hbK C0 hC0
  obtain ⟨c, Cc, Acl, sm, sp, Msc, sexp, F', hc0, hcC, hsm, hA, hMsc, hclass, hF, hscore⟩ := L.class_of hAu
  obtain ⟨cb, hcb, hband⟩ := L.band_of hbK
  set A : ℕ → Set ((Fin q → ℝ) × N') := fun n =>
    {θ | ∃ p ∈ P3far M iβ Lh C0 U H n, θ = L.φ n p} with hAdef
  obtain ⟨κ, hκ, -, hD⟩ := FarGridA.cor_far_grid_a L.hd L.C L.B L.hBdot L.hh L.mdes L.hinj L.hDo L.hDne
    L.hdesign L.hRD L.hDb L.e L.f L.hSigGrid L.hFD L.hPU L.hRP L.hPb L.p₀ L.hp₀ L.he₀ hc0 hcC hsm hA sexp
    hclass L.hfpos L.hUc hF hMsc hscore L.iβ' hcb hband hC0 (A := A) (by
      rintro n θ ⟨p, hp, rfl⟩
      exact L.far_of C0 hC0 n p hp)
  exact p3FarBound_of_farDensProbN M hc L.C L.φ L.hφ L.hbase (A := A) (fun n p hp => ⟨p, hp, rfl⟩) hκ hD

open P3Model P3Grid

variable {d : ℕ} {M : P3Model q r} {iβ : Fin q} {Lh : ℕ → ℝ} {h : ℕ → ℝ}
  {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}
  {Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)} {Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs : ℝ}
  {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`thm:globalmle` (no nuisance) on grids, far link with stage-dependent coordinates** (`P3_thm_globalmle_lan_d`
with `P3GridFarLinkN` in place of `P3GridFarLink`). -/
theorem P3_thm_globalmle_lan_dN (hc : P3IsCovModel M Sig dSig SigN dSigN) (nobs : ℕ → ℝ)
    (hsup : P3LkSupMatWithin M nobs hc.cov) (hkl : P3LkKLMat M nobs hc.cov) (htail : P3LkTailHS M nobs hc.cov)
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
    {N' : Type*} (LF : P3GridFarLinkN G iβ Lh U {M.η0} N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii) :
    ∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  intro uh eh hmax
  have hCv := hc.covLik
  have hall := allHyp_near_one hc.toP3IsCovAt LN LK nobs hP hL hF5 hglob hsymb hCs henv hraw hlow hspec hAu hKiii
    (Or.inl rfl) subset_rfl isClosed_singleton ⟨M.η0, rfl⟩
  have hfb := LF.hypCorFarGrid hc.toP3IsCovAt hAu hband 1 le_rfl
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P3near M iβ Lh 1 U n → ∀ η ∈ ({M.η0} : Set (P3Vec r)),
      (u, η) ∈ P3far M iβ Lh 1 U {M.η0} n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hη⟩
    by_contra hc'
    exact hnu ⟨hu, lt_of_not_ge hc'⟩
  have h0' : ∀ᶠ n in atTop, (0 : P3Vec q) ∈ U n := by
    filter_upwards [hall.1.U_ball 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := M.max_in_near hcov h0' rfl (by intro K; exact hfb K) M.lowerTight_base (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P3near M iβ Lh 1 U n ⊆ U n := fun n u hu => hu.1
  have hexp := P3_expand_of_cov_HS nobs hCv hc.likPath hall (fun η hη => by
      rw [Set.mem_singleton_iff.1 hη, ← hCv.η₀_eq]; exact fun _ _ h => h)
    hsup hkl htail uh eh (M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin)
  exact ⟨hexp, fun hm => M.asN_of_expand hexp hclt hΓn hΓ hm⟩

end MLEJets.Bridge
