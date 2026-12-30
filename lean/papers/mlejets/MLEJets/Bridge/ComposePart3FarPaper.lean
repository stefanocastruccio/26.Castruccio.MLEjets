import MLEJets.Bridge.ComposePart3Far
import MLEJets.Bridge.P3LeCam1
import MLEJets.DeriveP23Paper

/-!
# `thm:jointbeta` / `thm:globalmle` on grids with no field of `P3LkMain` and no `P3HypLeCam1`

`P3_thm_jointbeta_grid` / `P3_thm_globalmle_grid` (`ComposePart3Far`) with the tool `P3LkMain` and Le Cam's first
lemma discharged from the paper's hypotheses on the Gaussian covariance model (`P3IsCovModel`, `P3PaperHyp0`,
`P3RepMatches`, `P3AllMatches`), as in `P3_thm_grid_b_paper`:

* field `a` (LAN at `η₀`): `P3_thm_lan_paper`;
* field `c` (contiguity at `η* ∈ H₁`): `p3LkMain_c_of_paperHyps` (with `hac`, as `P3_thm_grid_b_paper`);
* field `d1` (`cor:lk-near`): `P3_expand_of_cov_HS` with (d3), Step 1, Step 2 derived
  (`p3LkSupMatWithin_of_paperHyps`, `p3LkKLMat_of_paperHyps`, `p3LkTailHS_of_paperHyps`);
* `P3HypLeCam1`: `p3HypLeCam1_of_covModel` (Le Cam's first lemma, `AsymptoticStats.lowerTight_of_contig`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix ProbabilityTheory
open P3Model P3Grid

variable {d q r : ℕ} {M : P3Model q r} {iβ : Fin q} {Lh : ℕ → ℝ} {h : ℕ → ℝ}
  {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}
  {Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)} {Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs : ℝ}
  {G : P3Grid M} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`thm:jointbeta` (and `thm:grid`(c))** on grids, from the paper's hypotheses on the Gaussian covariance model:
as `P3_thm_jointbeta_grid`, with no field of `P3LkMain` assumed (`a`, `c`, `d1` derived) and `P3HypLeCam1` derived
(`p3HypLeCam1_of_covModel`). -/
theorem P3_thm_jointbeta_paper_grid (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (nobs : ℕ → ℝ) (hM : P3RepMatches M nobs SigN dSigN F V) (hAM : P3AllMatches M hc.cov F)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (G : P3Grid M) (U calU : ℕ → Set (P3Vec q)) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hfold : G.HypFold) (henvP : G.HypPcEnv) (hinfo : G.HypPcInfo) (hloc : G.HypPcLocal nobs Γ)
    (hnorm : G.normJ) (hC2 : G.AssC2 Γ)
    (H H1 : Set (P3Vec r)) (ηc : P3Vec r) (hP : M.HypP calU U H H)
    (hglob : ∀ C0 : ℝ, 1 ≤ C0 → G.HypGlobalVerif nobs (P3near M iβ Lh (2 * C0) calU) H)
    (hsymb : ∀ C0 : ℝ, 1 ≤ C0 → P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * C0) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : ∀ C0 : ℝ, 1 ≤ C0 → P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh C0 U))
    (hspec : ∀ C0 : ℝ, 1 ≤ C0 → P3PcKSpec G Sig (P3near M iβ Lh C0 U))
    (LF : P3GridFarLink G iβ Lh U H)
    (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηc : ηc ∈ H1) :
    ∀ uh eh, M.IsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  obtain ⟨_, hL, hF5, -⟩ := P3_thm_lan_paper hc.toP3IsCovAt h0 G nobs Γ hfold henvP hinfo hloc hnorm hA hC1 hC2
  have hnear := p3HypPcNear_of_link hc.toP3IsCovAt LN LK nobs hP hL hF5 hglob hsymb hCs henv hraw hlow hspec
  have hcfield := p3LkMain_c_of_paperHyps hc h0
      (hcond_of_p3RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η) hac
  have d1 := P3_lkMain_d1_of_cov_HS nobs hc.covLik hc.likPath (fun _ _ _ _ hAll η hη => hc.contig_cov
    (hcfield η (M.hypC_of_allHyp hAll (hAll.1.H1_sub hη))).2.2.1.1)
    (p3LkSupMatWithin_of_paperHyps hc h0 hM hAM) (p3LkKLMat_of_paperHyps hc h0 hM hAM)
    (p3LkTailHS_of_paperHyps hc h0 hM hAM)
  have hall := hnear hA hC1 hAu hKiii hH 1 le_rfl H1 hH1 hcl ⟨ηc, hηc⟩
  have hfb := LF.hypCorFarGrid hc.toP3IsCovAt hAu hband 1 le_rfl
  have hcmp : P3LowerTight (M.QM M.η0) (fun n ω => M.L n 0 ηc ω) :=
    p3HypLeCam1_of_covModel hc ηc (hcfield ηc (M.hypC_of_allHyp hall (hH1 hηc))).2.2.1
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P3near M iβ Lh 1 U n → ∀ η ∈ H1, (u, η) ∈ P3far M iβ Lh 1 U H n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hH1 hη⟩
    by_contra hc'
    exact hnu ⟨hu, lt_of_not_ge hc'⟩
  have h0' : ∀ᶠ n in atTop, (0 : P3Vec q) ∈ U n := by
    filter_upwards [hall.1.U_ball 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := M.max_in_near hcov h0' hηc (by intro K; exact hfb K) hcmp (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P3near M iβ Lh 1 U n ⊆ U n := fun n u hu => hu.1
  exact d1 _ _ _ _ hall uh eh (M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin)

/-- **`thm:globalmle`** (no nuisance) on grids, from the paper's hypotheses on the Gaussian covariance model: as
`P3_thm_globalmle_grid`, with no field of `P3LkMain` assumed (`a`, `d1` derived; contiguity trivial for
`H₁ = {η₀}`). -/
theorem P3_thm_globalmle_paper_grid (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (nobs : ℕ → ℝ) (hM : P3RepMatches M nobs SigN dSigN F V) (hAM : P3AllMatches M hc.cov F)
    (G : P3Grid M) (U calU : ℕ → Set (P3Vec q)) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hfold : G.HypFold) (henvP : G.HypPcEnv) (hinfo : G.HypPcInfo) (hloc : G.HypPcLocal nobs Γ)
    (hnorm : G.normJ) (hC2 : G.AssC2 Γ)
    (hP : M.HypP calU U {M.η0} {M.η0})
    (hglob : ∀ C0 : ℝ, 1 ≤ C0 → G.HypGlobalVerif nobs (P3near M iβ Lh (2 * C0) calU) {M.η0})
    (hsymb : ∀ C0 : ℝ, 1 ≤ C0 → P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * C0) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : ∀ C0 : ℝ, 1 ≤ C0 → P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh C0 U))
    (hspec : ∀ C0 : ℝ, 1 ≤ C0 → P3PcKSpec G Sig (P3near M iβ Lh C0 U))
    (LF : P3GridFarLink G iβ Lh U {M.η0})
    (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii) :
    ∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  intro uh eh hmax
  obtain ⟨hΓn, hL, hF5, -, -, hclt⟩ :=
    P3_thm_lan_paper hc.toP3IsCovAt h0 G nobs Γ hfold henvP hinfo hloc hnorm hA hC1 hC2
  have hnear := p3HypPcNear_of_link hc.toP3IsCovAt LN LK nobs hP hL hF5 hglob hsymb hCs henv hraw hlow hspec
  have hCv := hc.covLik
  have hall := hnear hA hC1 hAu hKiii (Or.inl rfl) 1 le_rfl {M.η0} subset_rfl isClosed_singleton ⟨M.η0, rfl⟩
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
    (p3LkSupMatWithin_of_paperHyps hc h0 hM hAM) (p3LkKLMat_of_paperHyps hc h0 hM hAM)
    (p3LkTailHS_of_paperHyps hc h0 hM hAM) uh eh (M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin)
  exact ⟨hexp, fun hm => M.asN_of_expand hexp hclt hΓn hC2.2 hm⟩

/-! ### The local inputs of `thm:lanS` taken directly

`P3_thm_lan` is used above only for its outputs `Γₙ → Γ`, the local hypotheses, (F5) and the CLT. For the centred
model of `sec:unknown` these are derived from Assumptions E–G (`P3_thm_lanS`, `P3_lem_pc_local_S`), without the
`P3Grid` atoms of the known-smoothness lemmas. The versions below take them directly; Assumptions A–B and C1 at
`η₀` (`G.AssAB M.η0`, `G.AssC1`) are then not needed. -/

/-- All the hypotheses of `sec:lk-hyp` on the near region (`C₀ = 1`), from (P), the local hypotheses, (F5), the
global verification and the near-region links (the body of `p3HypPcNear_of_link`). -/
theorem allHyp_near_one {calU U : ℕ → Set (P3Vec q)} (hc : P3IsCovAt M Sig dSig)
    (LN : P3GridNearLink G iβ Lh U) (LK : P3GridKLink G h fu) (nobs : ℕ → ℝ) {H H1 : Set (P3Vec r)}
    (hP : M.HypP calU U H H) (hL : M.Local nobs) (hF5 : M.HypF5)
    (hglob : G.HypGlobalVerif nobs (P3near M iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * 1) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh 1 U))
    (hspec : P3PcKSpec G Sig (P3near M iβ Lh 1 U)) (hAu : G.AssABunif) (hKiii : G.AssKiii)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hne : H1.Nonempty) :
    M.AllHyp nobs (P3near M iβ Lh (2 * 1) calU) (P3near M iβ Lh 1 U) H H1 := by
  have hPn := hypP_near (hP.with_H1 hH1 hcl hne) LN.scale LN.Lh_pos (C0 := 1) one_pos
  obtain ⟨hF1, hF2, hE, hN, hB⟩ := hglob hAu hH
  exact ⟨hPn, hF1, hF2, hL.2.1, hL.2.2.1, hF5, hE, hN,
    hypK_near hc LN LK hP le_rfl hsymb hCs henv hraw hlow hspec hAu hKiii, hB⟩

/-- **`thm:jointbeta` (and `thm:grid`(c))** on grids from the outputs of `thm:lanS` (the local hypotheses and
(F5) at `η₀`), the near-region links, the far link (`cor:far`(a) on grids) and the paper's hypotheses on the
Gaussian covariance model (fields `c`, `d1` of `P3LkMain` and `P3HypLeCam1` derived). -/
theorem P3_thm_jointbeta_paper_lan (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (nobs : ℕ → ℝ) (hM : P3RepMatches M nobs SigN dSigN F V) (hAM : P3AllMatches M hc.cov F)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (G : P3Grid M) (U calU : ℕ → Set (P3Vec q)) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) (hL : M.Local nobs) (hF5 : M.HypF5)
    (H H1 : Set (P3Vec r)) (ηc : P3Vec r) (hP : M.HypP calU U H H)
    (hglob : G.HypGlobalVerif nobs (P3near M iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * 1) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh 1 U))
    (hspec : P3PcKSpec G Sig (P3near M iβ Lh 1 U))
    (LF : P3GridFarLink G iβ Lh U H)
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηc : ηc ∈ H1) :
    ∀ uh eh, M.IsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  have hcfield := p3LkMain_c_of_paperHyps hc h0
      (hcond_of_p3RepMatches hM h0.η₀_eq fun n η => hc.SigN_pd n 0 η) hac
  have d1 := P3_lkMain_d1_of_cov_HS nobs hc.covLik hc.likPath (fun _ _ _ _ hAll η hη => hc.contig_cov
    (hcfield η (M.hypC_of_allHyp hAll (hAll.1.H1_sub hη))).2.2.1.1)
    (p3LkSupMatWithin_of_paperHyps hc h0 hM hAM) (p3LkKLMat_of_paperHyps hc h0 hM hAM)
    (p3LkTailHS_of_paperHyps hc h0 hM hAM)
  have hall := allHyp_near_one hc.toP3IsCovAt LN LK nobs hP hL hF5 hglob hsymb hCs henv hraw hlow hspec hAu hKiii
    hH hH1 hcl ⟨ηc, hηc⟩
  have hfb := LF.hypCorFarGrid hc.toP3IsCovAt hAu hband 1 le_rfl
  have hcmp : P3LowerTight (M.QM M.η0) (fun n ω => M.L n 0 ηc ω) :=
    p3HypLeCam1_of_covModel hc ηc (hcfield ηc (M.hypC_of_allHyp hall (hH1 hηc))).2.2.1
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P3near M iβ Lh 1 U n → ∀ η ∈ H1, (u, η) ∈ P3far M iβ Lh 1 U H n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hH1 hη⟩
    by_contra hc'
    exact hnu ⟨hu, lt_of_not_ge hc'⟩
  have h0' : ∀ᶠ n in atTop, (0 : P3Vec q) ∈ U n := by
    filter_upwards [hall.1.U_ball 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := M.max_in_near hcov h0' hηc (by intro K; exact hfb K) hcmp (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P3near M iβ Lh 1 U n ⊆ U n := fun n u hu => hu.1
  exact d1 _ _ _ _ hall uh eh (M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin)

/-- **`thm:globalmle`** (no nuisance) on grids from the outputs of `thm:lanS` (`Γₙ → Γ ≻ 0`, the local hypotheses,
(F5), `Zₙ ⇒ N(0,Γ)`), the near-region links, the far link and the paper's hypotheses on the Gaussian covariance
model (field `d1` derived). -/
theorem P3_thm_globalmle_paper_lan (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (nobs : ℕ → ℝ) (hM : P3RepMatches M nobs SigN dSigN F V) (hAM : P3AllMatches M hc.cov F)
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
    (LF : P3GridFarLink G iβ Lh U {M.η0})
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
    (p3LkSupMatWithin_of_paperHyps hc h0 hM hAM) (p3LkKLMat_of_paperHyps hc h0 hM hAM)
    (p3LkTailHS_of_paperHyps hc h0 hM hAM) uh eh (M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin)
  exact ⟨hexp, fun hm => M.asN_of_expand hexp hclt hΓn hΓ hm⟩

end MLEJets.Bridge
