import MLEJets.Bridge.ComposePart3FarPaper

/-!
# `thm:globalmle` on grids with the (d) inputs taken directly

`P3_thm_globalmle_paper_lan` (`ComposePart3FarPaper`) reads the finite whitened representation (`P3PaperHyp0`,
`P3RepMatches`, `P3AllMatches`, a `FinRep`) only to produce the three inputs of the expansion `P3_expand_of_cov_HS`
(Steps 1–2 and (d3) of the proof of `thm:lk-main`(d)): `P3LkSupMatWithin`, `P3LkKLMat`, `P3LkTailHS` of `hc.cov`.
For the concrete folded models these come from the `L²(C_h)` representation (`p3LkSupMatWithin_of_l2`, ...), not from
a `FinRep`. `P3_thm_globalmle_lan_d` takes the three inputs directly; the rest of the proof is that of
`P3_thm_globalmle_paper_lan`.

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
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`thm:globalmle`** (no nuisance) on grids from the outputs of `thm:lanS`, the near-region links, the far link,
the Gaussian covariance model (`P3IsCovModel`) and the three inputs of `thm:lk-main`(d) for its covariance data
(no `FinRep`). -/
theorem P3_thm_globalmle_lan_d (hc : P3IsCovModel M Sig dSig SigN dSigN) (nobs : ℕ → ℝ)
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
    hsup hkl htail uh eh (M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin)
  exact ⟨hexp, fun hm => M.asN_of_expand hexp hclt hΓn hΓ hm⟩

end MLEJets.Bridge
