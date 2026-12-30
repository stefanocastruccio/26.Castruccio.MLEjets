import MLEJets.Bridge.ComposePart3FarLinkN

/-!
# `thm:globalmle` with a nuisance held fixed / `thm:jointbeta`, on grids, far link with stage-dependent coordinates

`P3_thm_globalmle_lan_dN` (`ComposePart3FarLinkN`) is stated for `H = {η₀}` only. Paper (`source/part3.tex`,
`thm:globalmle`, second sentence, l. 707–709): "If a nuisance is held at `η* ∈ H`, Assumption H holds, and
Assumption K holds for the model `ϑ ↦ f_{ϑ,η*}` ..., the same expansion ... holds"; and `thm:jointbeta` (l. 747–752),
maximisation over `Θ × H₁`, `H₁ ⊆ H` closed nonempty (in particular `H₁ = {η*}`), comparison point `(ϑ₀, η*)`.

* **`P3_thm_jointbeta_lan_dN`** (general): every maximiser over `U × H₁` is efficient, under the hypotheses of
  `P3_thm_globalmle_lan_dN` with `H` in place of `{η₀}` (the `AssH H ∧ AssH2` branch of `HypGlobalVerif`, the far link
  `P3GridFarLinkN ... H`), and the mutual contiguity of the data laws at `(0, η)` and `(0, η₀)` for `η ∈ H₁` (the
  paper's `thm:lk-main`(c3) input; it gives the comparison bound `L_h(ϑ₀, η*) = O_P(1)` through
  `p3HypLeCam1_of_covModel`).
* `P3_thm_globalmle_lan_dN_of_H`: the special case `H₁ = {η*}` (the nuisance held at `η*`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open P3Model P3Grid

variable {d q r : ℕ} {M : P3Model q r} {iβ : Fin q} {Lh : ℕ → ℝ} {h : ℕ → ℝ}
  {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}
  {Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)} {Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs : ℝ}
  {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`thm:jointbeta` / `thm:globalmle` with a nuisance, on grids, far link `P3GridFarLinkN`**: every maximiser of the
likelihood over `U × H₁` (`H₁ ⊆ H` closed, `ηc ∈ H₁`) is efficient at the truth `(0, η₀)`. -/
theorem P3_thm_jointbeta_lan_dN (hc : P3IsCovModel M Sig dSig SigN dSigN) (nobs : ℕ → ℝ)
    (hsup : P3LkSupMatWithin M nobs hc.cov) (hkl : P3LkKLMat M nobs hc.cov) (htail : P3LkTailHS M nobs hc.cov)
    (G : P3Grid M) (U calU : ℕ → Set (P3Vec q)) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hL : M.Local nobs) (hF5 : M.HypF5)
    (hclt : TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ))
    (H H1 : Set (P3Vec r)) (ηc : P3Vec r)
    (hP : M.HypP calU U H H)
    (hglob : G.HypGlobalVerif nobs (P3near M iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * 1) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh 1 U))
    (hspec : P3PcKSpec G Sig (P3near M iβ Lh 1 U))
    {N' : Type*} (LF : P3GridFarLinkN G iβ Lh U H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηc : ηc ∈ H1)
    (hmc : ∀ η ∈ H1, P3MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0)) :
    ∀ uh eh, M.IsMax M.L U H1 uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  intro uh eh hmax
  have hCv := hc.covLik
  have hall := allHyp_near_one hc.toP3IsCovAt LN LK nobs hP hL hF5 hglob hsymb hCs henv hraw hlow hspec hAu hKiii
    hH hH1 hcl ⟨ηc, hηc⟩
  have hfb := LF.hypCorFarGrid hc.toP3IsCovAt hAu hband 1 le_rfl
  have hcmp : P3LowerTight (M.QM M.η0) (fun n ω => M.L n 0 ηc ω) :=
    p3HypLeCam1_of_covModel hc ηc (hmc ηc hηc)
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
  have hexp := P3_expand_of_cov_HS nobs hCv hc.likPath hall (fun η hη => hc.contig_cov (hmc η hη).1)
    hsup hkl htail uh eh (M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin)
  exact ⟨hexp, fun hm => M.asN_of_expand hexp hclt hΓn hΓ hm⟩

/-- **`thm:globalmle`, nuisance held at `η* ∈ H`** (`H₁ = {η*}`), on grids with the far link `P3GridFarLinkN`. -/
theorem P3_thm_globalmle_lan_dN_of_H (hc : P3IsCovModel M Sig dSig SigN dSigN) (nobs : ℕ → ℝ)
    (hsup : P3LkSupMatWithin M nobs hc.cov) (hkl : P3LkKLMat M nobs hc.cov) (htail : P3LkTailHS M nobs hc.cov)
    (G : P3Grid M) (U calU : ℕ → Set (P3Vec q)) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓn : Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hL : M.Local nobs) (hF5 : M.HypF5)
    (hclt : TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ))
    (H : Set (P3Vec r)) (ηs : P3Vec r) (hηs : ηs ∈ H)
    (hP : M.HypP calU U H H)
    (hglob : G.HypGlobalVerif nobs (P3near M iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * 1) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh 1 U))
    (hspec : P3PcKSpec G Sig (P3near M iβ Lh 1 U))
    {N' : Type*} (LF : P3GridFarLinkN G iβ Lh U H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2))
    (hmc : P3MutContig (fun n => M.Pn n 0 ηs) (fun n => M.Pn n 0 M.η0)) :
    ∀ uh eh, M.IsMax M.L U {ηs} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) :=
  P3_thm_jointbeta_lan_dN hc nobs hsup hkl htail G U calU LN LK hΓn hΓ hL hF5 hclt H {ηs} ηs hP hglob hsymb hCs henv
    hraw hlow hspec LF hAu hband hKiii hH (Set.singleton_subset_iff.2 hηs) isClosed_singleton rfl
    (fun η hη => by rw [Set.mem_singleton_iff.1 hη]; exact hmc)

end MLEJets.Bridge
