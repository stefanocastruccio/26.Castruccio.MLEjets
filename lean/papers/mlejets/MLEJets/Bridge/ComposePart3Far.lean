import MLEJets.Bridge.ComposePart3Near
import MLEJets.Bridge.P3FarGrid

/-!
# `thm:jointbeta` / `thm:globalmle` with the far region discharged

`P3_thm_jointbeta_near` / `P3_thm_globalmle_near` with `P3HypCorFarGrid` replaced by the grid link
`P3GridFarLink` (`P3GridFarLink.hypCorFarGrid`, i.e. `cor:far`(a) on grids, `cor_far_grid_a`).
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix

variable {d q r : ℕ} {M : P3Model q r} {iβ : Fin q} {Lh : ℕ → ℝ} {h : ℕ → ℝ}
  {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}
  {Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)} {Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs : ℝ}
  {G : P3Grid M} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`thm:jointbeta` (and `thm:grid`(c))** with the near and far regions discharged: as `P3_thm_jointbeta_near`, the
far bound now from the grid link `P3GridFarLink` (`cor:far`(a), `cor_far_grid_a`). -/
theorem P3_thm_jointbeta_grid (G : P3Grid M) (U calU : ℕ → Set (P3Vec q)) (hc : P3IsCovAt M Sig dSig) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) (nobs : ℕ → ℝ) (tool : P3LkMain M nobs) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hfold : G.HypFold) (henvP : G.HypPcEnv) (hinfo : G.HypPcInfo) (hloc : G.HypPcLocal nobs Γ)
    (hnorm : G.normJ) (hC2 : G.AssC2 Γ)
    (H H1 : Set (P3Vec r)) (ηc : P3Vec r) (hP : M.HypP calU U H H)
    (hglob : ∀ C0 : ℝ, 1 ≤ C0 → G.HypGlobalVerif nobs (P3near M iβ Lh (2 * C0) calU) H)
    (hsymb : ∀ C0 : ℝ, 1 ≤ C0 → P3PcSymbNear G h fu Dr Mh Cs (P3near M iβ Lh (2 * C0) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear M iβ Lh U)
    (hlow : ∀ C0 : ℝ, 1 ≤ C0 → P3PcKLowerFrom G h fu Sig (p3mbar M.Δ Mh Cs) (P3near M iβ Lh C0 U))
    (hspec : ∀ C0 : ℝ, 1 ≤ C0 → P3PcKSpec G Sig (P3near M iβ Lh C0 U))
    (LF : P3GridFarLink G iβ Lh U H) (hlecam : P3HypLeCam1 M ηc)
    (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηc : ηc ∈ H1) :
    ∀ uh eh, M.IsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  obtain ⟨_, hL, hF5, -⟩ := P3_thm_lan G nobs Γ tool hfold henvP hinfo hloc hnorm hA hC1 hC2
  exact P3_thm_jointbeta G nobs tool iβ Lh U calU H H1 ηc (LF.hypCorFarGrid hc)
    (p3HypPcNear_of_link hc LN LK nobs hP hL hF5 hglob hsymb hCs henv hraw hlow hspec) hlecam
    hA hC1 hAu hband hKiii hH hH1 hcl hηc

/-- **`thm:globalmle`** (no nuisance) without `P3HypPcNear` and `P3HypCorFarGrid`: every maximizer over `Θ` has
`Δ⁻¹(ϑ̂ᶜ-ϑᶜ₀) = Γₙ⁻¹Zₙ + o_P(1)` and (if measurable) `⇒ N(0,Γ⁻¹)`. Named hypotheses as in
`P3_thm_jointbeta_near`, without `P3HypLeCam1`. -/
theorem P3_thm_globalmle_grid (G : P3Grid M) (U calU : ℕ → Set (P3Vec q)) (hc : P3IsCovAt M Sig dSig) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) (nobs : ℕ → ℝ) (tool : P3LkMain M nobs) (Γ : Matrix (Fin q) (Fin q) ℝ)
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
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨hΓn, hL, hF5, -, -, hclt⟩ := P3_thm_lan G nobs Γ tool hfold henvP hinfo hloc hnorm hA hC1 hC2
  exact P3_thm_globalmle G nobs tool iβ Lh U calU Γ (LF.hypCorFarGrid hc)
    (p3HypPcNear_of_link hc LN LK nobs hP hL hF5 hglob hsymb hCs henv hraw hlow hspec)
    hA hC1 hAu hband hKiii hΓn hC2.2 hclt

end MLEJets.Bridge
