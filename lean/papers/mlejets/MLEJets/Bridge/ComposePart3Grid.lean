import MLEJets.Bridge.ComposePart3Uniform
import MLEJets.Bridge.P3ChristDesignGrid

/-!
# Part 3 (grids): the paper-level theorems with `P3ChristDesign` discharged (grid design)

Round 28d wiring. Each theorem `X_grid` below is the theorem `X` of `MLEJets.Bridge.ComposePart3Local`,
`ComposePart3Global` or `ComposePart3Uniform` with the named input `hdes : P3ChristDesign Fh h Tg D rc Cd` (E2: the
periodic local masses of `christoffel_grid` for the design `T_h`) replaced by

* `D` bounded with `|D̄| > 0`,
* `F_h` `Λ_h^*`-periodic (`F_h(ω + 2πz/h) = F_h(ω)`; for `F_h = f_h` this is `foldE_add_dual`),
* the grid design `T_h ⊂ hℤ^d ∩ D` (`P3GridDesign`),

through `p3ChristDesign_of_periodic` (`MLEJets/Bridge/P3ChristDesignGrid.lean`, from the library result
`GaussianLean.Christoffel.localMass_gridNorm`) with `r = d + 1`, `C_d = foldOneConst 1 (d+1) d`. The measurability of
`F_h` comes from `P3PcFactsHyp` (`hfacts hA`, resp. `hPF`). The paper's `F_h = f_{θ₀,h}` is `Λ_h^*`-periodic and
`G_h = hℤ^d ∩ D`, so these are not new assumptions but properties of the paper's objects.

* `lem:pc-local` restatements: `P3_thm_lan_paper_local_grid`, `P3_thm_nuislan_paper_local_grid`,
  `P3_thm_mle_paper_local_grid`, `P3_thm_grid_b_paper_local_grid`, `P3_thm_grid_d_paper_local_grid`;
* `lem:pc-nuis` / global verification: `hypGlobalVerif_of_link_grid`, `hypGlobalVerif_singleton_grid`;
* `lem:pc-symb` restatements: `P3_thm_lan_paper_global_grid`, `P3_thm_nuislan_paper_global_grid`,
  `P3_thm_grid_d_paper_global_grid`, `P3_thm_mle_paper_global_grid`, `P3_thm_grid_b_paper_global_grid`;
* `prop:uniform`: `P3_prop_uniform_paper_grid`, `P3_thm_grid_d_paper_uniform_grid`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton Matrix
open GaussianLean.Christoffel GaussianLean.TaperGrid

set_option linter.unusedSectionVars false

variable {d q : ℕ}

section LocalGrid

open P3Model P3Grid

variable {r : ℕ} {M : P3Model q r} {G : P3Grid M} {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
  {g : Fin q → (Fin d → ℝ) → ℝ} {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ : Fin q → ℝ} {s A cD : ℝ}
  {F : FinRep q (P3Vec r) M.N} {Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ}
  {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {node : ∀ n, Fin (F.K n) → (EuclideanSpace ℝ (Fin d))}
  {lam : ∀ n, Fin (F.K n) → ℝ} {Cs : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))} {CF Mx Cg : ℝ}
  {𝒰 : ℕ → Set (Fin q → ℝ)}
  {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}

/-- **`thm:lan`** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcLocal` derived from the
links (named inputs `P3PcInfoInput`, `P3PcFactsHyp`, `P3ChristDesign`, `P3PcLocalSymb`).
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem P3_thm_lan_paper_local_grid (hc : P3IsCovAt M Sig dSig) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (hsymb : G.AssAB M.η0 → P3PcLocalSymb F M.Δ h γ node Cs 𝒰)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hC2 : G.AssC2 Γ) :
    Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) ∧ M.Local nobs ∧ M.HypF5 ∧ M.baseB M.η0 ∧
    (∀ u : P3Vec q, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
      (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => (hfacts hA).meas _) hper hTg
  exact P3_thm_lan_paper_local hc h0 L LI hin LL hdes hfacts hsymb nobs Γ hnorm hA hC1 hC2


/-- **`thm:nuislan`** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcLocal` derived.
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem P3_thm_nuislan_paper_local_grid (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (hsymb : G.AssAB M.η0 → P3PcLocalSymb F M.Δ h γ node Cs 𝒰)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) :
    ∀ η ∈ H,
      Tendsto (fun n => P3norm (M.Δ n) (G.Jw n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ) ∧ M.LAN η ∧
      TendstoInDistribution (fun n => M.Z n η) atTop id (fun _ => M.QM η)
        (ProbabilityTheory.multivariateGaussian 0 Γ) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => (hfacts hA).meas _) hper hTg
  exact P3_thm_nuislan_paper_local hc h0 L LI hin LL hdes hfacts hsymb nobs Γ hM hac hnorm hA hC1 hC2 H hH hnv hwn


/-- **`thm:mle`** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcK`, `HypPcLocal`
derived from the links.
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem P3_thm_mle_paper_local_grid (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD) (LK : P3GridKLink G h fu)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (hlowK : ∀ U, P3PcKLower G h fu Sig U) (hspecK : ∀ U, P3PcKSpec G Sig U)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (hsymb : G.AssAB M.η0 → P3PcLocalSymb F M.Δ h γ node Cs 𝒰)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V) (hAM : P3AllMatches M hc.cov F)
    {k : ℕ → ℕ} {r₀ : ℕ} (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hAinj : ∀ n, Function.Injective (Ac n).mulVec) (hk : ∀ n, k n + r₀ = M.N n)
    (hLreml : P3RemlPath M hc.cov Ac hAinj)
    (hglob : ∀ calU, G.HypGlobalVerif nobs calU {M.η0})
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q))
    (hP : M.HypP calU U {M.η0} {M.η0}) (hD : G.AssD U) :
    (∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ uh eh, M.IsMax M.Lreml U {M.η0} uh eh → M.Expand uh M.η0) := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => (hfacts hA).meas _) hper hTg
  exact P3_thm_mle_paper_local hc h0 L LI LK hin hlowK hspecK LL hdes hfacts hsymb nobs Γ hM hAM Ac hAinj hk hLreml hglob hnorm hA hC1 hC2 hAu calU U hP hD


/-- **`thm:grid`(b)** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcK`, `HypPcLocal`
derived.
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem P3_thm_grid_b_paper_local_grid (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD) (LK : P3GridKLink G h fu)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (hsymb : G.AssAB M.η0 → P3PcLocalSymb F M.Δ h γ node Cs 𝒰)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hAM : P3AllMatches M hc.cov F)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q)) (H : Set (P3Vec r))
    (hP : M.HypP calU U H H) (hglob : G.HypGlobalVerif nobs calU H)
    (hlowK : P3PcKLower G h fu Sig U) (hspecK : P3PcKSpec G Sig U)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hD : G.AssD U) :
    (∀ ηs ∈ H, ∀ uh eh, M.IsMax M.L U {ηs} uh eh → ∀ η ∈ H, M.Expand uh η) ∧
    (∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => (hfacts hA).meas _) hper hTg
  exact P3_thm_grid_b_paper_local hc h0 L LI LK hin LL hdes hfacts hsymb nobs Γ hM hac hAM hnorm hA hC1 hC2 hAu calU U H hP hglob hlowK hspecK hH hD


/-- **`thm:grid`(d)** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcLocal` derived.
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem P3_thm_grid_d_paper_local_grid (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (hsymb : G.AssAB M.η0 → P3PcLocalSymb F M.Δ h γ node Cs 𝒰)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hη₀H : M.η0 ∈ H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) (ηs : P3Vec r) (hηs : ηs ∈ H)
    (calU : ℕ → Set (P3Vec q)) (hconv : ∀ n, Convex ℝ (calU n))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n)
    (hunif : G.HypUniformWhittle nobs ηs) (ut : ℕ → M.Ω → P3Vec q) (hpilot : P3OP (M.QM M.η0) ut)
    (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
    (hIh : Ihat = (fun n ω => M.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => G.Jw n (ut n ω) ηs))
    (T : ℕ → M.Ω → P3Vec q) (hT : M.IsOneStep ηs calU ut Ihat T) :
    ∀ η ∈ H, M.Expand T η ∧ ((∀ n, AEMeasurable (T n) (M.QM η)) →
      TendstoInDistribution T atTop id (fun _ => M.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => (hfacts hA).meas _) hper hTg
  exact P3_thm_grid_d_paper_local hc h0 L LI hin LL hdes hfacts hsymb nobs Γ hM hac hnorm hA hC1 hC2 H hH hη₀H hnv hwn ηs hηs calU hconv hballs hunif ut hpilot Ihat hIh T hT


end LocalGrid

section GlobalGrid

open P3Model P3Grid ProbabilityTheory GaussianLean.Skeleton.LK

variable {r : ℕ} {M : P3Model q r} {G : P3Grid M} {h : ℕ → ℝ} {f : (Fin d → ℝ) → ℝ}
  {g : Fin q → (Fin d → ℝ) → ℝ} {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ : Fin q → ℝ} {s A cD : ℝ}
  {F : FinRep q (P3Vec r) M.N} {Fh : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ}
  {Tg : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {node : ∀ n, Fin (F.K n) → (EuclideanSpace ℝ (Fin d))}
  {lam : ∀ n, Fin (F.K n) → ℝ} {Cs : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))} {CF Mx Cg : ℝ}
  {𝒰 : ℕ → Set (Fin q → ℝ)} {w : ℝ → ℝ}
  {fu : ℕ → (Fin q → ℝ) → P3Vec r → (Fin d → ℝ) → ℝ} {du : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {d2u : ℕ → (Fin q → ℝ) → P3Vec r → Fin q → Fin q → (Fin d → ℝ) → ℝ} {f0 : ℕ → (Fin d → ℝ) → ℝ}
  {ηs : P3Vec r} {Df : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2f : ℕ → Fin q → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {fK : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}

/-- **`lem:pc-nuis`(i),(iii) and the global verification of `thm:mle`**: `HypGlobalVerif nobs calU H` from the links,
with (V2) on `calU × H` (`P3PcSymbOn`, e.g. `pcSymbOn_of_fold`), the finite (N) for a nontrivial `H`, and (B) on `H`
(`lem:pc-local` at `η₀`, `baseB_of_nuisBase` elsewhere). The envelope system comes from `AssAB η₀`, `AssC1`.
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem hypGlobalVerif_of_link_grid (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hPF : P3PcFactsHyp Fh CF Mx Cg) (hnorm : G.normJ) (hA : G.AssAB M.η0)
    (hC1 : G.AssC1) (nobs : ℕ → ℝ) (calU : ℕ → Set (P3Vec q)) (H : Set (P3Vec r))
    (LG : P3GridGlobalLink M F w (preU calU) H)
    (hsymb : G.AssABunif → (H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) →
      (∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ preU calU n) ∧
      P3PcSymbOn F M.Δ h γ node Cs (preU calU) H)
    (hnuis : G.AssH H → G.AssH2 → ∃ Lη, F.HN1on w (preU calU) H ∧ F.HNmixOn w (preU calU) H Lη ∧
      F.HN2on w (preU calU) H Lη)
    (hB : G.AssABunif → (H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) → ∀ η ∈ H, M.baseB η) :
    G.HypGlobalVerif nobs calU H := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => hPF.meas _) hper hTg
  exact hypGlobalVerif_of_link L LI LL hdes hPF hnorm hA hC1 nobs calU H LG hsymb hnuis hB


/-- `HypGlobalVerif` for `H = {η₀}` (the proof of `thm:mle`), with (B) at `η₀` given (from `lem:pc-local`).
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem hypGlobalVerif_singleton_grid (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hPF : P3PcFactsHyp Fh CF Mx Cg) (hnorm : G.normJ) (hA : G.AssAB M.η0)
    (hC1 : G.AssC1) (nobs : ℕ → ℝ) (calU : ℕ → Set (P3Vec q)) (LG : P3GridGlobalLink M F w (preU calU) {M.η0})
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfinU : G.AssABunif → P3PcFoldInput F M.Δ h γ node Cs (preU calU) {F.η₀} fu du d2u f0)
    (hB0 : M.baseB M.η0) : G.HypGlobalVerif nobs calU {M.η0} := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => hPF.meas _) hper hTg
  exact hypGlobalVerif_singleton L LI LL hdes hPF hnorm hA hC1 nobs calU LG LS hfinU hB0


/-- **`thm:lan`** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcLocal` derived and
`P3PcLocalSymb` discharged (`lem:pc-symb`(a) at the nodes, `pcLocalSymb_of_fold`).
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem P3_thm_lan_paper_global_grid (hc : P3IsCovAt M Sig dSig) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hC2 : G.AssC2 Γ) :
    Tendsto (fun n => M.Γn n M.η0) atTop (𝓝 Γ) ∧ M.Local nobs ∧ M.HypF5 ∧ M.baseB M.η0 ∧
    (∀ u : P3Vec q, TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n u M.η0 ω - M.L n 0 M.η0 ω -
      (inner ℝ u (M.Z n M.η0 ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => M.Z n M.η0) atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ) := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => (hfacts hA).meas _) hper hTg
  exact P3_thm_lan_paper_global hc h0 L LI hin LL hdes hfacts LS hfin nobs Γ hnorm hA hC1 hC2


/-- **`thm:nuislan`** with `P3PcLocalSymb` discharged.
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem P3_thm_nuislan_paper_global_grid (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) :
    ∀ η ∈ H,
      Tendsto (fun n => P3norm (M.Δ n) (G.Jw n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (M.Δ n) (M.Info n 0 η - G.Jw n 0 M.η0)) atTop (𝓝 0) ∧
      Tendsto (fun n => M.Γn n η) atTop (𝓝 Γ) ∧ M.LAN η ∧
      TendstoInDistribution (fun n => M.Z n η) atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => (hfacts hA).meas _) hper hTg
  exact P3_thm_nuislan_paper_global hc h0 L LI hin LL hdes hfacts LS hfin nobs Γ hM hac hnorm hA hC1 hC2 H hH hnv hwn


/-- **`thm:grid`(d)** with `P3PcLocalSymb` discharged.
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem P3_thm_grid_d_paper_global_grid (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hη₀H : M.η0 ∈ H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) (ηs : P3Vec r) (hηs : ηs ∈ H)
    (calU : ℕ → Set (P3Vec q)) (hconv : ∀ n, Convex ℝ (calU n))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n)
    (hunif : G.HypUniformWhittle nobs ηs) (ut : ℕ → M.Ω → P3Vec q) (hpilot : P3OP (M.QM M.η0) ut)
    (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
    (hIh : Ihat = (fun n ω => M.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => G.Jw n (ut n ω) ηs))
    (T : ℕ → M.Ω → P3Vec q) (hT : M.IsOneStep ηs calU ut Ihat T) :
    ∀ η ∈ H, M.Expand T η ∧ ((∀ n, AEMeasurable (T n) (M.QM η)) →
      TendstoInDistribution T atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ⁻¹)) := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => (hfacts hA).meas _) hper hTg
  exact P3_thm_grid_d_paper_global hc h0 L LI hin LL hdes hfacts LS hfin nobs Γ hM hac hnorm hA hC1 hC2 H hH hη₀H hnv hwn ηs hηs calU hconv hballs hunif ut hpilot Ihat hIh T hT


/-- **`thm:mle`** from the paper's hypotheses with `HypFold`, `HypPcEnv`, `HypPcInfo`, `HypPcK`, `HypPcLocal` derived,
`P3PcLocalSymb` discharged and `HypGlobalVerif` derived on `calU × {η₀}` (`hypGlobalVerif_singleton`: `lem:pc-symb`(a) on
`calU = Δ_h⁻¹(Θ'-θ₀)`, link `P3GridGlobalLink`). The proof is that of `P3_thm_mle_paper` with `HypGlobalVerif` needed
only at the given `calU`.
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem P3_thm_mle_paper_global_grid (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD) (LK : P3GridKLink G h fK)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (hlowK : ∀ U, P3PcKLower G h fK Sig U) (hspecK : ∀ U, P3PcKSpec G Sig U)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V) (hAM : P3AllMatches M hc.cov F)
    {k : ℕ → ℕ} {r₀ : ℕ} (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hAinj : ∀ n, Function.Injective (Ac n).mulVec) (hk : ∀ n, k n + r₀ = M.N n)
    (hLreml : P3RemlPath M hc.cov Ac hAinj)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q))
    (LG : P3GridGlobalLink M F w (preU calU) {M.η0})
    (hfinU : G.AssABunif → P3PcFoldInput F M.Δ h γ node Cs (preU calU) {F.η₀} fu du d2u f0)
    (hP : M.HypP calU U {M.η0} {M.η0}) (hD : G.AssD U) :
    (∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ uh eh, M.IsMax M.Lreml U {M.η0} uh eh → M.Expand uh M.η0) := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => (hfacts hA).meas _) hper hTg
  exact P3_thm_mle_paper_global hc h0 L LI LK hin hlowK hspecK LL hdes hfacts LS hfin nobs Γ hM hAM Ac hAinj hk hLreml hnorm hA hC1 hC2 hAu calU U LG hfinU hP hD


/-- **`thm:grid`(b)** from the paper's hypotheses with `P3PcLocalSymb` discharged and `HypGlobalVerif` derived
(`hypGlobalVerif_of_link`): (V2) on `calU × H` from the unfolded bounds (`lem:pc-symb`(a), and (c) for a nontrivial
`H`); named inputs for a nontrivial `H`: the finite (N) (`lem:pc-nuis`(i),(iii)) and the base-point hypotheses
`P3PcNuisBase` (`lem:pc-nuis`(ii)).
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem P3_thm_grid_b_paper_global_grid (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD) (LK : P3GridKLink G h fK)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hAM : P3AllMatches M hc.cov F)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (hAu : G.AssABunif) (calU U : ℕ → Set (P3Vec q)) (H : Set (P3Vec r))
    (LG : P3GridGlobalLink M F w (preU calU) H)
    (hP : M.HypP calU U H H)
    (hfinH : G.AssABunif → (H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) →
      P3PcFoldInput F M.Δ h γ node Cs (preU calU) H fu du d2u f0)
    (hnuis : G.AssH H → G.AssH2 → ∃ Lη, F.HN1on w (preU calU) H ∧ F.HNmixOn w (preU calU) H Lη ∧
      F.HN2on w (preU calU) H Lη)
    (hbase : G.AssH H → G.AssH2 → ∀ η ∈ H, P3PcNuisBase (d := d) M h γ η)
    (hlowK : P3PcKLower G h fK Sig U) (hspecK : P3PcKSpec G Sig U)
    (hH : H = {M.η0} ∨ (G.AssH H ∧ G.AssH2)) (hD : G.AssD U) :
    (∀ ηs ∈ H, ∀ uh eh, M.IsMax M.L U {ηs} uh eh → ∀ η ∈ H, M.Expand uh η) ∧
    (∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 ∧
      ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹))) := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => (hfacts hA).meas _) hper hTg
  exact P3_thm_grid_b_paper_global hc h0 L LI LK hin LL hdes hfacts LS hfin nobs Γ hM hac hAM hnorm hA hC1 hC2 hAu calU U H LG hP hfinH hnuis hbase hlowK hspecK hH hD


/-- **`prop:uniform`** (information part) from the paper's hypotheses: for every `T`,
`sup_{|u|≤T}{‖Δ_hI_h(θ_u)Δ_h - Γ‖ + ‖Δ_hJ_h(θ_u)Δ_h - Γ‖} → 0`, `θ_u = (θ₀ + Δ_hu, η*)`, entrywise. The score part is
`thm:lk-main`(b) at `η*` (`P3Model.ScoreCubeWithin`, derived in `MLEJets.DeriveP23Paper`).
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem P3_prop_uniform_paper_grid (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    {cDu : ℝ} (U : P3GridUnifLink G ηs h fu du cDu) (hdens : P3PcUnifDens fu du d2u γ ηs)
    (hdiff : P3PcUnifDiff M h fu du d2u Df D2f ηs)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1) (hC2 : G.AssC2 Γ)
    (H : Set (P3Vec r)) (hH : G.AssH H) (hnv : G.HypNuisVerif nobs H) (hwn : G.HypWhittleNuis H) (hηs : ηs ∈ H) :
    ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P3norm (M.Δ n) (M.Info n u ηs) - Γ) i j| ≤ ε ∧ |(P3norm (M.Δ n) (G.Jw n u ηs) - Γ) i j| ≤ ε := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => (hfacts hA).meas _) hper hTg
  exact P3_prop_uniform_paper hc h0 L LI hin LL hdes hfacts LS hfin U hdens hdiff nobs Γ hM hac hnorm hA hC1 hC2 H hH hnv hwn hηs


/-- **`thm:grid`(d)** without `HypUniformWhittle` (derived, `hypUniformWhittle_of_paperHyps`), on top of
`P3_thm_grid_d_paper_global`; new named inputs `P3PcUnifDens`, `P3PcUnifDiff` (link `P3GridUnifLink`).
`P3ChristDesign` discharged for the grid design `T_h ⊂ hℤ^d ∩ D` and a `Λ_h^*`-periodic `F_h`
(`p3ChristDesign_of_periodic`, `r = d+1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem P3_thm_grid_d_paper_uniform_grid (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (L : P3GridEnvLink G h f g g' γ s A) (LI : P3GridInfoLink G h f g g' γ s A cD)
    (hin : (∀ a, GridEnvSys (d := d) (fun n => h n) (fun n => mEnv (h n) (γ a)) (fun n => M.Δ n a) A) →
      P3PcSymbA h f g g' γ s → P3PcInfoInput h f g γ M.Δ Sig dSig cD)
    (LL : P3GridLocalLink G F h γ Fh Tg node lam Cs) (hDb : Bornology.IsBounded D) (hDv : 0 < (volume (closure D)).toReal)
    (hper : ∀ n z ω, Fh (h n) (ω + dualPt (h n) z) = Fh (h n) ω) (hTg : P3GridDesign h Tg D)
    (hfacts : G.AssAB M.η0 → P3PcFactsHyp Fh CF Mx Cg)
    (LS : P3PcSymbFoldLink F M.Δ h node fu du d2u f0)
    (hfin : G.AssAB M.η0 → P3PcFoldInput F M.Δ h γ node Cs 𝒰 {F.η₀} fu du d2u f0)
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hM : P3RepMatches M nobs SigN dSigN F V)
    (hac : ∀ η ηs, M.HypC nobs η → M.HypC nobs ηs → M.QM η ≪ M.QM ηs)
    (hnorm : G.normJ) (hA : G.AssAB M.η0) (hC1 : G.AssC1)
    (hC2 : G.AssC2 Γ) (H : Set (P3Vec r)) (hH : G.AssH H) (hη₀H : M.η0 ∈ H) (hnv : G.HypNuisVerif nobs H)
    (hwn : G.HypWhittleNuis H) (hηs : ηs ∈ H)
    {cDu : ℝ} (U : P3GridUnifLink G ηs h fu du cDu) (hdens : P3PcUnifDens fu du d2u γ ηs)
    (hdiff : P3PcUnifDiff M h fu du d2u Df D2f ηs)
    (calU : ℕ → Set (P3Vec q)) (hconv : ∀ n, Convex ℝ (calU n))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ calU n)
    (ut : ℕ → M.Ω → P3Vec q) (hpilot : P3OP (M.QM M.η0) ut)
    (Ihat : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ)
    (hIh : Ihat = (fun n ω => M.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => G.Jw n (ut n ω) ηs))
    (T : ℕ → M.Ω → P3Vec q) (hT : M.IsOneStep ηs calU ut Ihat T) :
    ∀ η ∈ H, M.Expand T η ∧ ((∀ n, AEMeasurable (T n) (M.QM η)) →
      TendstoInDistribution T atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ⁻¹)) := by
  have hdes := p3ChristDesign_of_periodic hDb hDv L.hh L.hh1 (fun n => (hfacts hA).meas _) hper hTg
  exact P3_thm_grid_d_paper_uniform hc h0 L LI hin LL hdes hfacts LS hfin nobs Γ hM hac hnorm hA hC1 hC2 H hH hη₀H hnv hwn hηs U hdens hdiff calU hconv hballs ut hpilot Ihat hIh T hT

end GlobalGrid

end MLEJets.Bridge
