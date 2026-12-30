import MLEJets.Bridge.GridMaternClause4Nuis
import MLEJets.Bridge.ComposePart3FarLinkNH

/-!
# `thm:jointbeta` (joint ML over `Θ × H`, unknown smoothness), Matérn instance: target and reduction

Paper: `source/part3.tex`, `thm:jointbeta` l. 747–752 (maximisation over `Θ × H₁`, `H₁ ⊆ H` closed nonempty);
`ex:globalmatern` l. 712–744 (Matérn, `1 ≤ d ≤ 3`, the range as nuisance in a compact convex `H`).

* `P3JointMLTarget M U H₁ Γ`: the conclusion of `thm:jointbeta` for a model `M` (every exact maximiser of the
  likelihood over `Uₙ × H₁` satisfies `Expand` at `η₀` and is asymptotically `N(0, Γ⁻¹)`).
* `covData_jointbeta` (general): `P3_thm_jointbeta_lan_dN` for the concrete model `D.toModel A` of any covariance data
  (`P3IsCovModel` discharged by `isCovModel_toModel`), `H₁ ⊆ H` closed.

* `matern_jointbeta_reduce`: the Matérn instance (`nassHS_box`, `H = B̄(c,ρ)`, `nhG_seq`, `nhG2`, `Γ = gram2 d β₀`).

What is NOT discharged (remaining hypotheses, exactly those of `P3_thm_jointbeta_lan_dN` not listed above): the
`L²` chain `hsup/hkl/htail`, the grid structure `G` with near/K links `LN`, `LK`, `hL`, `hF5`, `HypP calU U H H`,
`HypGlobalVerif` in the `AssH H ∧ AssH2` branch (`hglob`, `hH`), `hsymb`, `henv`, `hraw`, `hlow`, `hspec`, the far link
`P3GridFarLinkN ... H` (`LF`, where `ncentBandK_box_nuis` / `nL_ellip_unif` enter), `hAu`, `hband`, `hKiii`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **The conclusion of `thm:jointbeta`** for a model `M`: every exact maximiser `(ûₙ, η̂ₙ)` of the likelihood over
`Uₙ × H₁` satisfies `ûₙ = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P_{ϑ₀,η₀}` and `ûₙ ⇒ N(0, Γ⁻¹)` (when measurable). -/
def P3JointMLTarget {q r : ℕ} (M : P3Model q r) (U : ℕ → Set (P3Vec q)) (H1 : Set (P3Vec r))
    (Γ : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∀ uh eh, M.IsMax M.L U H1 uh eh → M.Expand uh M.η0 ∧
    ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
      TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹))

section general

variable {d q r : ℕ} {iβ : Fin q} {Lh : ℕ → ℝ} {h : ℕ → ℝ}
  {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}
  {Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)} {Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs : ℝ}

/-- **`thm:jointbeta` for the concrete model of covariance data** (`P3_thm_jointbeta_lan_dN` with
`P3IsCovModel` discharged by `isCovModel_toModel`). -/
theorem covData_jointbeta (D : P3CovData q r) (A : P3Atoms q r D.N) (nobs : ℕ → ℝ)
    (hsup : P3LkSupMatWithin (D.toModel A) nobs (D.isCovModel_toModel A).cov)
    (hkl : P3LkKLMat (D.toModel A) nobs (D.isCovModel_toModel A).cov)
    (htail : P3LkTailHS (D.toModel A) nobs (D.isCovModel_toModel A).cov)
    (G : P3Grid (D.toModel A)) (U calU : ℕ → Set (P3Vec q)) (LN : P3GridNearLink G iβ Lh U)
    (LK : P3GridKLink G h fu) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓn : Tendsto (fun n => (D.toModel A).Γn n (D.toModel A).η0) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hL : (D.toModel A).Local nobs) (hF5 : (D.toModel A).HypF5)
    (hclt : TendstoInDistribution (fun n => (D.toModel A).Z n (D.toModel A).η0) atTop id
      (fun _ => (D.toModel A).QM (D.toModel A).η0) (multivariateGaussian 0 Γ))
    (H H1 : Set (P3Vec r)) (ηc : P3Vec r)
    (hP : (D.toModel A).HypP calU U H H)
    (hglob : G.HypGlobalVerif nobs (P3near (D.toModel A) iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near (D.toModel A) iβ Lh (2 * 1) calU)) (hCs : 0 ≤ Cs)
    (henv : P3EnvNear h Mh iβ Lh) (hraw : P3RawNear (D.toModel A) iβ Lh U)
    (hlow : P3PcKLowerFrom G h fu (fun n u => D.Sig n u D.η0) (p3mbar (D.toModel A).Δ Mh Cs)
      (P3near (D.toModel A) iβ Lh 1 U))
    (hspec : P3PcKSpec G (fun n u => D.Sig n u D.η0) (P3near (D.toModel A) iβ Lh 1 U))
    {N' : Type*} (LF : P3GridFarLinkN G iβ Lh U H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hH : H = {(D.toModel A).η0} ∨ (G.AssH H ∧ G.AssH2)) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηc : ηc ∈ H1)
    (hmc : ∀ η ∈ H1, P3MutContig (fun n => (D.toModel A).Pn n 0 η) (fun n => (D.toModel A).Pn n 0 (D.toModel A).η0)) :
    P3JointMLTarget (D.toModel A) U H1 Γ :=
  P3_thm_jointbeta_lan_dN (D.isCovModel_toModel A) nobs hsup hkl htail G U calU LN LK hΓn hΓ hL hF5 hclt H H1 ηc
    hP hglob hsymb hCs henv hraw hlow hspec LF hAu hband hKiii hH hH1 hcl hηc hmc

end general

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section centNuis

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {iβ : Fin (p + 2)} {Lh : ℕ → ℝ} {fu : ℕ → P3Vec (p + 2) → (Fin d → ℝ) → ℝ}
    {Dr : ℕ → (Fin (p + 2) → ℝ) → (Fin d → ℝ) → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {Mh : ℕ → Fin (p + 2) → (Fin d → ℝ) → ℝ} {Cs : ℝ}

/-- The centred grid data with nuisance (`centNuisCov`, no noise), normed by `Δ_h(η*)`. -/
abbrev centNuisD (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (Dd : Set E) (hDd0 : 0 < (volume (closure Dd)).toReal)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω)) :
    P3CovData (p + 2) r :=
  (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData

/-- **`thm:jointbeta` for the centred model with nuisance (Assumption H), reduction.** Joint maximisation of the
likelihood of `centNuisCov` (normed by `Δ_h(η*)`) over `Uₙ × H₁`, `H₁ ⊆ H` closed, `η* ∈ H₁`.  The remaining hypotheses
are the grid/far-link inputs of `P3_thm_jointbeta_lan_dN` (see the module docstring). -/
theorem centNuis_jointbeta_reduce (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).N)
    (nobs : ℕ → ℝ)
    (hsup : P3LkSupMatWithin ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) nobs
      ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).isCovModel_toModel A).cov)
    (hkl : P3LkKLMat ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) nobs
      ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).isCovModel_toModel A).cov)
    (htail : P3LkTailHS ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) nobs
      ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).isCovModel_toModel A).cov)
    (G : P3Grid ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A).Local nobs)
    (hF5 : ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A).HypP calU Uq H H)
    (hglob : G.HypGlobalVerif nobs
      (P3near ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs
      (P3near ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu
      (fun n u => (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A).Δ Mh Cs)
      (P3near ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G
      (fun n u => (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (P3near ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) iβ Lh 1 Uq))
    {N' : Type*} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1) :
    P3JointMLTarget ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) Uq H1 Γ := by
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  have hcl0 := (hcondH η0 hH.η0_mem).2.2.2
  exact covData_jointbeta _ A nobs hsup hkl htail G Uq calU LN LK hΓ0 hΓ hL hF5 hcl0 H H1 ηs hP hglob hsymb hCs
    henv hraw hlow hspec LF hAu hband hKiii (Or.inr hHb) hH1 hcl hηsH1 (fun η hη => (hcondH η (hH1 hη)).1)

end centNuis

end MLEJets.Bridge

namespace MLEJets.Bridge.MaternNuisD3

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta`, Matérn `1 ≤ d ≤ 3`, range as nuisance in `H = B̄(c,ρ)` (`ρ < ρ' < c`), reduction.** Truth
`(ϑ₀, η₀)`, `η₀ ∈ H`, comparison range `η* ∈ H₁ ⊆ H` (`H₁` closed), `ϑ` in the paper's box `nBox τl τu βl βu`,
`d < 2βl`, `βl < β₀ < βu`. Assumption H (`nassHS_box`), Assumption G at `η*` (`nhG_seq`, `nhG2`, `Γ = gram2 d β₀`),
`P3IsCovModel`, the CLT at `η₀` and mutual contiguity on `H` are discharged; the conclusion
`P3JointMLTarget P Uq H₁ (gram2 d β₀)` (every joint maximiser over `Uq × H₁` is efficient) follows from the remaining
grid/far-link hypotheses of `centNuis_jointbeta_reduce` (the arguments of this type after `nobs`). -/
theorem matern_jointbeta_reduce (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 ηs : P3Vec 1} {ρ ρ' : ℝ} (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (0 + 2) 1 (centNuisD (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
      (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu)
      (nX0_mem_nBox hτl hτu hβlo hβhi) hd N h m hh hh1 hm Dd hDd0 hηs
      (nhG_seq hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)).N)
    (nobs : ℕ → ℝ) (iβ : Fin (0 + 2)) (Lh : ℕ → ℝ) (fu : ℕ → P3Vec (0 + 2) → (Fin d → ℝ) → ℝ)
    (Dr : ℕ → (Fin (0 + 2) → ℝ) → (Fin d → ℝ) → ((Fin (0 + 2) → ℝ) →L[ℝ] ℝ))
    (Mh : ℕ → Fin (0 + 2) → (Fin d → ℝ) → ℝ) (Cs : ℝ) :
    type_of% (centNuis_jointbeta_reduce (iβ := iβ) (Lh := Lh) (fu := fu) (Dr := Dr) (Mh := Mh) (Cs := Cs)
      (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
      (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu)
      (nX0_mem_nBox hτl hτu hβlo hβhi) hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs
      (nhG_seq hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)
      (nhG2 hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend)
      (gram2_posDef hd (by linarith)) A nobs) :=
  centNuis_jointbeta_reduce (iβ := iβ) (Lh := Lh) (fu := fu) (Dr := Dr) (Mh := Mh) (Cs := Cs)
      (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
      (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu)
      (nX0_mem_nBox hτl hτu hβlo hβhi) hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs
      (nhG_seq hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)
      (nhG2 hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend)
      (gram2_posDef hd (by linarith)) A nobs

end MLEJets.Bridge.MaternNuisD3
