import MLEJets.Bridge.GridCentNuisRemlSideU_51j
import MLEJets.Bridge.GridCentNuisCmpRed_51j

/-!
# thm:jointbeta reductions on the unclipped centred nuisance model `centNuisCovU`

Re-run of the reductions `centNuis_jointbeta{,_reml,_prof}_reduce_c51j` and `..._reduce_51d_c51j`
(`GridCentNuisCmpRed_51j`) on `centNuisCovU` (parameter set `A_h⁻¹U`, K(i) at every `η ∈ H`, `hKη`), names suffixed
`U`. Objects: `centNuisDU`, `cnJRepU`, `cnJAtoms_KU` (as `centNuisD`, `cnJRep`, `cnJAtoms_K` on `centNuisCovU`).
The near-region input `hcalU` now carries the `β`-clip `|Δ_ββu_β| < ε₀/2` (part of the domain `A_h⁻¹U` of the
representation, `cnNearU_K`); there is no distance condition.

No `sorry`, no `axiom`.
-/

noncomputable section
universe u
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section defsU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `centNuisD` on the unclipped model: `centNuisCovU` normed by `Δ_h(η*)`, no noise. -/
abbrev centNuisDU (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (Dd : Set E) (hDd0 : 0 < (volume (closure Dd)).toReal)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω)) :
    P3CovData (p + 2) r :=
  (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData

/-- `cnJRep` on the unclipped model. -/
abbrev cnJRepU (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (Dd : Set E) (hDd0 : 0 < (volume (closure Dd)).toReal)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    (Cr : ℝ) : L2Rep (p + 2) (P3Vec r) N (E × Fin 2) :=
  cnRepJU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
    (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm (γ := γ) Cr

/-- `cnJAtoms_K` on the unclipped model (nuisance atoms on `cnNearU_K Knear`). -/
abbrev cnJAtoms_KU (Knear : ℝ) (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (Dd : Set E) (hDd0 : 0 < (volume (closure Dd)).toReal)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    (Cr Cn : ℝ) (A0 : P3Atoms (p + 2) r N) : P3Atoms (p + 2) r N :=
  ((cnNuisAtoms_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Knear (γ := γ) Cr Cn A0).withL2Spec
    (cnJRepU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr)).withL2Local
    (cnJRepU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr) d
    (fun n u e => (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).Sig n (WithLp.toLp 2 u) e)

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **The near region lies in `cnNearU_K 2`** (as `P3near_two_sub_cnNear_K`; `calU` eventually in `A_h⁻¹U` with the
`β`-clip). -/
theorem P3near_two_sub_cnNear_KU (M : P3Model (p + 2) r) {iβ : Fin (p + 2)}
    (hiβ : iβ = Fin.succ (Fin.last p)) (hMΔ : ∀ n, M.Δ n (Fin.succ (Fin.last p)) = Δ n (Fin.succ (Fin.last p)))
    {Lh : ℕ → ℝ} (hLh : ∀ n, Lh n = Real.log (1 / h n)) (calU : ℕ → Set (P3Vec (p + 2)))
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
      |Δ n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| < cmEps d x₀ / 2) :
    ∀ᶠ n in atTop, ∀ u ∈ P3near M iβ Lh (2 * 1) calU n,
      u.ofLp ∈ cnNearU_K hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm 2 n := by
  subst hiβ
  filter_upwards [hcalU] with n hn u hu
  refine ⟨(hn u hu.1).1, (hn u hu.1).2, ?_⟩
  have h2 : |M.Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < 2 * 1 / Lh n := hu.2
  rw [hMΔ, hLh] at h2
  have hlog : 0 ≤ Real.log (1 / h n) :=
    Real.log_nonneg (by rw [le_div_iff₀ (hh n)]; linarith [hh1 n])
  rcases hlog.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero] at h2; exact absurd h2 (not_lt.2 (abs_nonneg _))
  · have := (lt_div_iff₀ hpos).1 h2
    show |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 2
    linarith

end defsU

section redU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}
    {iβ : Fin (p + 2)} {Lh : ℕ → ℝ} {fu : ℕ → P3Vec (p + 2) → (Fin d → ℝ) → ℝ}
    {Dr : ℕ → (Fin (p + 2) → ℝ) → (Fin d → ℝ) → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {Mh : ℕ → Fin (p + 2) → (Fin d → ℝ) → ℝ} {Cs : ℝ}

/-- **`thm:jointbeta` for the centred model with nuisance (Assumption H), reduction.** Joint maximisation of the
likelihood of `centNuisCovU` (normed by `Δ_h(η*)`) over `Uₙ × H₁`, `H₁ ⊆ H` closed, `η* ∈ H₁`.  The remaining hypotheses
are the grid/far-link inputs of `P3_thm_jointbeta_lan_dN` (see the module docstring). -/
theorem centNuis_jointbeta_reduce_c51jU (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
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
    (A : P3Atoms (p + 2) r (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).N)
    (nobs : ℕ → ℝ)
    (hsup : P3LkSupMatWithin ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) nobs
      ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).isCovModel_toModel A).cov)
    (hkl : P3LkKLMat ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) nobs
      ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).isCovModel_toModel A).cov)
    (htail : P3LkTailHS ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) nobs
      ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).isCovModel_toModel A).cov)
    (G : P3Grid ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A).Local nobs)
    (hF5 : ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A).HypP calU Uq H H)
    (hglob : G.HypGlobalVerif nobs
      (P3near ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs
      (P3near ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu
      (fun n u => (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A).Δ Mh Cs)
      (P3near ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G
      (fun n u => (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (P3near ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) iβ Lh 1 Uq))
    {N' : Type*} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1) :
    P3JointMLTarget ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) Uq H1 Γ := by
  obtain ⟨hΓ0, -, -, hcondH⟩ := centNuisS_ingredientsU hH hKη hU hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  have hcl0 := (hcondH η0 hH.η0_mem).2.2.2
  exact covData_jointbeta _ A nobs hsup hkl htail G Uq calU LN LK hΓ0 hΓ hL hF5 hcl0 H H1 η₁ hP hglob hsymb hCs
    henv hraw hlow hspec LF hAu hband hKiii (Or.inr hHb) hH1 hcl hη₁ (fun η hη => (hcondH η (hH1 hη)).1)


set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` for REML, centred model with nuisance (Assumption H), reduction** (REML counterpart of
`centNuis_jointbeta_reduce_c51jU`): joint maximisation of the REML criterion (contrasts `Aₙ` spanning `ker Xₙᵀ`) of
`centNuisCovU` (normed by `Δ_h(η*)`) over `Uₙ × H₁`, `H₁ ⊆ H` closed, `η* ∈ H₁`. Discharged from Assumptions E–H and G at
`η*` (`centNuisS_ingredientsU`): the covariance-model identities, `Γₙ(η₀) → Γ`, the CLT of `Zₙ(η₀)`, the contiguity at
`η*` (hence of the contrast laws), the REML path and the REML far bound from the far link. Remaining: the `L²` links
(`hM`, `hA`, `hR`, `hS`) and the grid/far-link inputs of `centNuis_jointbeta_reduce_c51jU`. -/
theorem centNuis_jointbeta_reml_reduce_c51jU (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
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
    (A0 : P3Atoms (p + 2) r (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    {Xs : Type*} [MeasurableSpace Xs] {R : L2Rep (p + 2) (P3Vec r) N Xs} {V : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hM : P3RepMatchesL2 ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) nobs (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData R V)
    (hA : P3AllMatchesL2 ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData R)
    (hR : P3RegMatchesL2 ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) R) (hS : L2RemlSide R)
    (G : P3Grid ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).HypP calU Uq H H)
    (hglob : G.HypGlobalVerif nobs
      (P3near ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs
      (P3near ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu
      (fun n u => (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Δ Mh Cs)
      (P3near ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G
      (fun n u => (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (P3near ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh 1 Uq))
    {N' : Type*} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1) :
    ∀ uh eh, ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).IsMax ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Lreml Uq H1 uh eh → ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Expand uh ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).QM ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).QM ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨hΓ0, -, -, hcondH⟩ := centNuisS_ingredientsU hH hKη hU hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ (A0.withReml (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))
  have hcl0 := (hcondH η0 hH.η0_mem).2.2.2
  exact covData_jointbeta_reml _ A0 X hX Ac hspan hk nobs hM hA hR hS G Uq calU LN LK hΓ0 hΓ hL hF5 hcl0 H H1 η₁
    hP hglob hsymb hCs henv hraw hlow hspec LF hAu hband hKiii (Or.inr hHb) hH1 hcl hη₁
    (hcondH η₁ (hH1 hη₁)).1.1


set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` for profile ML, centred model with nuisance (Assumption H), reduction** (profile counterpart of
`centNuis_jointbeta_reduce_c51jU`): joint maximisation of the profile criterion (regressors `Xₙ`, contrasts `Aₙ` spanning `ker Xₙᵀ`) of
`centNuisCovU` (normed by `Δ_h(η*)`) over `Uₙ × H₁`, `H₁ ⊆ H` closed, `η* ∈ H₁`. Discharged from Assumptions E–H and G at
`η*` (`centNuisS_ingredientsU`): the covariance-model identities, `Γₙ(η₀) → Γ`, the CLT of `Zₙ(η₀)`, the contiguity at
`η*` (hence of the contrast laws), the REML path and the profile far bound from the far link. Remaining: the `L²` links
(`hM`, `hA`, `hR`, `hS`), small envelopes (`hMenv`) and the grid/far-link inputs of `centNuis_jointbeta_reduce_c51jU`. -/
theorem centNuis_jointbeta_prof_reduce_c51jU (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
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
    (A0 : P3Atoms (p + 2) r (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    {Xs : Type*} [MeasurableSpace Xs] {R : L2Rep (p + 2) (P3Vec r) N Xs} {V : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hM : P3RepMatchesL2 ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) nobs (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData R V)
    (hA : P3AllMatchesL2 ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData R)
    (hR : P3RegMatchesL2 ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) R) (hS : L2RemlSide R)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, R.M n a x ≤ ε)
    (G : P3Grid ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).HypP calU Uq H H)
    (hglob : G.HypGlobalVerif nobs
      (P3near ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs
      (P3near ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu
      (fun n u => (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Δ Mh Cs)
      (P3near ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G
      (fun n u => (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (P3near ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh 1 Uq))
    {N' : Type*} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1) :
    ∀ uh eh, ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).IsMax
        (p3Lpr (M := (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk)
          (meanDataOfSpan (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData X hX Ac hspan hk)) Uq H1 uh eh → ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Expand uh ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).QM ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).QM ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨hΓ0, -, -, hcondH⟩ := centNuisS_ingredientsU hH hKη hU hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ (A0.withReml (centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))
  have hcl0 := (hcondH η0 hH.η0_mem).2.2.2
  exact covData_jointbeta_prof _ A0 X hX Ac hspan hk nobs hM hA hR hS hMenv G Uq calU LN LK hΓ0 hΓ hL hF5 hcl0 H H1 η₁
    hP hglob hsymb hCs henv hraw hlow hspec LF hAu hband hKiii (Or.inr hHb) hH1 hcl hη₁
    (hcondH η₁ (hH1 hη₁)).1.1


set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` (ML), centred model with nuisance, `HypGlobalVerif`, `P3LkKLMat` discharged, `P3LkSupMatWithin`
and `P3LkTailHS` from `HC1on`/`RegDer` of `cnRepJU` on the near set × `H` (discharged, `cnRepJ_HC1on_KU`,
`cnRepJ_RegDer_KU`); `hnear` discharged (`P3near_two_sub_cnNear_KU`).** For
`Cr ≥ C₀` (and the constant `Cn` of (N)), with the atoms `cnJAtoms … Cr Cn A0`: every joint maximiser over `Uq × H₁`
is efficient (`P3JointMLTarget … Uq H₁ Γ`), from the remaining inputs of `centNuis_jointbeta_reduce_c51jU` (see the module
docstring) and `hiβ`, `hLh`, `hcalU`. -/
theorem centNuis_jointbeta_reduce_51d_c51jU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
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
    (hΓ : Γ.PosDef) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ)
    (G : P3Grid ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Local nobs)
    (hF5 : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypP calU Uq H H)
    (hiβ : iβ = Fin.succ (Fin.last p)) (hLh : ∀ n, Lh n = Real.log (1 / h n))
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n ∧
      |centDelta Dd (L ηs) x₀ h n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| < cmEps d x₀ / 2)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs
      (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu
      (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Δ Mh Cs)
      (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G
      (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) iβ Lh 1 Uq))
    {N' : Type u} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    P3JointMLTarget ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) Uq H1 Γ := by
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  obtain ⟨C₁, Cn, hglob⟩ := cnRepJ_hypGlobalVerif_KU hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num)
    (γ := γ) hHU h2 hUc hHc hHi hN hDd hDd0 hgrid' hES
  obtain ⟨C₂, hRM⟩ := cnRepJ_repMatchesL2U hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hDd hDd0 hgrid' hES
  refine ⟨max C₁ (max C₂ 1), Cn, fun Cr hCr A0 nobs G Uq calU LN LK hL hF5 H1 hP hiβ hLh hcalU hsymb hCs henv hraw hlow hspec
    N' LF hAu hband hKiii hHb hH1 hcl η₁ hη₁ => ?_⟩
  have hnear := P3near_two_sub_cnNear_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) hiβ (fun n => rfl) hLh calU hcalU
  have hC1 := cnRepJ_HC1on_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hUc hHU hHc hHi
    2 (by norm_num) Cr
  have hDer := cnRepJ_RegDer_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hUc hHU hHc
    hHi 2 (by norm_num) Cr
  have c1 : C₁ ≤ Cr := (le_max_left _ _).trans hCr
  have c2 : max C₂ 1 ≤ Cr := (le_max_right _ _).trans hCr
  let hSig := fun (n : ℕ) (u : Fin (p + 2) → ℝ) (e : P3Vec r) =>
    (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e
  have hM := hRM Cr c2 (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0) nobs
    (fun _ _ _ _ => le_rfl)
  have hA := cnRepJ_allMatchesL2_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ)
    hDd hDd0 hgrid' Cr Cn A0 d hSig
  have hR := cnRepJ_regMatchesL2_of_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ)
    hDd hDd0 hgrid' Cr Cn A0 (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)
    (fun _ _ _ e => e) (fun _ _ _ e => e) hC1 hDer
  have hkl := cnRepJ_lkKLMat_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ) hDd hDd0
    hgrid' Cr Cn A0 d (fun n u e => (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1
      hm).Sig n (WithLp.toLp 2 u) e) nobs
  exact centNuis_jointbeta_reduce_c51jU hH hKη hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
    _ nobs (p3LkSupMatWithin_of_l2 hM hA hR) hkl (p3LkTailHS_of_l2 hM hA hR) G Uq calU LN LK hL hF5 H1 hP (hglob Cr c1 A0 d _ hnear G nobs) hsymb hCs henv hraw
    hlow hspec LF hAu hband hKiii hHb hH1 hcl η₁ hη₁


set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` (REML), centred model with nuisance, reduction with `HypGlobalVerif`, `P3RepMatchesL2`, `P3AllMatchesL2`, `L2RemlSide` discharged and `P3RegMatchesL2` (with `HC1on`/`RegDer` of `cnRepJU` on the near set × `H`) discharged; `hnear` discharged.** For `Cr ≥ C₀`, atoms `cnJAtoms … Cr Cn A00` with REML contrasts: every joint REML maximiser over `Uq × H₁` satisfies the expansion and is asymptotically `N(0,Γ⁻¹)`. -/
theorem centNuis_jointbeta_reml_reduce_51d_c51jU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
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
    (hΓ : Γ.PosDef) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (G : P3Grid ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP calU Uq H H)
    (hiβ : iβ = Fin.succ (Fin.last p)) (hLh : ∀ n, Lh n = Real.log (1 / h n))
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n ∧
      |centDelta Dd (L ηs) x₀ h n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| < cmEps d x₀ / 2)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ Mh Cs) (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0) (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh 1 Uq))
    {N' : Type u} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    ∀ uh eh, ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Lreml Uq H1 uh eh →
      ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  obtain ⟨C₁, Cn, hglob⟩ := cnRepJ_globConcl_KU hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num)
    (γ := γ) hHU h2 hUc hHc hHi hN hDd hDd0 hgrid' hES
  obtain ⟨C₂, hRM⟩ := cnRepJ_repMatchesL2U hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hDd hDd0 hgrid' hES
  obtain ⟨C₃, hRS⟩ := cnRepJ_remlSideU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hHU hDd hDd0 hgrid' hES
  refine ⟨max C₁ (max (max C₂ 1) C₃), Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs G Uq calU LN LK hL
    hF5 H1 hP hiβ hLh hcalU hsymb hCs henv hraw hlow hspec N' LF hAu hband hKiii hHb hH1 hcl η₁ hη₁ => ?_⟩
  have hnear := P3near_two_sub_cnNear_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) hiβ (fun n => rfl) hLh calU hcalU
  have hC1 := cnRepJ_HC1on_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hUc hHU hHc hHi
    2 (by norm_num) Cr
  have hDer := cnRepJ_RegDer_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hUc hHU hHc
    hHi 2 (by norm_num) Cr
  have c1 : C₁ ≤ Cr := (le_max_left _ _).trans hCr
  have c2 : max C₂ 1 ≤ Cr := ((le_max_left _ _).trans (le_max_right _ _)).trans hCr
  have c3 : C₃ ≤ Cr := ((le_max_right _ _).trans (le_max_right _ _)).trans hCr
  have hAc := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  let hSig := fun (n : ℕ) (u : Fin (p + 2) → ℝ) (e : P3Vec r) =>
    (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e
  have hM := hRM Cr c2 (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00 |>.withReml
    (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    nobs (fun _ _ _ _ => le_rfl)
  have hA := cnRepJ_allMatchesL2_reml_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ)
    hDd hDd0 hgrid' Cr Cn A00 d hSig Ac hAc
  have hR := cnRepJ_regMatchesL2_of_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ)
    hDd hDd0 hgrid' Cr Cn A00 (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00 |>.withReml
    (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    (fun _ _ _ e => e) (fun _ _ _ e => e) hC1 hDer
  exact centNuis_jointbeta_reml_reduce_c51jU hH hKη hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
    _ X hX Ac hspan hk nobs hM hA hR (hRS Cr c3) G Uq calU LN LK hL hF5 H1 hP
    (fun _ _ => hglob Cr c1 A00 d _ hnear) hsymb hCs henv hraw hlow hspec LF hAu hband hKiii hHb hH1 hcl η₁ hη₁


set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` (profile ML), centred model with nuisance**: as `centNuis_jointbeta_reml_reduce_51d_c51jU`, for the profile criterion (regressors `Xₙ`), with the small-envelope condition `hMenv` of `centNuis_jointbeta_prof_reduce_c51jU`. -/
theorem centNuis_jointbeta_prof_reduce_51d_c51jU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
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
    (hΓ : Γ.PosDef) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, (cnJRepU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).M n a x ≤ ε)
    (G : P3Grid ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP calU Uq H H)
    (hiβ : iβ = Fin.succ (Fin.last p)) (hLh : ∀ n, Lh n = Real.log (1 / h n))
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n ∧
      |centDelta Dd (L ηs) x₀ h n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| < cmEps d x₀ / 2)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ Mh Cs) (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0) (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh 1 Uq))
    {N' : Type u} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    ∀ uh eh, ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax (p3Lpr (M := ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
          (meanDataOfSpan (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData X hX Ac hspan hk)) Uq H1 uh eh →
      ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  obtain ⟨C₁, Cn, hglob⟩ := cnRepJ_globConcl_KU hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num)
    (γ := γ) hHU h2 hUc hHc hHi hN hDd hDd0 hgrid' hES
  obtain ⟨C₂, hRM⟩ := cnRepJ_repMatchesL2U hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hDd hDd0 hgrid' hES
  obtain ⟨C₃, hRS⟩ := cnRepJ_remlSideU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hHU hDd hDd0 hgrid' hES
  refine ⟨max C₁ (max (max C₂ 1) C₃), Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs hMenv G Uq calU LN LK hL
    hF5 H1 hP hiβ hLh hcalU hsymb hCs henv hraw hlow hspec N' LF hAu hband hKiii hHb hH1 hcl η₁ hη₁ => ?_⟩
  have hnear := P3near_two_sub_cnNear_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    ((centNuisDU hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) hiβ (fun n => rfl) hLh calU hcalU
  have hC1 := cnRepJ_HC1on_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hUc hHU hHc hHi
    2 (by norm_num) Cr
  have hDer := cnRepJ_RegDer_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hUc hHU hHc
    hHi 2 (by norm_num) Cr
  have c1 : C₁ ≤ Cr := (le_max_left _ _).trans hCr
  have c2 : max C₂ 1 ≤ Cr := ((le_max_left _ _).trans (le_max_right _ _)).trans hCr
  have c3 : C₃ ≤ Cr := ((le_max_right _ _).trans (le_max_right _ _)).trans hCr
  have hAc := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  let hSig := fun (n : ℕ) (u : Fin (p + 2) → ℝ) (e : P3Vec r) =>
    (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e
  have hM := hRM Cr c2 (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00 |>.withReml
    (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    nobs (fun _ _ _ _ => le_rfl)
  have hA := cnRepJ_allMatchesL2_reml_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ)
    hDd hDd0 hgrid' Cr Cn A00 d hSig Ac hAc
  have hR := cnRepJ_regMatchesL2_of_KU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ)
    hDd hDd0 hgrid' Cr Cn A00 (cnJAtoms_KU 2 hH hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00 |>.withReml
    (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    (fun _ _ _ e => e) (fun _ _ _ e => e) hC1 hDer
  exact centNuis_jointbeta_prof_reduce_c51jU hH hKη hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
    _ X hX Ac hspan hk nobs hM hA hR (hRS Cr c3) hMenv G Uq calU LN LK hL hF5 H1 hP
    (fun _ _ => hglob Cr c1 A00 d _ hnear) hsymb hCs henv hraw hlow hspec LF hAu hband hKiii hHb hH1 hcl η₁ hη₁


end redU

end MLEJets.Bridge
