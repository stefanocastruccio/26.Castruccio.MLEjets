import MLEJets.Bridge.GridCentNuisRegM51b
import MLEJets.Bridge.GridCentNuisJoint50e

/-!
# `thm:jointbeta`, centred model with nuisance: reductions with `HypGlobalVerif` and the `L²` links discharged

The atoms of the centred nuisance model are now fixed to those read on the joint representation `cnRepJ Cr`
(`cnJAtoms`: nuisance atoms `cnNuisAtoms`, spectral and local atoms of `cnRepJ`, covariance of `centNuisCov` for (B)),
normed by `Δ_h(η*)`, no noise. For `Cr ≥ C₀`:

* **`centNuis_jointbeta_reduce_51b`** (ML): `centNuis_jointbeta_reduce` with `HypGlobalVerif` (`cnRepJ_hypGlobalVerif`)
  and `P3LkKLMat` (`cnRepJ_lkKLMat`) discharged, and `P3LkSupMatWithin`, `P3LkTailHS` (`p3LkSupMatWithin_of_l2`,
  `p3LkTailHS_of_l2` with `cnRepJ_repMatchesL2`, `cnRepJ_allMatchesL2`, `cnRepJ_regMatchesL2_of`) reduced to joint `C¹`
  (`HC1on`) and measurability (`RegDer`) of `cnRepJ` on the near set × `H`;
* **`centNuis_jointbeta_reml_reduce_51b`** (REML) and **`centNuis_jointbeta_prof_reduce_51b`** (profile ML):
  `centNuis_jointbeta_{reml,prof}_reduce` with `HypGlobalVerif`, `P3RepMatchesL2` (`cnRepJ_repMatchesL2`),
  `P3AllMatchesL2` (`cnRepJ_allMatchesL2_reml`), `L2RemlSide` (`cnRepJ_remlSide`) discharged, and `P3RegMatchesL2`
  reduced (`cnRepJ_regMatchesL2_of`) to joint `C¹` (`HC1on`) and measurability (`RegDer`) of `cnRepJ` on the near set
  × `H`.

New hypotheses, all in the paper: Assumption H with the uniformity clause of (ii) (`AssHSU`), thm:jointbeta's
`|∂²_η log f| ≤ C w_{γ'}` (`AssH2S`, supp/part3.tex l.774), `H` convex with nonempty interior (l.775), `Nₙ ≥ 1`; and
`hnear`: the near region `P3near … (2·1) calU` lies eventually in the near set
`{ϑ₀+Δₙu ∈ Θ'ₙ, |Δ_ββu_β| log(1/h) ≤ 1}` of the centred model (a condition on the choice of `calU`, `iβ`, `Lh`).

Still hypotheses (not discharged): `HC1on`, `RegDer` of `cnRepJ` on the near set × `H` (`L²` regularity side
conditions, not in the paper's list, see `GridCentNuisRegM51b`), the grid
structure `G` with `LN`, `LK`, `hL`, `hF5`, `hP`, `hsymb`, `henv`, `hraw`, `hlow`, `hspec`, the far link `LF`, `hAu`,
`hband`, `hKiii`, `hHb`.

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

section red

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}
    {iβ : Fin (p + 2)} {Lh : ℕ → ℝ} {fu : ℕ → P3Vec (p + 2) → (Fin d → ℝ) → ℝ}
    {Dr : ℕ → (Fin (p + 2) → ℝ) → (Fin d → ℝ) → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {Mh : ℕ → Fin (p + 2) → (Fin d → ℝ) → ℝ} {Cs : ℝ}

/-- The joint representation `cnRepJ Cr` of the centred nuisance model normed by `Δ_h(η*)`, no noise. -/
abbrev cnJRep (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (Dd : Set E) (hDd0 : 0 < (volume (closure Dd)).toReal)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    (Cr : ℝ) : L2Rep (p + 2) (P3Vec r) N (E × Fin 2) :=
  cnRepJ hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
    (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm (γ := γ) Cr

/-- The atoms of the centred nuisance model read on `cnJRep Cr` (nuisance atoms with constant `Cn`, on top of `A0`). -/
abbrev cnJAtoms (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (Dd : Set E) (hDd0 : 0 < (volume (closure Dd)).toReal)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    (Cr Cn : ℝ) (A0 : P3Atoms (p + 2) r N) : P3Atoms (p + 2) r N :=
  ((cnNuisAtoms hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm (γ := γ) Cr Cn A0).withL2Spec
    (cnJRep hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr)).withL2Local
    (cnJRep hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr) d
    (fun n u e => (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).Sig n (WithLp.toLp 2 u) e)

set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` (ML), centred model with nuisance, `HypGlobalVerif`, `P3LkKLMat` discharged, `P3LkSupMatWithin`
and `P3LkTailHS` reduced to `HC1on`/`RegDer` of `cnRepJ` on the near set × `H`.** For
`Cr ≥ C₀` (and the constant `Cn` of (N)), with the atoms `cnJAtoms … Cr Cn A0`: every joint maximiser over `Uq × H₁`
is efficient (`P3JointMLTarget … Uq H₁ Γ`), from the remaining inputs of `centNuis_jointbeta_reduce` (see the module
docstring) and `hnear`. -/
theorem centNuis_jointbeta_reduce_51b (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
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
    (hC1 : (cnJRep hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).HC1on (cnNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm) H)
    (hDer : (cnJRep hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).RegDer (cnNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm) H (cnLη hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm))
    (G : P3Grid ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Local nobs)
    (hF5 : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypP calU Uq H H)
    (hnear : ∀ᶠ n in atTop, ∀ u ∈ P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) iβ Lh (2 * 1) calU n,
      u.ofLp ∈ cnNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm n)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs
      (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu
      (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Δ Mh Cs)
      (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G
      (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) iβ Lh 1 Uq))
    {N' : Type u} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    P3JointMLTarget ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) Uq H1 Γ := by
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  obtain ⟨C₁, Cn, hglob⟩ := cnRepJ_hypGlobalVerif hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hHU h2 hHc hHi hN hDd hDd0 hgrid' hES
  obtain ⟨C₂, hRM⟩ := cnRepJ_repMatchesL2 hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hDd hDd0 hgrid' hES
  refine ⟨max C₁ (max C₂ 1), Cn, fun Cr hCr A0 nobs hC1 hDer G Uq calU LN LK hL hF5 H1 hP hnear hsymb hCs henv hraw hlow hspec
    N' LF hAu hband hKiii hHb hH1 hcl hηsH1 => ?_⟩
  have c1 : C₁ ≤ Cr := (le_max_left _ _).trans hCr
  have c2 : max C₂ 1 ≤ Cr := (le_max_right _ _).trans hCr
  let hSig := fun (n : ℕ) (u : Fin (p + 2) → ℝ) (e : P3Vec r) =>
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e
  have hM := hRM Cr c2 (cnJAtoms hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0) nobs
    (fun _ _ _ _ => le_rfl)
  have hA := cnRepJ_allMatchesL2 hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ)
    hDd hDd0 hgrid' Cr Cn A0 d hSig
  have hR := cnRepJ_regMatchesL2_of hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ)
    hDd hDd0 hgrid' Cr Cn A0 (cnJAtoms hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)
    (fun _ _ _ e => e) (fun _ _ _ e => e) hC1 hDer
  have hkl := cnRepJ_lkKLMat hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hDd hDd0
    hgrid' Cr Cn A0 d (fun n u e => (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1
      hm).Sig n (WithLp.toLp 2 u) e) nobs
  exact centNuis_jointbeta_reduce hH hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
    _ nobs (p3LkSupMatWithin_of_l2 hM hA hR) hkl (p3LkTailHS_of_l2 hM hA hR) G Uq calU LN LK hL hF5 H1 hP (hglob Cr c1 A0 d _ hnear G nobs) hsymb hCs henv hraw
    hlow hspec LF hAu hband hKiii hHb hH1 hcl hηsH1

set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` (REML), centred model with nuisance, reduction with `HypGlobalVerif`, `P3RepMatchesL2`, `P3AllMatchesL2`, `L2RemlSide` discharged and `P3RegMatchesL2` reduced to `HC1on`/`RegDer` of `cnRepJ` on the near set × `H`.** For `Cr ≥ C₀`, atoms `cnJAtoms … Cr Cn A00` with REML contrasts: every joint REML maximiser over `Uq × H₁` satisfies the expansion and is asymptotically `N(0,Γ⁻¹)`. -/
theorem centNuis_jointbeta_reml_reduce_51b (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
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
    (hC1 : (cnJRep hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).HC1on (cnNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm) H)
    (hDer : (cnJRep hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).RegDer (cnNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm) H (cnLη hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm))
    (G : P3Grid ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP calU Uq H H)
    (hnear : ∀ᶠ n in atTop, ∀ u ∈ P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh (2 * 1) calU n,
      u.ofLp ∈ cnNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm n)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ Mh Cs) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh 1 Uq))
    {N' : Type u} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Lreml Uq H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  obtain ⟨C₁, Cn, hglob⟩ := cnRepJ_globConcl hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hHU h2 hHc hHi hN hDd hDd0 hgrid' hES
  obtain ⟨C₂, hRM⟩ := cnRepJ_repMatchesL2 hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hDd hDd0 hgrid' hES
  obtain ⟨C₃, hRS⟩ := cnRepJ_remlSide hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hHU hDd hDd0 hgrid' hES
  refine ⟨max C₁ (max (max C₂ 1) C₃), Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs hC1 hDer G Uq calU LN LK hL
    hF5 H1 hP hnear hsymb hCs henv hraw hlow hspec N' LF hAu hband hKiii hHb hH1 hcl hηsH1 => ?_⟩
  have c1 : C₁ ≤ Cr := (le_max_left _ _).trans hCr
  have c2 : max C₂ 1 ≤ Cr := ((le_max_left _ _).trans (le_max_right _ _)).trans hCr
  have c3 : C₃ ≤ Cr := ((le_max_right _ _).trans (le_max_right _ _)).trans hCr
  have hAc := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  let hSig := fun (n : ℕ) (u : Fin (p + 2) → ℝ) (e : P3Vec r) =>
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e
  have hM := hRM Cr c2 (cnJAtoms hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00 |>.withReml
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    nobs (fun _ _ _ _ => le_rfl)
  have hA := cnRepJ_allMatchesL2_reml hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ)
    hDd hDd0 hgrid' Cr Cn A00 d hSig Ac hAc
  have hR := cnRepJ_regMatchesL2_of hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ)
    hDd hDd0 hgrid' Cr Cn A00 (cnJAtoms hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00 |>.withReml
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    (fun _ _ _ e => e) (fun _ _ _ e => e) hC1 hDer
  exact centNuis_jointbeta_reml_reduce hH hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
    _ X hX Ac hspan hk nobs hM hA hR (hRS Cr c3) G Uq calU LN LK hL hF5 H1 hP
    (fun _ _ => hglob Cr c1 A00 d _ hnear) hsymb hCs henv hraw hlow hspec LF hAu hband hKiii hHb hH1 hcl hηsH1

set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` (profile ML), centred model with nuisance**: as `centNuis_jointbeta_reml_reduce_51b`, for the profile criterion (regressors `Xₙ`), with the small-envelope condition `hMenv` of `centNuis_jointbeta_prof_reduce`. -/
theorem centNuis_jointbeta_prof_reduce_51b (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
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
    (hC1 : (cnJRep hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).HC1on (cnNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm) H)
    (hDer : (cnJRep hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).RegDer (cnNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm) H (cnLη hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm))
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, (cnJRep hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).M n a x ≤ ε)
    (G : P3Grid ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP calU Uq H H)
    (hnear : ∀ᶠ n in atTop, ∀ u ∈ P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh (2 * 1) calU n,
      u.ofLp ∈ cnNear hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm n)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ Mh Cs) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh 1 Uq))
    {N' : Type u} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax (p3Lpr (M := ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
          (meanDataOfSpan (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData X hX Ac hspan hk)) Uq H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  obtain ⟨C₁, Cn, hglob⟩ := cnRepJ_globConcl hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hHU h2 hHc hHi hN hDd hDd0 hgrid' hES
  obtain ⟨C₂, hRM⟩ := cnRepJ_repMatchesL2 hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hDd hDd0 hgrid' hES
  obtain ⟨C₃, hRS⟩ := cnRepJ_remlSide hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hHU hDd hDd0 hgrid' hES
  refine ⟨max C₁ (max (max C₂ 1) C₃), Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs hC1 hDer hMenv G Uq calU LN LK hL
    hF5 H1 hP hnear hsymb hCs henv hraw hlow hspec N' LF hAu hband hKiii hHb hH1 hcl hηsH1 => ?_⟩
  have c1 : C₁ ≤ Cr := (le_max_left _ _).trans hCr
  have c2 : max C₂ 1 ≤ Cr := ((le_max_left _ _).trans (le_max_right _ _)).trans hCr
  have c3 : C₃ ≤ Cr := ((le_max_right _ _).trans (le_max_right _ _)).trans hCr
  have hAc := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  let hSig := fun (n : ℕ) (u : Fin (p + 2) → ℝ) (e : P3Vec r) =>
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e
  have hM := hRM Cr c2 (cnJAtoms hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00 |>.withReml
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    nobs (fun _ _ _ _ => le_rfl)
  have hA := cnRepJ_allMatchesL2_reml hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ)
    hDd hDd0 hgrid' Cr Cn A00 d hSig Ac hAc
  have hR := cnRepJ_regMatchesL2_of hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ)
    hDd hDd0 hgrid' Cr Cn A00 (cnJAtoms hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00 |>.withReml
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    (fun _ _ _ e => e) (fun _ _ _ e => e) hC1 hDer
  exact centNuis_jointbeta_prof_reduce hH hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
    _ X hX Ac hspan hk nobs hM hA hR (hRS Cr c3) hMenv G Uq calU LN LK hL hF5 H1 hP
    (fun _ _ => hglob Cr c1 A00 d _ hnear) hsymb hCs henv hraw hlow hspec LF hAu hband hKiii hHb hH1 hcl hηsH1

end red

end MLEJets.Bridge
