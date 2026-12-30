import MLEJets.Bridge.GridCentNuisCmpRedU_51j
import MLEJets.Bridge.GridCentNuisAuxU_51j
import MLEJets.Bridge.GridCentNuisCmpTop_51j

/-!
# thm:jointbeta: far link, grid structure, local inputs on the unclipped centred nuisance model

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


section redU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}
    {iβ : Fin (p + 2)} {Lh : ℕ → ℝ} {fu : ℕ → P3Vec (p + 2) → (Fin d → ℝ) → ℝ}
    {Dr : ℕ → (Fin (p + 2) → ℝ) → (Fin d → ℝ) → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {Mh : ℕ → Fin (p + 2) → (Fin d → ℝ) → ℝ} {Cs : ℝ}

set_option maxHeartbeats 3200000 in
/-- **centNuis_jointbeta_reduce_far_51d_c51jU**: `centNuis_jointbeta_reduce_51d_c51jU` with the far link (`centNuisFarLinkU`), the envelope input `henv`
(`centEnvNear`), the raw bound `hraw` (`centNuisRawNearU`) discharged, for the paper's box `Θ`, `Uq = centU Θ`,
`iβ = β`, `Lh = log(1/h)`, `Mh = centEnv`. New inputs: K(i) at every `η ∈ H` (`hKη`), `hKunifEta`, K(ii) at `η₀`
(`hbandK0`), `Θ` compact convex with `ϑ₀ ∈ Θ` inside the domain of `centModel`. -/
theorem centNuis_jointbeta_reduce_far_51d_c51jU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ)
    (G : P3Grid ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)))
    (calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G (iBeta p) (fun n => Real.log (1 / h n)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))) (LK : P3GridKLink G h fu)
    (hL : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Local nobs)
    (hF5 : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypP calU (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n ∧
      |centDelta Dd (L ηs) x₀ h n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| < cmEps d x₀ / 2)
    (hsymb : P3PcSymbNear G h fu Dr (fun n a ω => centEnv γ (h n) a ω) Cs
      (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) calU))
    (hCs : 0 ≤ Cs)
    (hlow : P3PcKLowerFrom G h fu
      (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Δ (fun n a ω => centEnv γ (h n) a ω) Cs)
      (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hspec : P3PcKSpec G
      (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    P3JointMLTarget ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 Γ := by
  obtain ⟨C₀, Cn, hred⟩ := centNuis_jointbeta_reduce_51d_c51jU hHU h2 hHc hHi hKη hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ (iβ := iBeta p) (Lh := fun n => Real.log (1 / h n)) (Mh := fun n a ω => centEnv γ (h n) a ω)
    (fu := fu) (Dr := Dr) (Cs := Cs)
  refine ⟨C₀, Cn, fun Cr hCr A0 nobs G calU LN LK hL hF5 H1 hP hcalU hsymb hCs hlow hspec hAu hband hKiii hHb hH1 hcl η₁ hη₁ => ?_⟩
  exact hred Cr hCr A0 nobs G (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) calU LN LK hL hF5 H1 hP rfl (fun _ => rfl) hcalU hsymb hCs (centEnvNear (fun j => ((hHU.toAssHS.F ηs hηs).order j).1) hh hh1 htend) (centNuisRawNearU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ (R := (hΘc.isBounded.subset_closedBall x₀).choose) (fun x hx => Metric.mem_closedBall.1 ((hΘc.isBounded.subset_closedBall x₀).choose_spec hx)) _) hlow hspec (centNuisFarLinkUU (hH := hHU.toAssHS) (hU := hU) (hx₀ := hx₀) (N := N) (Δ := centDelta Dd (L ηs) x₀ h) (noise := none) (h := h) (m := m) (hΔ := (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG)) (hh := hh) (hh1 := hh1) (hm := hm) hKη hd htend hHc hKunifEta hbandK0 hDd (interior_nonempty_of_volume hDd0 hDf) hgrid hΘc hΘv hx₀Θ (fun x hx => (hΘ x hx).1) _ G) hAu hband hKiii hHb hH1 hcl η₁ hη₁


set_option maxHeartbeats 3200000 in
/-- **centNuis_jointbeta_reml_reduce_far_51d_c51jU**: `centNuis_jointbeta_reml_reduce_51d_c51jU` with the far link (`centNuisFarLinkU`), the envelope input `henv`
(`centEnvNear`), the raw bound `hraw` (`centNuisRawNearU`) discharged, for the paper's box `Θ`, `Uq = centU Θ`,
`iβ = β`, `Lh = log(1/h)`, `Mh = centEnv`. New inputs: K(i) at every `η ∈ H` (`hKη`), `hKunifEta`, K(ii) at `η₀`
(`hbandK0`), `Θ` compact convex with `ϑ₀ ∈ Θ` inside the domain of `centModel`. -/
theorem centNuis_jointbeta_reml_reduce_far_51d_c51jU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (G : P3Grid ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
    (calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G (iBeta p) (fun n => Real.log (1 / h n)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))) (LK : P3GridKLink G h fu)
    (hL : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP calU (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n ∧
      |centDelta Dd (L ηs) x₀ h n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| < cmEps d x₀ / 2)
    (hsymb : P3PcSymbNear G h fu Dr (fun n a ω => centEnv γ (h n) a ω) Cs (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) calU))
    (hCs : 0 ≤ Cs)
    (hlow : P3PcKLowerFrom G h fu (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ (fun n a ω => centEnv γ (h n) a ω) Cs) (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hspec : P3PcKSpec G (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0) (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    ∀ uh eh, ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Lreml (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hred⟩ := centNuis_jointbeta_reml_reduce_51d_c51jU hHU h2 hHc hHi hKη hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ (iβ := iBeta p) (Lh := fun n => Real.log (1 / h n)) (Mh := fun n a ω => centEnv γ (h n) a ω)
    (fu := fu) (Dr := Dr) (Cs := Cs)
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs G calU LN LK hL hF5 H1 hP hcalU hsymb hCs hlow hspec hAu hband hKiii hHb hH1 hcl η₁ hη₁ => ?_⟩
  exact hred Cr hCr A00 X hX Ac hspan hk nobs G (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) calU LN LK hL hF5 H1 hP rfl (fun _ => rfl) hcalU hsymb hCs (centEnvNear (fun j => ((hHU.toAssHS.F ηs hηs).order j).1) hh hh1 htend) (centNuisRawNearU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ (R := (hΘc.isBounded.subset_closedBall x₀).choose) (fun x hx => Metric.mem_closedBall.1 ((hΘc.isBounded.subset_closedBall x₀).choose_spec hx)) _) hlow hspec (centNuisFarLinkUU (hH := hHU.toAssHS) (hU := hU) (hx₀ := hx₀) (N := N) (Δ := centDelta Dd (L ηs) x₀ h) (noise := none) (h := h) (m := m) (hΔ := (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG)) (hh := hh) (hh1 := hh1) (hm := hm) hKη hd htend hHc hKunifEta hbandK0 hDd (interior_nonempty_of_volume hDd0 hDf) hgrid hΘc hΘv hx₀Θ (fun x hx => (hΘ x hx).1) _ G) hAu hband hKiii hHb hH1 hcl η₁ hη₁


set_option maxHeartbeats 3200000 in
/-- **centNuis_jointbeta_prof_reduce_far_51d_c51jU**: `centNuis_jointbeta_prof_reduce_51d_c51jU` with the far link (`centNuisFarLinkU`), the envelope input `henv`
(`centEnvNear`), the raw bound `hraw` (`centNuisRawNearU`) discharged, for the paper's box `Θ`, `Uq = centU Θ`,
`iβ = β`, `Lh = log(1/h)`, `Mh = centEnv`. New inputs: K(i) at every `η ∈ H` (`hKη`), `hKunifEta`, K(ii) at `η₀`
(`hbandK0`), `Θ` compact convex with `ϑ₀ ∈ Θ` inside the domain of `centModel`. -/
theorem centNuis_jointbeta_prof_reduce_far_51d_c51jU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, (cnJRepU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).M n a x ≤ ε)
    (G : P3Grid ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
    (calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G (iBeta p) (fun n => Real.log (1 / h n)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))) (LK : P3GridKLink G h fu)
    (hL : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP calU (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n ∧
      |centDelta Dd (L ηs) x₀ h n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| < cmEps d x₀ / 2)
    (hsymb : P3PcSymbNear G h fu Dr (fun n a ω => centEnv γ (h n) a ω) Cs (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) (2 * 1) calU))
    (hCs : 0 ≤ Cs)
    (hlow : P3PcKLowerFrom G h fu (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ (fun n a ω => centEnv γ (h n) a ω) Cs) (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hspec : P3PcKSpec G (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0) (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    ∀ uh eh, ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax (p3Lpr (M := ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
          (meanDataOfSpan (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData X hX Ac hspan hk)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hred⟩ := centNuis_jointbeta_prof_reduce_51d_c51jU hHU h2 hHc hHi hKη hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ (iβ := iBeta p) (Lh := fun n => Real.log (1 / h n)) (Mh := fun n a ω => centEnv γ (h n) a ω)
    (fu := fu) (Dr := Dr) (Cs := Cs)
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs hMenv G calU LN LK hL hF5 H1 hP hcalU hsymb hCs hlow hspec hAu hband hKiii hHb hH1 hcl η₁ hη₁ => ?_⟩
  exact hred Cr hCr A00 X hX Ac hspan hk nobs hMenv G (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) calU LN LK hL hF5 H1 hP rfl (fun _ => rfl) hcalU hsymb hCs (centEnvNear (fun j => ((hHU.toAssHS.F ηs hηs).order j).1) hh hh1 htend) (centNuisRawNearU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ (R := (hΘc.isBounded.subset_closedBall x₀).choose) (fun x hx => Metric.mem_closedBall.1 ((hΘc.isBounded.subset_closedBall x₀).choose_spec hx)) _) hlow hspec (centNuisFarLinkUU (hH := hHU.toAssHS) (hU := hU) (hx₀ := hx₀) (N := N) (Δ := centDelta Dd (L ηs) x₀ h) (noise := none) (h := h) (m := m) (hΔ := (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG)) (hh := hh) (hh1 := hh1) (hm := hm) hKη hd htend hHc hKunifEta hbandK0 hDd (interior_nonempty_of_volume hDd0 hDf) hgrid hΘc hΘv hx₀Θ (fun x hx => (hΘ x hx).1) _ G) hAu hband hKiii hHb hH1 hcl η₁ hη₁


set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_reduce_grid_51d_c51jU**: `centNuis_jointbeta_reduce_far_51d_c51jU` with the grid structure fixed to `cnGridU` (atoms = the paper's
assumptions K(i) at every `η` with `hKunifEta`, K(ii)/K(iii) at `η₀`, Assumption H, thm:jointbeta's `|∂²_η log f| ≤ Cw_{γ'}`),
`calU = centU Θ'`, and `LN`, `LK`, `hcalU`, `hsymb` (for every `Cs ≥ Cs₀`), `hspec`, `hAu`, `hband`, `hKiii`, `hHb`
discharged. Remaining: `hL`, `hF5`, `hP`, `hlow` (and `hMenv` for the profile criterion). -/
theorem centNuis_jointbeta_reduce_grid_51d_c51jU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ Cs₀ : ℝ, ∀ Cs, Cs₀ ≤ Cs → ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ)
    (hL : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Local nobs)
    (hF5 : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypP (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hlow : P3PcKLowerFrom (cnGridU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) h (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN
      (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Δ (fun n a ω => centEnv γ (h n) a ω) Cs)
      (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    P3JointMLTarget ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 Γ := by
  have hΔ := centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hHU.toAssHS.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  have hscale := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔ n a).le) hES
  obtain ⟨Cb, hCb, hsymb0⟩ := cnGrid_pcSymbNearU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ htend (Θ' := Θ') (fun x hx => (hΘ' x hx).1)
  refine ⟨Cb, fun Cs hCs => ?_⟩
  obtain ⟨C₀, Cn, hred⟩ := centNuis_jointbeta_reduce_far_51d_c51jU hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ (fu := (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN)
    (Dr := (fun n v ω => (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).DrN n v η0 (WithLp.toLp 2 ω, 0))) (Cs := Cs)
  have hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) n,
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n ∧
      |centDelta Dd (L ηs) x₀ h n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 :=
    Eventually.of_forall fun n u hu => by
      rw [WithLp.toLp_ofLp]
      exact ⟨(hΘ' _ hu).1, centU_beta_lt (fun x hx => (hΘ' x hx).2) hu⟩
  refine ⟨C₀, Cn, fun Cr hCr A0 nobs hL hF5 H1 hP hlow hH1 hcl η₁ hη₁ => ?_⟩
  exact hred Cr hCr A0 nobs (cnGridU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (cnGrid_nearLinkU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ hΘ (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0) htend hscale) (cnGrid_kLinkU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) hL hF5 H1 hP hcalU0 ((hsymb0 (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).mono hCs (fun n a ω => mul_nonneg (hΔ n a).le (centEnv_nonneg _ a ω))) (hCb.trans hCs) hlow (cnGrid_pcKSpecU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0) htend _) ⟨hKη, hKunifEta⟩ hbandK0 hKiii0 ⟨hHU.toAssHS, C2, d2ηL, h2⟩ hH1 hcl η₁ hη₁


set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_reml_reduce_grid_51d_c51jU**: `centNuis_jointbeta_reml_reduce_far_51d_c51jU` with the grid structure fixed to `cnGridU` (atoms = the paper's
assumptions K(i) at every `η` with `hKunifEta`, K(ii)/K(iii) at `η₀`, Assumption H, thm:jointbeta's `|∂²_η log f| ≤ Cw_{γ'}`),
`calU = centU Θ'`, and `LN`, `LK`, `hcalU`, `hsymb` (for every `Cs ≥ Cs₀`), `hspec`, `hAu`, `hband`, `hKiii`, `hHb`
discharged. Remaining: `hL`, `hF5`, `hP`, `hlow` (and `hMenv` for the profile criterion). -/
theorem centNuis_jointbeta_reml_reduce_grid_51d_c51jU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ Cs₀ : ℝ, ∀ Cs, Cs₀ ≤ Cs → ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (hL : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hlow : P3PcKLowerFrom (cnGridU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) h (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ (fun n a ω => centEnv γ (h n) a ω) Cs) (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    ∀ uh eh, ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Lreml (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hΔ := centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hHU.toAssHS.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  have hscale := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔ n a).le) hES
  obtain ⟨Cb, hCb, hsymb0⟩ := cnGrid_pcSymbNearU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ htend (Θ' := Θ') (fun x hx => (hΘ' x hx).1)
  refine ⟨Cb, fun Cs hCs => ?_⟩
  obtain ⟨C₀, Cn, hred⟩ := centNuis_jointbeta_reml_reduce_far_51d_c51jU hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ (fu := (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN)
    (Dr := (fun n v ω => (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).DrN n v η0 (WithLp.toLp 2 ω, 0))) (Cs := Cs)
  have hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) n,
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n ∧
      |centDelta Dd (L ηs) x₀ h n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 :=
    Eventually.of_forall fun n u hu => by
      rw [WithLp.toLp_ofLp]
      exact ⟨(hΘ' _ hu).1, centU_beta_lt (fun x hx => (hΘ' x hx).2) hu⟩
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs hL hF5 H1 hP hlow hH1 hcl η₁ hη₁ => ?_⟩
  exact hred Cr hCr A00 X hX Ac hspan hk nobs (cnGridU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (cnGrid_nearLinkU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ hΘ ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) htend hscale) (cnGrid_kLinkU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) hL hF5 H1 hP hcalU0 ((hsymb0 ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))).mono hCs (fun n a ω => mul_nonneg (hΔ n a).le (centEnv_nonneg _ a ω))) (hCb.trans hCs) hlow (cnGrid_pcKSpecU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) htend _) ⟨hKη, hKunifEta⟩ hbandK0 hKiii0 ⟨hHU.toAssHS, C2, d2ηL, h2⟩ hH1 hcl η₁ hη₁


set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_prof_reduce_grid_51d_c51jU**: `centNuis_jointbeta_prof_reduce_far_51d_c51jU` with the grid structure fixed to `cnGridU` (atoms = the paper's
assumptions K(i) at every `η` with `hKunifEta`, K(ii)/K(iii) at `η₀`, Assumption H, thm:jointbeta's `|∂²_η log f| ≤ Cw_{γ'}`),
`calU = centU Θ'`, and `LN`, `LK`, `hcalU`, `hsymb` (for every `Cs ≥ Cs₀`), `hspec`, `hAu`, `hband`, `hKiii`, `hHb`
discharged. Remaining: `hL`, `hF5`, `hP`, `hlow` (and `hMenv` for the profile criterion). -/
theorem centNuis_jointbeta_prof_reduce_grid_51d_c51jU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ Cs₀ : ℝ, ∀ Cs, Cs₀ ≤ Cs → ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, (cnJRepU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).M n a x ≤ ε)
    (hL : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hlow : P3PcKLowerFrom (cnGridU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) h (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ (fun n a ω => centEnv γ (h n) a ω) Cs) (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    ∀ uh eh, ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax (p3Lpr (M := ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
          (meanDataOfSpan (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData X hX Ac hspan hk)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hΔ := centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hHU.toAssHS.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  have hscale := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔ n a).le) hES
  obtain ⟨Cb, hCb, hsymb0⟩ := cnGrid_pcSymbNearU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ htend (Θ' := Θ') (fun x hx => (hΘ' x hx).1)
  refine ⟨Cb, fun Cs hCs => ?_⟩
  obtain ⟨C₀, Cn, hred⟩ := centNuis_jointbeta_prof_reduce_far_51d_c51jU hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ (fu := (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN)
    (Dr := (fun n v ω => (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).DrN n v η0 (WithLp.toLp 2 ω, 0))) (Cs := Cs)
  have hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) n,
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n ∧
      |centDelta Dd (L ηs) x₀ h n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 :=
    Eventually.of_forall fun n u hu => by
      rw [WithLp.toLp_ofLp]
      exact ⟨(hΘ' _ hu).1, centU_beta_lt (fun x hx => (hΘ' x hx).2) hu⟩
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs hMenv hL hF5 H1 hP hlow hH1 hcl η₁ hη₁ => ?_⟩
  exact hred Cr hCr A00 X hX Ac hspan hk nobs hMenv (cnGridU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (cnGrid_nearLinkU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ hΘ ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) htend hscale) (cnGrid_kLinkU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) hL hF5 H1 hP hcalU0 ((hsymb0 ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))).mono hCs (fun n a ω => mul_nonneg (hΔ n a).le (centEnv_nonneg _ a ω))) (hCb.trans hCs) hlow (cnGrid_pcKSpecU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) htend _) ⟨hKη, hKunifEta⟩ hbandK0 hKiii0 ⟨hHU.toAssHS, C2, d2ηL, h2⟩ hH1 hcl η₁ hη₁


set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_reduce_loc_51d_c51jU**: `centNuis_jointbeta_reduce_grid_51d_c51jU` with `hL` (`Local`) and `hF5` discharged (`cnJ_localF5U`).
Remaining: `hP`, `hlow` (and `hMenv` for the profile criterion). -/
theorem centNuis_jointbeta_reduce_loc_51d_c51jU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ Cs₀ : ℝ, ∀ Cs, Cs₀ ≤ Cs → ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypP (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hlow : P3PcKLowerFrom (cnGridU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) h (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN
      (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Δ (fun n a ω => centEnv γ (h n) a ω) Cs)
      (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    P3JointMLTarget ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 Γ := by
  obtain ⟨Cb, hgr⟩ := centNuis_jointbeta_reduce_grid_51d_c51jU hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hKiii0 hΘ'
  obtain ⟨C3, hloc⟩ := cnJ_localF5U hHU hKη hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
  refine ⟨Cb, fun Cs hCs => ?_⟩
  obtain ⟨C₀, Cn, hred⟩ := hgr Cs hCs
  refine ⟨max C₀ C3, Cn, fun Cr hCr A0 nobs H1 hP hlow hH1 hcl η₁ hη₁ => ?_⟩
  obtain ⟨hL, hF5⟩ := hloc Cr ((le_max_right _ _).trans hCr) Cn A0 nobs
  exact hred Cr ((le_max_left _ _).trans hCr) A0 nobs hL hF5 H1 hP hlow hH1 hcl η₁ hη₁


set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_reml_reduce_loc_51d_c51jU**: `centNuis_jointbeta_reml_reduce_grid_51d_c51jU` with `hL` (`Local`) and `hF5` discharged (`cnJ_localF5U`).
Remaining: `hP`, `hlow` (and `hMenv` for the profile criterion). -/
theorem centNuis_jointbeta_reml_reduce_loc_51d_c51jU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ Cs₀ : ℝ, ∀ Cs, Cs₀ ≤ Cs → ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hlow : P3PcKLowerFrom (cnGridU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) h (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ (fun n a ω => centEnv γ (h n) a ω) Cs) (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    ∀ uh eh, ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Lreml (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨Cb, hgr⟩ := centNuis_jointbeta_reml_reduce_grid_51d_c51jU hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hKiii0 hΘ'
  obtain ⟨C3, hloc⟩ := cnJ_localF5U hHU hKη hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
  refine ⟨Cb, fun Cs hCs => ?_⟩
  obtain ⟨C₀, Cn, hred⟩ := hgr Cs hCs
  refine ⟨max C₀ C3, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs H1 hP hlow hH1 hcl η₁ hη₁ => ?_⟩
  obtain ⟨hL, hF5⟩ := hloc Cr ((le_max_right _ _).trans hCr) Cn A00 nobs
  exact hred Cr ((le_max_left _ _).trans hCr) A00 X hX Ac hspan hk nobs hL hF5 H1 hP hlow hH1 hcl η₁ hη₁


set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_prof_reduce_loc_51d_c51jU**: `centNuis_jointbeta_prof_reduce_grid_51d_c51jU` with `hL` (`Local`) and `hF5` discharged (`cnJ_localF5U`).
Remaining: `hP`, `hlow` (and `hMenv` for the profile criterion). -/
theorem centNuis_jointbeta_prof_reduce_loc_51d_c51jU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    {Θ : Set (Jet p)} (hbandK0 : centBandK (L η0) x₀ Θ h) (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hx₀Θ : x₀ ∈ Θ)
    (hΘ : ∀ x ∈ Θ, x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2) :
    ∃ Cs₀ : ℝ, ∀ Cs, Cs₀ ≤ Cs → ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, (cnJRepU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).M n a x ≤ ε)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP (centU x₀ Θ' h (centDelta Dd (L ηs) x₀ h)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H H)
    (hlow : P3PcKLowerFrom (cnGridU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm Θ ((cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00).withReml (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) h (centSliceU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).fuN (fun n u => (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ (fun n a ω => centEnv γ (h n) a ω) Cs) (P3near ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h))))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    ∀ uh eh, ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax (p3Lpr (M := ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
          (meanDataOfSpan (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData X hX Ac hspan hk)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨Cb, hgr⟩ := centNuis_jointbeta_prof_reduce_grid_51d_c51jU hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG hG2 hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hKiii0 hΘ'
  obtain ⟨C3, hloc⟩ := cnJ_localF5U hHU hKη hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
  refine ⟨Cb, fun Cs hCs => ?_⟩
  obtain ⟨C₀, Cn, hred⟩ := hgr Cs hCs
  refine ⟨max C₀ C3, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs hMenv H1 hP hlow hH1 hcl η₁ hη₁ => ?_⟩
  obtain ⟨hL, hF5⟩ := hloc Cr ((le_max_right _ _).trans hCr) Cn A00 nobs
  exact hred Cr ((le_max_left _ _).trans hCr) A00 X hX Ac hspan hk nobs hMenv hL hF5 H1 hP hlow hH1 hcl η₁ hη₁


end redU

end MLEJets.Bridge
