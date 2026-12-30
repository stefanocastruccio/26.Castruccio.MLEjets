import MLEJets.Bridge.GridCentNuisPaperK0_K51d

/-!
# thm:jointbeta reductions with the comparison point decoupled from the norming

Copies of the 51b/51d reduction chain (`GridMaternJointNuis`, `GridCentNuisJoint50e`, `GridCentNuisJointRed51b`, `GridCentNuisJointRed_K51d`) in which the comparison point
`η₁ ∈ H₁` of `thm:jointbeta` (the point `(ϑ₀,η₁)` whose likelihood is lower tight, `thm:lk-main`(c3)) is a free
argument instead of the point `η*` of the norming `Δ_h(η*)`. Same proofs; the contiguity is taken at `η₁`
(`centNuisS_ingredients` gives it at every `η ∈ H`). With the norming at `η₀` (the paper's `Δ_h`), the case
`η₀ ∉ H₁` no longer needs `Δ_h(η*)` (hence no positivity `hJpos` at `η*`, G3). Theorem names: suffix `_c51j`.

No `sorry`, no `axiom`.
-/
-- from GridMaternJointNuis

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section general

variable {d q r : ℕ} {iβ : Fin q} {Lh : ℕ → ℝ} {h : ℕ → ℝ}
  {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ}
  {Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)} {Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs : ℝ}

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

/-- **`thm:jointbeta` for the centred model with nuisance (Assumption H), reduction.** Joint maximisation of the
likelihood of `centNuisCov` (normed by `Δ_h(η*)`) over `Uₙ × H₁`, `H₁ ⊆ H` closed, `η* ∈ H₁`.  The remaining hypotheses
are the grid/far-link inputs of `P3_thm_jointbeta_lan_dN` (see the module docstring). -/
theorem centNuis_jointbeta_reduce_c51j (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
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
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1) :
    P3JointMLTarget ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel A) Uq H1 Γ := by
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  have hcl0 := (hcondH η0 hH.η0_mem).2.2.2
  exact covData_jointbeta _ A nobs hsup hkl htail G Uq calU LN LK hΓ0 hΓ hL hF5 hcl0 H H1 η₁ hP hglob hsymb hCs
    henv hraw hlow hspec LF hAu hband hKiii (Or.inr hHb) hH1 hcl hη₁ (fun η hη => (hcondH η (hH1 hη)).1)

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

end MLEJets.Bridge.MaternNuisD3

-- from GridCentNuisJoint50e

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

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

set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` for REML, centred model with nuisance (Assumption H), reduction** (REML counterpart of
`centNuis_jointbeta_reduce_c51j`): joint maximisation of the REML criterion (contrasts `Aₙ` spanning `ker Xₙᵀ`) of
`centNuisCov` (normed by `Δ_h(η*)`) over `Uₙ × H₁`, `H₁ ⊆ H` closed, `η* ∈ H₁`. Discharged from Assumptions E–H and G at
`η*` (`centNuisS_ingredients`): the covariance-model identities, `Γₙ(η₀) → Γ`, the CLT of `Zₙ(η₀)`, the contiguity at
`η*` (hence of the contrast laws), the REML path and the REML far bound from the far link. Remaining: the `L²` links
(`hM`, `hA`, `hR`, `hS`) and the grid/far-link inputs of `centNuis_jointbeta_reduce_c51j`. -/
theorem centNuis_jointbeta_reml_reduce_c51j (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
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
    (A0 : P3Atoms (p + 2) r (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    {Xs : Type*} [MeasurableSpace Xs] {R : L2Rep (p + 2) (P3Vec r) N Xs} {V : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hM : P3RepMatchesL2 ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) nobs (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData R V)
    (hA : P3AllMatchesL2 ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData R)
    (hR : P3RegMatchesL2 ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) R) (hS : L2RemlSide R)
    (G : P3Grid ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).HypP calU Uq H H)
    (hglob : G.HypGlobalVerif nobs
      (P3near ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs
      (P3near ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu
      (fun n u => (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Δ Mh Cs)
      (P3near ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G
      (fun n u => (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (P3near ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh 1 Uq))
    {N' : Type*} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1) :
    ∀ uh eh, ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).IsMax ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Lreml Uq H1 uh eh → ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Expand uh ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).QM ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).QM ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ (A0.withReml (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))
  have hcl0 := (hcondH η0 hH.η0_mem).2.2.2
  exact covData_jointbeta_reml _ A0 X hX Ac hspan hk nobs hM hA hR hS G Uq calU LN LK hΓ0 hΓ hL hF5 hcl0 H H1 η₁
    hP hglob hsymb hCs henv hraw hlow hspec LF hAu hband hKiii (Or.inr hHb) hH1 hcl hη₁
    (hcondH η₁ (hH1 hη₁)).1.1

set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` for profile ML, centred model with nuisance (Assumption H), reduction** (profile counterpart of
`centNuis_jointbeta_reduce_c51j`): joint maximisation of the profile criterion (regressors `Xₙ`, contrasts `Aₙ` spanning `ker Xₙᵀ`) of
`centNuisCov` (normed by `Δ_h(η*)`) over `Uₙ × H₁`, `H₁ ⊆ H` closed, `η* ∈ H₁`. Discharged from Assumptions E–H and G at
`η*` (`centNuisS_ingredients`): the covariance-model identities, `Γₙ(η₀) → Γ`, the CLT of `Zₙ(η₀)`, the contiguity at
`η*` (hence of the contrast laws), the REML path and the profile far bound from the far link. Remaining: the `L²` links
(`hM`, `hA`, `hR`, `hS`), small envelopes (`hMenv`) and the grid/far-link inputs of `centNuis_jointbeta_reduce_c51j`. -/
theorem centNuis_jointbeta_prof_reduce_c51j (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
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
    (A0 : P3Atoms (p + 2) r (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    {Xs : Type*} [MeasurableSpace Xs] {R : L2Rep (p + 2) (P3Vec r) N Xs} {V : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ}
    (hM : P3RepMatchesL2 ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) nobs (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData R V)
    (hA : P3AllMatchesL2 ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData R)
    (hR : P3RegMatchesL2 ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) R) (hS : L2RemlSide R)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, R.M n a x ≤ ε)
    (G : P3Grid ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).HypP calU Uq H H)
    (hglob : G.HypGlobalVerif nobs
      (P3near ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh (2 * 1) calU) H)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs
      (P3near ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu
      (fun n u => (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Δ Mh Cs)
      (P3near ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G
      (fun n u => (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (P3near ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk) iβ Lh 1 Uq))
    {N' : Type*} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1) :
    ∀ uh eh, ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).IsMax
        (p3Lpr (M := (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk)
          (meanDataOfSpan (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData X hX Ac hspan hk)) Uq H1 uh eh → ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Expand uh ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).QM ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).QM ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ (A0.withReml (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))
  have hcl0 := (hcondH η0 hH.η0_mem).2.2.2
  exact covData_jointbeta_prof _ A0 X hX Ac hspan hk nobs hM hA hR hS hMenv G Uq calU LN LK hΓ0 hΓ hL hF5 hcl0 H H1 η₁
    hP hglob hsymb hCs henv hraw hlow hspec LF hAu hband hKiii (Or.inr hHb) hH1 hcl hη₁
    (hcondH η₁ (hH1 hη₁)).1.1

end centNuis

end MLEJets.Bridge

-- from GridCentNuisJointRed51b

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

set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` (ML), centred model with nuisance, `HypGlobalVerif`, `P3LkKLMat` discharged, `P3LkSupMatWithin`
and `P3LkTailHS` reduced to `HC1on`/`RegDer` of `cnRepJ` on the near set × `H`.** For
`Cr ≥ C₀` (and the constant `Cn` of (N)), with the atoms `cnJAtoms … Cr Cn A0`: every joint maximiser over `Uq × H₁`
is efficient (`P3JointMLTarget … Uq H₁ Γ`), from the remaining inputs of `centNuis_jointbeta_reduce_c51j` (see the module
docstring) and `hnear`. -/
theorem centNuis_jointbeta_reduce_51b_c51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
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
    N' LF hAu hband hKiii hHb hH1 hcl η₁ hη₁ => ?_⟩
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
  exact centNuis_jointbeta_reduce_c51j hH hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
    _ nobs (p3LkSupMatWithin_of_l2 hM hA hR) hkl (p3LkTailHS_of_l2 hM hA hR) G Uq calU LN LK hL hF5 H1 hP (hglob Cr c1 A0 d _ hnear G nobs) hsymb hCs henv hraw
    hlow hspec LF hAu hband hKiii hHb hH1 hcl η₁ hη₁

set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` (REML), centred model with nuisance, reduction with `HypGlobalVerif`, `P3RepMatchesL2`, `P3AllMatchesL2`, `L2RemlSide` discharged and `P3RegMatchesL2` reduced to `HC1on`/`RegDer` of `cnRepJ` on the near set × `H`.** For `Cr ≥ C₀`, atoms `cnJAtoms … Cr Cn A00` with REML contrasts: every joint REML maximiser over `Uq × H₁` satisfies the expansion and is asymptotically `N(0,Γ⁻¹)`. -/
theorem centNuis_jointbeta_reml_reduce_51b_c51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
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
    hF5 H1 hP hnear hsymb hCs henv hraw hlow hspec N' LF hAu hband hKiii hHb hH1 hcl η₁ hη₁ => ?_⟩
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
  exact centNuis_jointbeta_reml_reduce_c51j hH hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
    _ X hX Ac hspan hk nobs hM hA hR (hRS Cr c3) G Uq calU LN LK hL hF5 H1 hP
    (fun _ _ => hglob Cr c1 A00 d _ hnear) hsymb hCs henv hraw hlow hspec LF hAu hband hKiii hHb hH1 hcl η₁ hη₁

set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` (profile ML), centred model with nuisance**: as `centNuis_jointbeta_reml_reduce_51b_c51j`, for the profile criterion (regressors `Xₙ`), with the small-envelope condition `hMenv` of `centNuis_jointbeta_prof_reduce_c51j`. -/
theorem centNuis_jointbeta_prof_reduce_51b_c51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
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
    hF5 H1 hP hnear hsymb hCs henv hraw hlow hspec N' LF hAu hband hKiii hHb hH1 hcl η₁ hη₁ => ?_⟩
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
  exact centNuis_jointbeta_prof_reduce_c51j hH hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
    _ X hX Ac hspan hk nobs hM hA hR (hRS Cr c3) hMenv G Uq calU LN LK hL hF5 H1 hP
    (fun _ _ => hglob Cr c1 A00 d _ hnear) hsymb hCs henv hraw hlow hspec LF hAu hband hKiii hHb hH1 hcl η₁ hη₁

end red

end MLEJets.Bridge

-- from GridCentNuisJointRed_K51d

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section nearSub

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

end nearSub

section red

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}
    {iβ : Fin (p + 2)} {Lh : ℕ → ℝ} {fu : ℕ → P3Vec (p + 2) → (Fin d → ℝ) → ℝ}
    {Dr : ℕ → (Fin (p + 2) → ℝ) → (Fin d → ℝ) → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {Mh : ℕ → Fin (p + 2) → (Fin d → ℝ) → ℝ} {Cs : ℝ}

set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` (ML), centred model with nuisance, `HypGlobalVerif`, `P3LkKLMat` discharged, `P3LkSupMatWithin`
and `P3LkTailHS` from `HC1on`/`RegDer` of `cnRepJ` on the near set × `H` (discharged, `cnRepJ_HC1on_K`,
`cnRepJ_RegDer_K`); `hnear` discharged (`P3near_two_sub_cnNear_K`).** For
`Cr ≥ C₀` (and the constant `Cn` of (N)), with the atoms `cnJAtoms … Cr Cn A0`: every joint maximiser over `Uq × H₁`
is efficient (`P3JointMLTarget … Uq H₁ Γ`), from the remaining inputs of `centNuis_jointbeta_reduce_c51j` (see the module
docstring) and `hiβ`, `hLh`, `hcalU`. -/
theorem centNuis_jointbeta_reduce_51d_c51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (G : P3Grid ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Local nobs)
    (hF5 : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).HypP calU Uq H H)
    (hiβ : iβ = Fin.succ (Fin.last p)) (hLh : ∀ n, Lh n = Real.log (1 / h n))
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs
      (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu
      (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)).Δ Mh Cs)
      (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G
      (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u
        (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) iβ Lh 1 Uq))
    {N' : Type u} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    P3JointMLTarget ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) Uq H1 Γ := by
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  obtain ⟨C₁, Cn, hglob⟩ := cnRepJ_hypGlobalVerif_K hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num)
    (γ := γ) hHU h2 hHc hHi hN hDd hDd0 hgrid' hES
  obtain ⟨C₂, hRM⟩ := cnRepJ_repMatchesL2 hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hDd hDd0 hgrid' hES
  refine ⟨max C₁ (max C₂ 1), Cn, fun Cr hCr A0 nobs G Uq calU LN LK hL hF5 H1 hP hiβ hLh hcalU hsymb hCs henv hraw hlow hspec
    N' LF hAu hband hKiii hHb hH1 hcl η₁ hη₁ => ?_⟩
  have hnear := P3near_two_sub_cnNear_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) hiβ (fun n => rfl) hLh calU hcalU
  have hC1 := cnRepJ_HC1on_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hHU hHc hHi
    2 (by norm_num) Cr
  have hDer := cnRepJ_RegDer_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hHU hHc
    hHi 2 (by norm_num) Cr
  have c1 : C₁ ≤ Cr := (le_max_left _ _).trans hCr
  have c2 : max C₂ 1 ≤ Cr := (le_max_right _ _).trans hCr
  let hSig := fun (n : ℕ) (u : Fin (p + 2) → ℝ) (e : P3Vec r) =>
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e
  have hM := hRM Cr c2 (cnJAtoms_K 2 hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0) nobs
    (fun _ _ _ _ => le_rfl)
  have hA := cnRepJ_allMatchesL2_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ)
    hDd hDd0 hgrid' Cr Cn A0 d hSig
  have hR := cnRepJ_regMatchesL2_of_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ)
    hDd hDd0 hgrid' Cr Cn A0 (cnJAtoms_K 2 hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)
    (fun _ _ _ e => e) (fun _ _ _ e => e) hC1 hDer
  have hkl := cnRepJ_lkKLMat_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ) hDd hDd0
    hgrid' Cr Cn A0 d (fun n u e => (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1
      hm).Sig n (WithLp.toLp 2 u) e) nobs
  exact centNuis_jointbeta_reduce_c51j hH hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
    _ nobs (p3LkSupMatWithin_of_l2 hM hA hR) hkl (p3LkTailHS_of_l2 hM hA hR) G Uq calU LN LK hL hF5 H1 hP (hglob Cr c1 A0 d _ hnear G nobs) hsymb hCs henv hraw
    hlow hspec LF hAu hband hKiii hHb hH1 hcl η₁ hη₁

set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` (REML), centred model with nuisance, reduction with `HypGlobalVerif`, `P3RepMatchesL2`, `P3AllMatchesL2`, `L2RemlSide` discharged and `P3RegMatchesL2` (with `HC1on`/`RegDer` of `cnRepJ` on the near set × `H`) discharged; `hnear` discharged.** For `Cr ≥ C₀`, atoms `cnJAtoms … Cr Cn A00` with REML contrasts: every joint REML maximiser over `Uq × H₁` satisfies the expansion and is asymptotically `N(0,Γ⁻¹)`. -/
theorem centNuis_jointbeta_reml_reduce_51d_c51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (G : P3Grid ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP calU Uq H H)
    (hiβ : iβ = Fin.succ (Fin.last p)) (hLh : ∀ n, Lh n = Real.log (1 / h n))
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ Mh Cs) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh 1 Uq))
    {N' : Type u} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Lreml Uq H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  obtain ⟨C₁, Cn, hglob⟩ := cnRepJ_globConcl_K hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num)
    (γ := γ) hHU h2 hHc hHi hN hDd hDd0 hgrid' hES
  obtain ⟨C₂, hRM⟩ := cnRepJ_repMatchesL2 hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hDd hDd0 hgrid' hES
  obtain ⟨C₃, hRS⟩ := cnRepJ_remlSide hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hHU hDd hDd0 hgrid' hES
  refine ⟨max C₁ (max (max C₂ 1) C₃), Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs G Uq calU LN LK hL
    hF5 H1 hP hiβ hLh hcalU hsymb hCs henv hraw hlow hspec N' LF hAu hband hKiii hHb hH1 hcl η₁ hη₁ => ?_⟩
  have hnear := P3near_two_sub_cnNear_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) hiβ (fun n => rfl) hLh calU hcalU
  have hC1 := cnRepJ_HC1on_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hHU hHc hHi
    2 (by norm_num) Cr
  have hDer := cnRepJ_RegDer_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hHU hHc
    hHi 2 (by norm_num) Cr
  have c1 : C₁ ≤ Cr := (le_max_left _ _).trans hCr
  have c2 : max C₂ 1 ≤ Cr := ((le_max_left _ _).trans (le_max_right _ _)).trans hCr
  have c3 : C₃ ≤ Cr := ((le_max_right _ _).trans (le_max_right _ _)).trans hCr
  have hAc := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  let hSig := fun (n : ℕ) (u : Fin (p + 2) → ℝ) (e : P3Vec r) =>
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e
  have hM := hRM Cr c2 (cnJAtoms_K 2 hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00 |>.withReml
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    nobs (fun _ _ _ _ => le_rfl)
  have hA := cnRepJ_allMatchesL2_reml_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ)
    hDd hDd0 hgrid' Cr Cn A00 d hSig Ac hAc
  have hR := cnRepJ_regMatchesL2_of_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ)
    hDd hDd0 hgrid' Cr Cn A00 (cnJAtoms_K 2 hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00 |>.withReml
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    (fun _ _ _ e => e) (fun _ _ _ e => e) hC1 hDer
  exact centNuis_jointbeta_reml_reduce_c51j hH hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
    _ X hX Ac hspan hk nobs hM hA hR (hRS Cr c3) G Uq calU LN LK hL hF5 H1 hP
    (fun _ _ => hglob Cr c1 A00 d _ hnear) hsymb hCs henv hraw hlow hspec LF hAu hband hKiii hHb hH1 hcl η₁ hη₁

set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` (profile ML), centred model with nuisance**: as `centNuis_jointbeta_reml_reduce_51d_c51j`, for the profile criterion (regressors `Xₙ`), with the small-envelope condition `hMenv` of `centNuis_jointbeta_prof_reduce_c51j`. -/
theorem centNuis_jointbeta_prof_reduce_51d_c51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, (cnJRep hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr).M n a x ≤ ε)
    (G : P3Grid ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
    (Uq calU : ℕ → Set (P3Vec (p + 2))) (LN : P3GridNearLink G iβ Lh Uq) (LK : P3GridKLink G h fu)
    (hL : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Local nobs)
    (hF5 : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypF5)
    (H1 : Set (P3Vec r))
    (hP : ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).HypP calU Uq H H)
    (hiβ : iβ = Fin.succ (Fin.last p)) (hLh : ∀ n, Lh n = Real.log (1 / h n))
    (hcalU : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).pt n (WithLp.toLp 2 u.ofLp) ∈
      (centSlice hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
        (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm η0).Θ' n)
    (hsymb : P3PcSymbNear G h fu Dr Mh Cs (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh (2 * 1) calU))
    (hCs : 0 ≤ Cs) (henv : P3EnvNear h Mh iβ Lh)
    (hraw : P3RawNear ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh Uq)
    (hlow : P3PcKLowerFrom G h fu (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0)
      (p3mbar ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Δ Mh Cs) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh 1 Uq))
    (hspec : P3PcKSpec G (fun n u => (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).Sig n u (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).η0) (P3near ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) iβ Lh 1 Uq))
    {N' : Type u} (LF : P3GridFarLinkN G iβ Lh Uq H N')
    (hAu : G.AssABunif) (hband : G.bandK) (hKiii : G.AssKiii)
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (η₁ : P3Vec r) (hη₁ : η₁ ∈ H1),
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax (p3Lpr (M := ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
          (meanDataOfSpan (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData X hX Ac hspan hk)) Uq H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  obtain ⟨C₁, Cn, hglob⟩ := cnRepJ_globConcl_K hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num)
    (γ := γ) hHU h2 hHc hHi hN hDd hDd0 hgrid' hES
  obtain ⟨C₂, hRM⟩ := cnRepJ_repMatchesL2 hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hDd hDd0 hgrid' hES
  obtain ⟨C₃, hRS⟩ := cnRepJ_remlSide hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    (γ := γ) hHU hDd hDd0 hgrid' hES
  refine ⟨max C₁ (max (max C₂ 1) C₃), Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs hMenv G Uq calU LN LK hL
    hF5 H1 hP hiβ hLh hcalU hsymb hCs henv hraw hlow hspec N' LF hAu hband hKiii hHb hH1 hcl η₁ hη₁ => ?_⟩
  have hnear := P3near_two_sub_cnNear_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm
    ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk) hiβ (fun n => rfl) hLh calU hcalU
  have hC1 := cnRepJ_HC1on_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hHU hHc hHi
    2 (by norm_num) Cr
  have hDer := cnRepJ_RegDer_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm (γ := γ) hHU hHc
    hHi 2 (by norm_num) Cr
  have c1 : C₁ ≤ Cr := (le_max_left _ _).trans hCr
  have c2 : max C₂ 1 ≤ Cr := ((le_max_left _ _).trans (le_max_right _ _)).trans hCr
  have c3 : C₃ ≤ Cr := ((le_max_right _ _).trans (le_max_right _ _)).trans hCr
  have hAc := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  let hSig := fun (n : ℕ) (u : Fin (p + 2) → ℝ) (e : P3Vec r) =>
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e
  have hM := hRM Cr c2 (cnJAtoms_K 2 hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00 |>.withReml
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    nobs (fun _ _ _ _ => le_rfl)
  have hA := cnRepJ_allMatchesL2_reml_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ)
    hDd hDd0 hgrid' Cr Cn A00 d hSig Ac hAc
  have hR := cnRepJ_regMatchesL2_of_K hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm 2 (by norm_num) (γ := γ)
    hDd hDd0 hgrid' Cr Cn A00 (cnJAtoms_K 2 hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00 |>.withReml
    (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔ hh hh1 hm).toCovData.toCovData Ac hAc)
    (fun _ _ _ e => e) (fun _ _ _ e => e) hC1 hDer
  exact centNuis_jointbeta_prof_reduce_c51j hH hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ
    _ X hX Ac hspan hk nobs hM hA hR (hRS Cr c3) hMenv G Uq calU LN LK hL hF5 H1 hP
    (fun _ _ => hglob Cr c1 A00 d _ hnear) hsymb hCs henv hraw hlow hspec LF hAu hband hKiii hHb hH1 hcl η₁ hη₁

end red

end MLEJets.Bridge

