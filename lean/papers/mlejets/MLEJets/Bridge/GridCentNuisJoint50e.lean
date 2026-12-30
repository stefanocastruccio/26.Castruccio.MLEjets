import MLEJets.Bridge.GridJointCovData50e
import MLEJets.Bridge.GridMaternJointNuis

/-!
# `thm:jointbeta` for REML and profile ML, centred model with nuisance: reductions

REML and profile counterparts of `centNuis_jointbeta_reduce` (`GridMaternJointNuis`): joint maximisation over
`Uₙ × H₁` (`H₁ ⊆ H` closed, `η* ∈ H₁`) for the centred model with nuisance `centNuisCov` (unknown smoothness), with
REML atoms of contrasts `Aₙ` spanning `ker Xₙᵀ`. Proof: `covData_jointbeta_reml` / `covData_jointbeta_prof` with the
ingredients `centNuisS_ingredients` (Assumptions E–H, G at `η*`).

What is NOT discharged (as for ML in `centNuis_jointbeta_reduce`): the `L²` links `hM/hA/hR/hS` (and `hMenv` for the
profile criterion), the grid structure `G` with near/K links, `hL`, `hF5`, `HypP calU U H H`, `HypGlobalVerif` in the
`AssH H ∧ AssH2` branch, `hsymb`, `henv`, `hraw`, `hlow`, `hspec`, the far link `P3GridFarLinkN … H`, `hAu`, `hband`,
`hKiii`.

No `sorry`, no `axiom`.
-/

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
`centNuis_jointbeta_reduce`): joint maximisation of the REML criterion (contrasts `Aₙ` spanning `ker Xₙᵀ`) of
`centNuisCov` (normed by `Δ_h(η*)`) over `Uₙ × H₁`, `H₁ ⊆ H` closed, `η* ∈ H₁`. Discharged from Assumptions E–H and G at
`η*` (`centNuisS_ingredients`): the covariance-model identities, `Γₙ(η₀) → Γ`, the CLT of `Zₙ(η₀)`, the contiguity at
`η*` (hence of the contrast laws), the REML path and the REML far bound from the far link. Remaining: the `L²` links
(`hM`, `hA`, `hR`, `hS`) and the grid/far-link inputs of `centNuis_jointbeta_reduce`. -/
theorem centNuis_jointbeta_reml_reduce (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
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
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1) :
    ∀ uh eh, ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).IsMax ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Lreml Uq H1 uh eh → ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Expand uh ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).QM ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).QM ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ (A0.withReml (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))
  have hcl0 := (hcondH η0 hH.η0_mem).2.2.2
  exact covData_jointbeta_reml _ A0 X hX Ac hspan hk nobs hM hA hR hS G Uq calU LN LK hΓ0 hΓ hL hF5 hcl0 H H1 ηs
    hP hglob hsymb hCs henv hraw hlow hspec LF hAu hband hKiii (Or.inr hHb) hH1 hcl hηsH1
    (hcondH ηs (hH1 hηsH1)).1.1

set_option maxHeartbeats 3200000 in
/-- **`thm:jointbeta` for profile ML, centred model with nuisance (Assumption H), reduction** (profile counterpart of
`centNuis_jointbeta_reduce`): joint maximisation of the profile criterion (regressors `Xₙ`, contrasts `Aₙ` spanning `ker Xₙᵀ`) of
`centNuisCov` (normed by `Δ_h(η*)`) over `Uₙ × H₁`, `H₁ ⊆ H` closed, `η* ∈ H₁`. Discharged from Assumptions E–H and G at
`η*` (`centNuisS_ingredients`): the covariance-model identities, `Γₙ(η₀) → Γ`, the CLT of `Zₙ(η₀)`, the contiguity at
`η*` (hence of the contrast laws), the REML path and the profile far bound from the far link. Remaining: the `L²` links
(`hM`, `hA`, `hR`, `hS`), small envelopes (`hMenv`) and the grid/far-link inputs of `centNuis_jointbeta_reduce`. -/
theorem centNuis_jointbeta_prof_reduce (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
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
    (hHb : G.AssH H ∧ G.AssH2) (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1) :
    ∀ uh eh, ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).IsMax
        (p3Lpr (M := (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk)
          (meanDataOfSpan (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData X hX Ac hspan hk)) Uq H1 uh eh → ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).Expand uh ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).QM ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).QM ((centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel A0 X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ (A0.withReml (centNuisD hH hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))
  have hcl0 := (hcondH η0 hH.η0_mem).2.2.2
  exact covData_jointbeta_prof _ A0 X hX Ac hspan hk nobs hM hA hR hS hMenv G Uq calU LN LK hΓ0 hΓ hL hF5 hcl0 H H1 ηs
    hP hglob hsymb hCs henv hraw hlow hspec LF hAu hband hKiii (Or.inr hHb) hH1 hcl hηsH1
    (hcondH ηs (hH1 hηsH1)).1.1

end centNuis

end MLEJets.Bridge
