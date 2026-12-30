import MLEJets.Bridge.GridCentNuisKiiiNorm_K51d

/-!
# thm:jointbeta (ML, REML, profile ML) with K(iii) in the paper's norming `Δ_h(η₀)`

* `centNuis_jointbeta{,_reml,_prof}_paper_K0_51d`: the `_paper_51d` theorems with `hKiii0` (K(iii) at `η₀` normed
  by `Δ_h(η*)`) replaced by the paper's K(iii) normed by `Δ_h(η₀)` (supp/part3.tex l.698) plus the first part of
  Assumption G at `η₀` (`hG0`; Assumption K asks E–G at `ϑ₀`, l.690), via `centKiii_eta_s_of_eta0`.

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

section paper

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_paper_K0_51d** (the paper's K(iii) norming `Δ_h(η₀)` with G at `η₀`; see `centKiii_eta_s_of_eta0`) (thm:jointbeta, supp/part3.tex l.770–816, for the centred grid model with nuisance and unknown
smoothness): every joint maximiser over `centU Θ × H₁` (`H₁ ⊆ H` closed, `η* ∈ H₁`) satisfies the conclusion, with all
inputs of the reductions discharged. Hypotheses: Assumption H with the uniformity clause of (ii) (`AssHSU`),
`|∂²_η log f| ≤ Cw_{γ'}` (`AssH2S`), `H` convex with nonempty interior, the design/grid hypotheses and Assumption G at
`η*` (`hG`, `hG2`, `hΓ`), Assumption K(i) at every `η ∈ H` (`hKη`), **`hKunifEta`** (named input: the `ω`-gradient
constant of K(i) uniform over `H`, l.775 vs l.811–812), K(ii)/K(iii) at `η₀` (`hbandK0`, `hKiii0`), the boxes
`Θ ⊆ Θ'` (`Θ` compact convex neighbourhood of `ϑ₀`, `Θ'` open convex), both inside the domain of `centModel`
(`U ∩ B(ϑ₀,1) ∩ {|β-β₀| < ε₀/2}`, the clipping of the centred model, as for `grid_paper_globalmle_unknown_full`). -/
theorem centNuis_jointbeta_paper_K0_51d (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘn : Θ ∈ 𝓝 x₀) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ)
    (H1 : Set (P3Vec r))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    P3JointMLTarget ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toModel
        (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A0)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 Γ := by
  have hK' := centKiii_eta_s_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 hDd0 hηs hG hG0 hKiii0
  apply centNuis_jointbeta_paper_51d (hKiii0 := hK')
  all_goals assumption


set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_reml_paper_K0_51d** (the paper's K(iii) norming `Δ_h(η₀)` with G at `η₀`; see `centKiii_eta_s_of_eta0`) (thm:jointbeta, supp/part3.tex l.770–816, for the centred grid model with nuisance and unknown
smoothness): every joint maximiser over `centU Θ × H₁` (`H₁ ⊆ H` closed, `η* ∈ H₁`) satisfies the conclusion, with all
inputs of the reductions discharged. Hypotheses: Assumption H with the uniformity clause of (ii) (`AssHSU`),
`|∂²_η log f| ≤ Cw_{γ'}` (`AssH2S`), `H` convex with nonempty interior, the design/grid hypotheses and Assumption G at
`η*` (`hG`, `hG2`, `hΓ`), Assumption K(i) at every `η ∈ H` (`hKη`), **`hKunifEta`** (named input: the `ω`-gradient
constant of K(i) uniform over `H`, l.775 vs l.811–812), K(ii)/K(iii) at `η₀` (`hbandK0`, `hKiii0`), the boxes
`Θ ⊆ Θ'` (`Θ` compact convex neighbourhood of `ϑ₀`, `Θ'` open convex), both inside the domain of `centModel`
(`U ∩ B(ϑ₀,1) ∩ {|β-β₀| < ε₀/2}`, the clipping of the centred model, as for `grid_paper_globalmle_unknown_full`). -/
theorem centNuis_jointbeta_reml_paper_K0_51d (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘn : Θ ∈ 𝓝 x₀) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (H1 : Set (P3Vec r))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Lreml (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hK' := centKiii_eta_s_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 hDd0 hηs hG hG0 hKiii0
  apply centNuis_jointbeta_reml_paper_51d (hKiii0 := hK')
  all_goals assumption


set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_prof_paper_K0_51d** (the paper's K(iii) norming `Δ_h(η₀)` with G at `η₀`; see `centKiii_eta_s_of_eta0`) (thm:jointbeta, supp/part3.tex l.770–816, for the centred grid model with nuisance and unknown
smoothness): every joint maximiser over `centU Θ × H₁` (`H₁ ⊆ H` closed, `η* ∈ H₁`) satisfies the conclusion, with all
inputs of the reductions discharged. Hypotheses: Assumption H with the uniformity clause of (ii) (`AssHSU`),
`|∂²_η log f| ≤ Cw_{γ'}` (`AssH2S`), `H` convex with nonempty interior, the design/grid hypotheses and Assumption G at
`η*` (`hG`, `hG2`, `hΓ`), Assumption K(i) at every `η ∈ H` (`hKη`), **`hKunifEta`** (named input: the `ω`-gradient
constant of K(i) uniform over `H`, l.775 vs l.811–812), K(ii)/K(iii) at `η₀` (`hbandK0`, `hKiii0`), the boxes
`Θ ⊆ Θ'` (`Θ` compact convex neighbourhood of `ϑ₀`, `Θ'` open convex), both inside the domain of `centModel`
(`U ∩ B(ϑ₀,1) ∩ {|β-β₀| < ε₀/2}`, the clipping of the centred model, as for `grid_paper_globalmle_unknown_full`). -/
theorem centNuis_jointbeta_prof_paper_K0_51d (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hKiii0 : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) {Θ' : Set (Jet p)}
    (hΘ' : ∀ x ∈ Θ', (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘn : Θ ∈ 𝓝 x₀) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (H1 : Set (P3Vec r))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).IsMax (p3Lpr (M := ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk))
          (meanDataOfSpan (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).toCovData X hX Ac hspan hk)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs hG Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hK' := centKiii_eta_s_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 hDd0 hηs hG hG0 hKiii0
  apply centNuis_jointbeta_prof_paper_51d (hKiii0 := hK')
  all_goals assumption


end paper

end MLEJets.Bridge
