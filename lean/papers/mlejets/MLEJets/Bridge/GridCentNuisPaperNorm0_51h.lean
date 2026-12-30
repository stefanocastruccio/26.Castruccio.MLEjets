import MLEJets.Bridge.GridCentNuisPaperG0_51h
import MLEJets.Bridge.GridMaternClause4Nuis

/-!
# thm:jointbeta (ML) in the paper's norming `Δ_h(η₀)` for any comparison point `η* ∈ H₁`

`centNuis_jointbeta_paper_norm0_51h` (ML), `centNuis_jointbeta_reml_paper_norm0_51h` (REML),
`centNuis_jointbeta_prof_paper_norm0_51h` (profile ML): see their docstrings. No `sorry`, no `axiom`.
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
/-- **centNuis_jointbeta_paper_norm0_51h** (thm:jointbeta, ML, supp/part3.tex l.770–816, in the paper's norming
`Δ_h = Δ_h(η₀)` for any comparison point `η* ∈ H₁`, Assumption G only at `η₀`): for every closed `H₁ ⊆ H` with
`η* ∈ H₁` and every joint maximiser `(ϑ̂, η̂)` of the likelihood over `Θ × H₁` (written in the local coordinates
`ûₙ = Δ_h(η*)⁻¹(ϑ̂^c-ϑ^c₀)` of `centU`), `Δ_h(η₀)⁻¹(ϑ̂^c-ϑ^c₀) = diag(Δ_h(η*)/Δ_h(η₀))ûₙ` satisfies
`= Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀` in the model normed by `Δ_h(η₀)`, and `⇒ N(0,Γ⁻¹)` when measurable.
`lem:pc-norm` is used twice: Assumption G at `η*` from G at `η₀` (`AssHS.assG_eta_of_eta0`, with `hJpos`) and the
change of norming (`centNuisCov_expand_norm`, `Δ_h(η*)/Δ_h(η₀) → 1`). -/
theorem centNuis_jointbeta_paper_norm0_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω)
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
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N),
    let D0 := (centNuisCov hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData
    ∀ (B : P3Atoms (p + 2) r D0.N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → ηs ∈ H1 →
    let Ps := (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).toModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A0)
    let P0 := D0.toModel B
    ∀ (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) eh,
      Ps.IsMax Ps.L (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      P0.Expand (fun n (ω : ∀ k, Fin (N k) → ℝ) => P3act (Matrix.diagonal fun a =>
        centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) η0 ∧
      ((∀ n, AEMeasurable (fun ω : P0.Ω => P3act (Matrix.diagonal fun a =>
          centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) (P0.QM η0)) →
        TendstoInDistribution (fun n (ω : P0.Ω) => P3act (Matrix.diagonal fun a =>
          centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) atTop id
          (fun _ => P0.QM η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hH := hHU.toAssHS
  have GS := AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_paper_G0_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hηs hG20 hJpos hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn
  refine ⟨C₀, Cn, fun Cr hCr A0 => ?_⟩
  intro D0 B nobs H1 hH1 hcl hηsH1 Ps P0 uh eh hmax
  have hΔs := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 GS.1
  have hΔ0 := centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0
  obtain ⟨hexp1, -⟩ := hT Cr hCr A0 nobs H1 hH1 hcl hηsH1 uh eh hmax
  obtain ⟨hΓs, -, -, -, -, hcondS⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs GS.1 GS.2.1 hΓ (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A0)
  obtain ⟨hΓ0, -, -, -, -, hcond0⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hH.η0_mem hG0 hG20 hΓ B
  obtain ⟨-, -, -, hclt1⟩ := hcondS η0 hH.η0_mem
  have hexp0 := centNuisCov_expand_norm hH hU hUc hx₀ N _ _ none h m hΔs hΔ0 hh hh1 hm _ B hΓ η0 uh GS.2.2 hΓs hΓ0
    hclt1 hexp1
  obtain ⟨-, -, -, hclt0⟩ := hcond0 η0 hH.η0_mem
  exact ⟨hexp0, fun hm' => P0.asN_of_expand hexp0 hclt0 hΓ0 hΓ hm'⟩

set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_reml_paper_norm0_51h** (thm:jointbeta, REML, supp/part3.tex l.770–816, in the paper's
norming `Δ_h = Δ_h(η₀)` for any comparison point `η* ∈ H₁`, Assumption G only at `η₀`): as
`centNuis_jointbeta_paper_norm0_51h` for the REML maximiser (regressors `Xₙ` injective, contrasts `Aₙ` spanning
`ker Xₙᵀ`): `Δ_h(η₀)⁻¹(ϑ̂^c-ϑ^c₀) = diag(Δ_h(η*)/Δ_h(η₀))ûₙ = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀` in the model normed
by `Δ_h(η₀)`, and `⇒ N(0,Γ⁻¹)` when measurable. -/
theorem centNuis_jointbeta_reml_paper_norm0_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω)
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
    (nobs : ℕ → ℝ),
    let D0 := (centNuisCov hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData
    ∀ (B : P3Atoms (p + 2) r D0.N) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → ηs ∈ H1 →
    let Ps := (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk
    let P0 := D0.toModel B
    ∀ (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) eh,
      Ps.IsMax Ps.Lreml (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      P0.Expand (fun n (ω : ∀ k, Fin (N k) → ℝ) => P3act (Matrix.diagonal fun a => centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) η0 ∧
      ((∀ n, AEMeasurable (fun ω : P0.Ω => P3act (Matrix.diagonal fun a =>
          centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) (P0.QM η0)) →
        TendstoInDistribution (fun n (ω : P0.Ω) => P3act (Matrix.diagonal fun a =>
          centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) atTop id
          (fun _ => P0.QM η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hH := hHU.toAssHS
  have GS := AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_reml_paper_G0_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hηs hG20 hJpos hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs => ?_⟩
  intro D0 B H1 hH1 hcl hηsH1 Ps P0 uh eh hmax
  have hΔs := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 GS.1
  have hΔ0 := centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0
  obtain ⟨hexp1, -⟩ := hT Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hηsH1 uh eh hmax
  obtain ⟨hΓs, -, -, -, -, hcondS⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs GS.1 GS.2.1 hΓ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))
  obtain ⟨hΓ0, -, -, -, -, hcond0⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hH.η0_mem hG0 hG20 hΓ B
  obtain ⟨-, -, -, hclt1⟩ := hcondS η0 hH.η0_mem
  have hexp0 := centNuisCov_expand_norm hH hU hUc hx₀ N _ _ none h m hΔs hΔ0 hh hh1 hm _ B hΓ η0 uh GS.2.2 hΓs hΓ0
    hclt1 hexp1
  obtain ⟨-, -, -, hclt0⟩ := hcond0 η0 hH.η0_mem
  exact ⟨hexp0, fun hm' => P0.asN_of_expand hexp0 hclt0 hΓ0 hΓ hm'⟩

set_option maxHeartbeats 6400000 in
/-- **centNuis_jointbeta_prof_paper_norm0_51h** (thm:jointbeta, profile ML, supp/part3.tex l.770–816, in the paper's
norming `Δ_h = Δ_h(η₀)` for any comparison point `η* ∈ H₁`, Assumption G only at `η₀`): as
`centNuis_jointbeta_paper_norm0_51h` for the profile ML maximiser (regressors `Xₙ` injective, contrasts `Aₙ` spanning
`ker Xₙᵀ`): `Δ_h(η₀)⁻¹(ϑ̂^c-ϑ^c₀) = diag(Δ_h(η*)/Δ_h(η₀))ûₙ = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀` in the model normed
by `Δ_h(η₀)`, and `⇒ N(0,Γ⁻¹)` when measurable. -/
theorem centNuis_jointbeta_prof_paper_norm0_51h (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω)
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
    (nobs : ℕ → ℝ),
    let D0 := (centNuisCov hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData
    ∀ (B : P3Atoms (p + 2) r D0.N) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → ηs ∈ H1 →
    let Ps := (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk
    let P0 := D0.toModel B
    ∀ (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) eh,
      Ps.IsMax (p3Lpr (M := Ps) (meanDataOfSpan (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).toCovData X hX Ac hspan hk)) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      P0.Expand (fun n (ω : ∀ k, Fin (N k) → ℝ) => P3act (Matrix.diagonal fun a => centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) η0 ∧
      ((∀ n, AEMeasurable (fun ω : P0.Ω => P3act (Matrix.diagonal fun a =>
          centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) (P0.QM η0)) →
        TendstoInDistribution (fun n (ω : P0.Ω) => P3act (Matrix.diagonal fun a =>
          centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) atTop id
          (fun _ => P0.QM η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hH := hHU.toAssHS
  have GS := AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_prof_paper_G0_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hηs hG20 hJpos hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs => ?_⟩
  intro D0 B H1 hH1 hcl hηsH1 Ps P0 uh eh hmax
  have hΔs := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 GS.1
  have hΔ0 := centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0
  obtain ⟨hexp1, -⟩ := hT Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hηsH1 uh eh hmax
  obtain ⟨hΓs, -, -, -, -, hcondS⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs GS.1 GS.2.1 hΓ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))
  obtain ⟨hΓ0, -, -, -, -, hcond0⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hH.η0_mem hG0 hG20 hΓ B
  obtain ⟨-, -, -, hclt1⟩ := hcondS η0 hH.η0_mem
  have hexp0 := centNuisCov_expand_norm hH hU hUc hx₀ N _ _ none h m hΔs hΔ0 hh hh1 hm _ B hΓ η0 uh GS.2.2 hΓs hΓ0
    hclt1 hexp1
  obtain ⟨-, -, -, hclt0⟩ := hcond0 η0 hH.η0_mem
  exact ⟨hexp0, fun hm' => P0.asN_of_expand hexp0 hclt0 hΓ0 hΓ hm'⟩

end paper

end MLEJets.Bridge
