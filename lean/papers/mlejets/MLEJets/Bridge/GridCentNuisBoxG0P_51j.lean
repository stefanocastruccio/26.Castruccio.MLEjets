import MLEJets.Bridge.GridCentNuisDprLower_51j
import MLEJets.Bridge.GridCentNuisBoxNorm0_51h

/-!
# thm:jointbeta (profile ML) on a box with arbitrary `β`-range for a closed `H₁ ∋ η*`, `η₀ ∉ H₁` allowed
#

The profile analogue of `centNuis_jointbeta_reml_box_paper_G0_51h`. The missing input, the lower
tightness of the true profile criterion at the comparison point `(ϑ₀,η*)`, is `centNuis_lowerTight_lprU`
(`GridCentNuisDprLower_51j`: `Dpr(0,η*) ≥ -(r₀/2)K` from the Loewner bound `Σₙ(0,η*) ≤ e^KΣₙ(0,η₀)`); the far bound is
`centNuisU_farProf_clip`.

* **`centNuis_jointbeta_prof_box_paper_G0_51j`**: thm:jointbeta (profile ML) over `Θb × H₁`, `η* ∈ H₁` closed,
  Assumption G only at `η₀`, hypotheses on `Θb` only; norming `Δ_h(η*)`. Non-paper: `hKunifEta` (G2), `hball` (G1'),
  `hJpos` (G3), as for ML and REML.
* **`centNuis_jointbeta_prof_box_paper_norm0_51j`**: the same in the paper's norming `Δ_h(η₀)`
  (`centNuisCov_expand_norm`, as `centNuis_jointbeta_reml_box_paper_norm0_51h`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

open Classical

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b
open ProbabilityTheory AsymptoticStats GaussianLean.L2Compression GaussianLean.Density

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section boxG0P

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (profile ML) over `Θb × H₁`, `η* ∈ H₁` closed (`η₀ ∉ H₁` allowed), for the true profile criterion**,
hypotheses on the box `Θb` only (arbitrary `β`-range), Assumption G only at `η₀`; norming `Δ_h(η*)`.
Non-paper: `hKunifEta`, `hball`, `hJpos`. -/
theorem centNuis_jointbeta_prof_box_paper_G0_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2)
    (hball : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → dist x x₀ < 1) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ)
    (H1 : Set (P3Vec r))
    (hH1 : H1 ⊆ H) (hcl : IsClosed H1) (hηsH1 : ηs ∈ H1),
    ∀ uh eh, ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).IsMax (centNuisLprU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm X hX Ac hspan hk) (centU x₀ Θb h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).Expand uh ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).η0 ∧
      ((∀ n, AEMeasurable (uh n) (((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).η0)) →
        TendstoInDistribution uh atTop id (fun _ => ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).QM ((centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 Cr Cn A00) X hX Ac hspan hk).η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have GS := AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos
  obtain ⟨hbandK0, hΘc, hΘv, hx₀Θ, hΘ, hKiii0, hΘ', hΘ'o, hΘ'v, hsub, hΘn, hΘb, hslab⟩ :=
    auxBox_51h (L0 := L η0) hU hUc hbandb hKiiib hΘbc hΘbv hΘbU hΘbn hδ hδε hball
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_prof_paper_G0_51h hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hηs hG20 hJpos hΓ hKη hKunifEta hbandK0 hΘc hΘv hx₀Θ hΘ hG0 hKiii0 hΘ' hΘ'o hΘ'v hsub hΘn
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs H1 hH1 hcl hηsH1 => ?_⟩
  intro uh eh hmax
  set M := (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1).remlModel (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A00) X hX Ac hspan hk
    with hMdef
  have hloc : ∀ uh' eh', M.IsMax (centNuisLprU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm X hX Ac hspan hk)
      (centU x₀ {x | x ∈ Θb ∧ |x.2.2 - x₀.2.2| ≤ δ} h (centDelta Dd (L ηs) x₀ h)) H1 uh' eh' → M.Expand uh' M.η0 :=
    fun uh' eh' h' => (hT Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hηsH1 uh' eh'
      (isMax_clip_of_lprU hHU.toAssHS hKη hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) X hX Ac hspan hk hΘ h')).1
  obtain ⟨u0, e0, hex⟩ := exists_isMax_lprU hHU.toAssHS hKη hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm
    ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))) X hX Ac hspan hk
    hΘc (fun x hx => (hΘ x hx).1.1) hx₀Θ hH1 hcl ⟨ηs, hηsH1⟩
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hHU.toAssHS hU hUc hx₀ hd N none h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hηs GS.1 GS.2.1 hΓ ((cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A00).withReml (centNuisD hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1).toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))
  have hcmp := centNuis_lowerTight_lprU hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm hKη (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A00)
    X hX Ac hspan hk hηs (hcondH ηs hηs).1.1
  have hfar := fun K => centNuisU_farProf_clip hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 GS.1) hh hh1 hm hKη hd
    htend hHc hKunifEta hbandb hDd (interior_nonempty_of_vol_51h hDd0 hDf) hgrid hΘbc hΘbv (hΘb hx₀Θ) hΘbU (cnJAtoms_K 2 hHU.toAssHS hU hUc hx₀ hd N h m hh hh1 hm Dd hDd0 hηs GS.1 Cr Cn A00)
    X hX Ac hspan hk K
  have hcons := cons_of_farB_51h M hh htend (hΘb hx₀Θ) hH1 hηsH1 hfar hcmp hδ hslab hmax
  have hexp := P3Model.expand_localise M (fun n u hu => hΘb hu) hloc hex hmax hcons
  obtain ⟨-, -, -, hclt⟩ := hcondH η0 hHU.toAssHS.η0_mem
  exact ⟨hexp, fun hm' => M.asN_of_expand hexp hclt hΓ0 hΓ hm'⟩

set_option maxHeartbeats 6400000 in
/-- **thm:jointbeta (REML) over a box `Θb` with arbitrary `β`-range, `η* ∈ H₁`, paper's norming `Δ_h(η₀)`**. -/
theorem centNuis_jointbeta_prof_box_paper_norm0_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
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
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2)
    (hball : ∀ x ∈ Θb, |x.2.2 - x₀.2.2| ≤ δ → dist x x₀ < 1) :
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
      Ps.IsMax (centNuisLprU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm X hX Ac hspan hk) (centU x₀ Θb h (centDelta Dd (L ηs) x₀ h)) H1 uh eh →
      P0.Expand (fun n (ω : ∀ k, Fin (N k) → ℝ) => P3act (Matrix.diagonal fun a => centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) η0 ∧
      ((∀ n, AEMeasurable (fun ω : P0.Ω => P3act (Matrix.diagonal fun a =>
          centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) (P0.QM η0)) →
        TendstoInDistribution (fun n (ω : P0.Ω) => P3act (Matrix.diagonal fun a =>
          centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) atTop id
          (fun _ => P0.QM η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hH := hHU.toAssHS
  have GS := AssHS.assG_eta_of_eta0 hHU.toAssHS hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_prof_box_paper_G0_51j hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hηs hG20 hJpos hΓ hKη hKunifEta hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε hball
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

end boxG0P

end MLEJets.Bridge
