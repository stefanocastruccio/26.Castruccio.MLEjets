import MLEJets.Bridge.GridKunifEtaNhds_51l
import MLEJets.Bridge.GridCentNuisJointF_51l

/-!
# thm:jointbeta with `ass:globalbeta`'s gradient clause on a neighbourhood of `Θ × H`

The `_F_51l` theorems take the gradient clause of `ass:globalbeta` on `U × H` (`U = Θ'`). Here it is taken as the
paper states it, on SOME neighbourhood of `Θb × H` (`AssGlobalBetaGradNhds`), with the other hypotheses on any open
convex `U ⊇ Θb`; the conclusion holds for the model on an open convex `V` with `Θb ⊆ V ⊆ U` (a valid `Θ'`, chosen
inside the neighbourhood as in supp/part3.tex l.956–960; `paper_thetaPrime_51l`), for which all hypotheses hold:
**`centNuis_jointbeta{,_reml,_prof}_box_paper_N_51l`**, **`centNuis_jointbeta{,_reml,_prof}_box_paper_coverage_N_51l`**,
**`centNuis_jointbeta_eta_field_N_51l`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

open Classical

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b
open ProbabilityTheory AsymptoticStats GaussianLean.L2Compression GaussianLean.Density
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section jointN

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_box_paper_F_51l` with `ass:globalbeta`'s gradient clause on a neighbourhood of `Θb × H` (as stated in the paper); the conclusion holds on a valid `Θ' = V ⊆ U`. -/
theorem centNuis_jointbeta_box_paper_N_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2)
    (hGBN : AssGlobalBetaGradNhds L Θb H) :
    ∃ V : Set (Jet p), V ⊆ U ∧ Θb ⊆ V ∧ Convex ℝ V ∧ ∃ (hHU : AssHSU L x₀ V γ H H' η0 γ' CN dηL dηpd)
      (hKη : ∀ e ∈ H, centAssKi (L e) V γ) (hU : IsOpen V) (hx₀ : x₀ ∈ V),
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel
      (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)
    let Lik := centNuisLikU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      M.Expand uh M.η0 ∧ ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨V, hVo, hVc, hΘbV, hVU, hHUV, h2V, hKηV, hGBV⟩ := paper_thetaPrime_51l hHU h2 hU hKη hΘbc hΘbv hΘbU hGBN
  have hx₀V : x₀ ∈ V := hΘbV (mem_of_mem_nhds hΘbn)
  refine ⟨V, hVU, hΘbV, hVc, hHUV, hKηV, hVo, hx₀V, ?_⟩
  exact centNuis_jointbeta_box_paper_F_51l hHUV h2V hHc hHi hVo hVc hx₀V hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKηV hGBV hG0 hΘbc hΘbv hΘbV hΘbn hbandb hKiiib hδ hδε

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_reml_box_paper_F_51l` with `ass:globalbeta`'s gradient clause on a neighbourhood of `Θb × H` (as stated in the paper); the conclusion holds on a valid `Θ' = V ⊆ U`. -/
theorem centNuis_jointbeta_reml_box_paper_N_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2)
    (hGBN : AssGlobalBetaGradNhds L Θb H) :
    ∃ V : Set (Jet p), V ⊆ U ∧ Θb ⊆ V ∧ Convex ℝ V ∧ ∃ (hHU : AssHSU L x₀ V γ H H' η0 γ' CN dηL dηpd)
      (hKη : ∀ e ∈ H, centAssKi (L e) V γ) (hU : IsOpen V) (hx₀ : x₀ ∈ V),
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk
    let Lik := centNuisLremlU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      M.Expand uh M.η0 ∧ ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨V, hVo, hVc, hΘbV, hVU, hHUV, h2V, hKηV, hGBV⟩ := paper_thetaPrime_51l hHU h2 hU hKη hΘbc hΘbv hΘbU hGBN
  have hx₀V : x₀ ∈ V := hΘbV (mem_of_mem_nhds hΘbn)
  refine ⟨V, hVU, hΘbV, hVc, hHUV, hKηV, hVo, hx₀V, ?_⟩
  exact centNuis_jointbeta_reml_box_paper_F_51l hHUV h2V hHc hHi hVo hVc hx₀V hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKηV hGBV hG0 hΘbc hΘbv hΘbV hΘbn hbandb hKiiib hδ hδε

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_prof_box_paper_F_51l` with `ass:globalbeta`'s gradient clause on a neighbourhood of `Θb × H` (as stated in the paper); the conclusion holds on a valid `Θ' = V ⊆ U`. -/
theorem centNuis_jointbeta_prof_box_paper_N_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2)
    (hGBN : AssGlobalBetaGradNhds L Θb H) :
    ∃ V : Set (Jet p), V ⊆ U ∧ Θb ⊆ V ∧ Convex ℝ V ∧ ∃ (hHU : AssHSU L x₀ V γ H H' η0 γ' CN dηL dηpd)
      (hKη : ∀ e ∈ H, centAssKi (L e) V γ) (hU : IsOpen V) (hx₀ : x₀ ∈ V),
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk
    let Lik := centNuisLprU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm X hX Ac hspan hk
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      M.Expand uh M.η0 ∧ ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨V, hVo, hVc, hΘbV, hVU, hHUV, h2V, hKηV, hGBV⟩ := paper_thetaPrime_51l hHU h2 hU hKη hΘbc hΘbv hΘbU hGBN
  have hx₀V : x₀ ∈ V := hΘbV (mem_of_mem_nhds hΘbn)
  refine ⟨V, hVU, hΘbV, hVc, hHUV, hKηV, hVo, hx₀V, ?_⟩
  exact centNuis_jointbeta_prof_box_paper_F_51l hHUV h2V hHc hHi hVo hVc hx₀V hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKηV hGBV hG0 hΘbc hΘbv hΘbV hΘbn hbandb hKiiib hδ hδε

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_box_paper_coverage_F_51l` with `ass:globalbeta`'s gradient clause on a neighbourhood of `Θb × H` (as stated in the paper); the conclusion holds on a valid `Θ' = V ⊆ U`. -/
theorem centNuis_jointbeta_box_paper_coverage_N_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2)
    (hGBN : AssGlobalBetaGradNhds L Θb H) :
    ∃ V : Set (Jet p), V ⊆ U ∧ Θb ⊆ V ∧ Convex ℝ V ∧ ∃ (hHU : AssHSU L x₀ V γ H H' η0 γ' CN dηL dηpd)
      (hKη : ∀ e ∈ H, centAssKi (L e) V γ) (hU : IsOpen V) (hx₀ : x₀ ∈ V),
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel
      (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)
    let Lik := centNuisLikU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      (∀ n, AEMeasurable (uh n) (M.QM M.η0)) → ∀ a : Fin (p + 2), M.CoverageAt Γ M.η0 uh eh a := by
  obtain ⟨V, hVo, hVc, hΘbV, hVU, hHUV, h2V, hKηV, hGBV⟩ := paper_thetaPrime_51l hHU h2 hU hKη hΘbc hΘbv hΘbU hGBN
  have hx₀V : x₀ ∈ V := hΘbV (mem_of_mem_nhds hΘbn)
  refine ⟨V, hVU, hΘbV, hVc, hHUV, hKηV, hVo, hx₀V, ?_⟩
  exact centNuis_jointbeta_box_paper_coverage_F_51l hHUV h2V hHc hHi hVo hVc hx₀V hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKηV hGBV hG0 hΘbc hΘbv hΘbV hΘbn hbandb hKiiib hδ hδε

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_reml_box_paper_coverage_F_51l` with `ass:globalbeta`'s gradient clause on a neighbourhood of `Θb × H` (as stated in the paper); the conclusion holds on a valid `Θ' = V ⊆ U`. -/
theorem centNuis_jointbeta_reml_box_paper_coverage_N_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2)
    (hGBN : AssGlobalBetaGradNhds L Θb H) :
    ∃ V : Set (Jet p), V ⊆ U ∧ Θb ⊆ V ∧ Convex ℝ V ∧ ∃ (hHU : AssHSU L x₀ V γ H H' η0 γ' CN dηL dηpd)
      (hKη : ∀ e ∈ H, centAssKi (L e) V γ) (hU : IsOpen V) (hx₀ : x₀ ∈ V),
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk
    let Lik := centNuisLremlU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      (∀ n, AEMeasurable (uh n) (M.QM M.η0)) → ∀ a : Fin (p + 2), M.CoverageAt Γ M.η0 uh eh a := by
  obtain ⟨V, hVo, hVc, hΘbV, hVU, hHUV, h2V, hKηV, hGBV⟩ := paper_thetaPrime_51l hHU h2 hU hKη hΘbc hΘbv hΘbU hGBN
  have hx₀V : x₀ ∈ V := hΘbV (mem_of_mem_nhds hΘbn)
  refine ⟨V, hVU, hΘbV, hVc, hHUV, hKηV, hVo, hx₀V, ?_⟩
  exact centNuis_jointbeta_reml_box_paper_coverage_F_51l hHUV h2V hHc hHi hVo hVc hx₀V hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKηV hGBV hG0 hΘbc hΘbv hΘbV hΘbn hbandb hKiiib hδ hδε

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_prof_box_paper_coverage_F_51l` with `ass:globalbeta`'s gradient clause on a neighbourhood of `Θb × H` (as stated in the paper); the conclusion holds on a valid `Θ' = V ⊆ U`. -/
theorem centNuis_jointbeta_prof_box_paper_coverage_N_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2)
    (hGBN : AssGlobalBetaGradNhds L Θb H) :
    ∃ V : Set (Jet p), V ⊆ U ∧ Θb ⊆ V ∧ Convex ℝ V ∧ ∃ (hHU : AssHSU L x₀ V γ H H' η0 γ' CN dηL dηpd)
      (hKη : ∀ e ∈ H, centAssKi (L e) V γ) (hU : IsOpen V) (hx₀ : x₀ ∈ V),
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk
    let Lik := centNuisLprU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm X hX Ac hspan hk
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      (∀ n, AEMeasurable (uh n) (M.QM M.η0)) → ∀ a : Fin (p + 2), M.CoverageAt Γ M.η0 uh eh a := by
  obtain ⟨V, hVo, hVc, hΘbV, hVU, hHUV, h2V, hKηV, hGBV⟩ := paper_thetaPrime_51l hHU h2 hU hKη hΘbc hΘbv hΘbU hGBN
  have hx₀V : x₀ ∈ V := hΘbV (mem_of_mem_nhds hΘbn)
  refine ⟨V, hVU, hΘbV, hVc, hHUV, hKηV, hVo, hx₀V, ?_⟩
  exact centNuis_jointbeta_prof_box_paper_coverage_F_51l hHUV h2V hHc hHi hVo hVc hx₀V hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKηV hGBV hG0 hΘbc hΘbv hΘbV hΘbn hbandb hKiiib hδ hδε

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_eta_field_F_51l` with `ass:globalbeta`'s gradient clause on a neighbourhood of `Θb × H` (as stated in the paper); the conclusion holds on a valid `Θ' = V ⊆ U`. -/
theorem centNuis_jointbeta_eta_field_N_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) (hDint : Dd ⊆ closure (interior Dd))
    (hGBN : AssGlobalBetaGradNhds L Θb H) :
    ∃ V : Set (Jet p), V ⊆ U ∧ Θb ⊆ V ∧ Convex ℝ V ∧ ∃ (hHU : AssHSU L x₀ V γ H H' η0 γ' CN dηL dηpd)
      (hKη : ∀ e ∈ H, centAssKi (L e) V γ) (hU : IsOpen V) (hx₀ : x₀ ∈ V),
    haveI := centNuisU_isFiniteMeasure hHU.toAssHS hx₀
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let PF := P3FoldCov.fieldModelOf (centNuisU_fieldDensOf hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm) (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)
    ∃ Lc : P3Vec r → PF.Ω → ℝ, P3FieldVersion (P3FoldCov.fieldMeasOf (cnFieldDens L x₀ H η0) η0) PF (fun ω => ω) Dd Lc ∧
      FieldRegular Lc H ∧
      (∀ ω, {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}.Nonempty ∧
        IsCompact {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) ∧
      ∀ (uh : ℕ → PF.Ω → P3Vec (p + 2)) (eh : ℕ → PF.Ω → P3Vec r),
        PF.IsMax PF.L (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
        (∀ ε > 0, Tendsto (fun n => PF.QM PF.η0 {ω | ∃ η ∈ H, ε ≤ |PF.L n 0 η ω - Lc η ω|}) atTop (𝓝 0)) ∧
        (∀ δ' > 0, Tendsto (fun n => PF.QM PF.η0
          {ω | Lc (eh n ω) ω + δ' ≤ sSup ((fun η => Lc η ω) '' H1)}) atTop (𝓝 0)) ∧
        TendstoInMeasure (PF.QM PF.η0) (fun n ω => Metric.infDist (eh n ω)
          {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) atTop 0 ∧
        (∀ einf : PF.Ω → P3Vec r, (∀ᵐ ω ∂(PF.QM PF.η0), {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω} = {einf ω}) →
          TendstoInMeasure (PF.QM PF.η0) eh atTop einf)  := by
  obtain ⟨V, hVo, hVc, hΘbV, hVU, hHUV, h2V, hKηV, hGBV⟩ := paper_thetaPrime_51l hHU h2 hU hKη hΘbc hΘbv hΘbU hGBN
  have hx₀V : x₀ ∈ V := hΘbV (mem_of_mem_nhds hΘbn)
  refine ⟨V, hVU, hΘbV, hVc, hHUV, hKηV, hVo, hx₀V, ?_⟩
  have := centNuisU_isFiniteMeasure hHUV.toAssHS hx₀V
  exact centNuis_jointbeta_eta_field_F_51l hHUV h2V hHc hHi hVo hVc hx₀V hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKηV hGBV hG0 hΘbc hΘbv hΘbV hΘbn hbandb hKiiib hδ hδε hDint

end jointN

end MLEJets.Bridge
