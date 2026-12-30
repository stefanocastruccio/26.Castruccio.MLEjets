import MLEJets.Bridge.GridCentNuisJointF_51l

/-!
# thm:jointbeta with K(i) read for the joint family `(ϑ, η) ↦ f_{ϑ,η}`

thm:jointbeta (supp/part3.tex l.775) asks that "each `f_{ϑ,η}`, `(ϑ,η) ∈ Θ' × H'`, satisfy Assumption K(i)". Read
for the family indexed by `(ϑ, η)` — K(i) says "with constants not depending on `ϑ`", the parameter — this is
`centAssKiJoint L U H γ`: K(i) on `U × H` with one set of constants. It gives K(i) at every `η`
(`centAssKi_of_joint`) and G2 (`assGlobalBetaGradLog_of_joint`, `hKunifEta_of_joint`), so the joint theorems hold
under it: **`centNuis_jointbeta{,_reml,_prof}_box_paper{,_coverage}_J_51l`**, **`centNuis_jointbeta_eta_field_J_51l`**.
(With the other reading, K(i) separately for each `η`, G2 does not follow: `KunifCounter.cm_counterexample`.)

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

/-- **Assumption K(i) for the family `(ϑ, η) ↦ f_{ϑ,η}` on `U × H`, constants not depending on `(ϑ, η)`**: the
smoothness range, the two-sided power-law bounds, `C¹` regularity in `ω`, and the gradient bounds of Assumption
F(iii) (`AssGlobalBetaGradS`), each with one constant. -/
def centAssKiJoint (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (U : Set (Jet p)) (H : Set (P3Vec r))
    (γ : Fin p → ℝ) : Prop :=
  (∃ βm : ℝ, (d : ℝ) / 2 < βm ∧ ∀ x ∈ U, βm ≤ x.2.2) ∧
  (∃ c C : ℝ, 0 < c ∧ ∀ e ∈ H, ∀ x ∈ U, ∀ ω, c * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2) ≤ Real.exp (L e x ω) ∧
    Real.exp (L e x ω) ≤ C * (1 + Partials19b.eNorm ω) ^ (-2 * x.2.2)) ∧
  (∀ e ∈ H, ∀ x ∈ U, ContDiff ℝ 1 (L e x) ∧ ContDiff ℝ 1 (Partials19b.pd (L e) x Partials19b.eTau) ∧
    (∀ j, ContDiff ℝ 1 (Partials19b.pd (L e) x (Partials19b.eTh j))) ∧
    ContDiff ℝ 1 (Partials19b.pd (L e) x Partials19b.eBe)) ∧
  AssGlobalBetaGradS L U H γ

lemma centAssKi_of_joint {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)} {H : Set (P3Vec r)}
    {γ : Fin p → ℝ} (hJ : centAssKiJoint L U H γ) : ∀ e ∈ H, centAssKi (L e) U γ := by
  obtain ⟨hβ, ⟨c, C, hc, hb⟩, hreg, ⟨Cg, hg⟩⟩ := hJ
  exact fun e he => ⟨hβ, ⟨c, C, hc, hb e he⟩, hreg e he, ⟨Cg, hg e he⟩⟩

lemma assGlobalBetaGradLog_of_joint {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)}
    {H : Set (P3Vec r)} {γ : Fin p → ℝ} (hJ : centAssKiJoint L U H γ) : AssGlobalBetaGradLog L U H :=
  assGlobalBetaGradLog_of_S hJ.2.2.2

/-- **G2 from K(i) read for the joint family.** -/
theorem hKunifEta_of_joint {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {U : Set (Jet p)} {H : Set (P3Vec r)}
    {γ : Fin p → ℝ} (hJ : centAssKiJoint L U H γ) :
    ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω :=
  hKunifEta_of_paper (assGlobalBetaGradLog_of_joint hJ)

section jointJ

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_box_paper_F_51l` with K(i) read for the joint family (`centAssKiJoint`, supp/part3.tex l.775). -/
theorem centNuis_jointbeta_box_paper_J_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKJ : centAssKiJoint L U H γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel
      (cnJAtoms_KU 2 hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)
    let Lik := centNuisLikU hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      M.Expand uh M.η0 ∧ ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  exact centNuis_jointbeta_box_paper_F_51l hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ (centAssKi_of_joint hKJ) (assGlobalBetaGradLog_of_joint hKJ) hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_reml_box_paper_F_51l` with K(i) read for the joint family (`centAssKiJoint`, supp/part3.tex l.775). -/
theorem centNuis_jointbeta_reml_box_paper_J_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKJ : centAssKiJoint L U H γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_KU 2 hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk
    let Lik := centNuisLremlU hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      M.Expand uh M.η0 ∧ ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  exact centNuis_jointbeta_reml_box_paper_F_51l hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ (centAssKi_of_joint hKJ) (assGlobalBetaGradLog_of_joint hKJ) hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_prof_box_paper_F_51l` with K(i) read for the joint family (`centAssKiJoint`, supp/part3.tex l.775). -/
theorem centNuis_jointbeta_prof_box_paper_J_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKJ : centAssKiJoint L U H γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_KU 2 hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk
    let Lik := centNuisLprU hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm X hX Ac hspan hk
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      M.Expand uh M.η0 ∧ ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  exact centNuis_jointbeta_prof_box_paper_F_51l hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ (centAssKi_of_joint hKJ) (assGlobalBetaGradLog_of_joint hKJ) hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_box_paper_coverage_F_51l` with K(i) read for the joint family (`centAssKiJoint`, supp/part3.tex l.775). -/
theorem centNuis_jointbeta_box_paper_coverage_J_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKJ : centAssKiJoint L U H γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel
      (cnJAtoms_KU 2 hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)
    let Lik := centNuisLikU hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      (∀ n, AEMeasurable (uh n) (M.QM M.η0)) → ∀ a : Fin (p + 2), M.CoverageAt Γ M.η0 uh eh a := by
  exact centNuis_jointbeta_box_paper_coverage_F_51l hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ (centAssKi_of_joint hKJ) (assGlobalBetaGradLog_of_joint hKJ) hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_reml_box_paper_coverage_F_51l` with K(i) read for the joint family (`centAssKiJoint`, supp/part3.tex l.775). -/
theorem centNuis_jointbeta_reml_box_paper_coverage_J_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKJ : centAssKiJoint L U H γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_KU 2 hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk
    let Lik := centNuisLremlU hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      (∀ n, AEMeasurable (uh n) (M.QM M.η0)) → ∀ a : Fin (p + 2), M.CoverageAt Γ M.η0 uh eh a := by
  exact centNuis_jointbeta_reml_box_paper_coverage_F_51l hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ (centAssKi_of_joint hKJ) (assGlobalBetaGradLog_of_joint hKJ) hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_prof_box_paper_coverage_F_51l` with K(i) read for the joint family (`centAssKiJoint`, supp/part3.tex l.775). -/
theorem centNuis_jointbeta_prof_box_paper_coverage_J_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKJ : centAssKiJoint L U H γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_KU 2 hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk
    let Lik := centNuisLprU hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm X hX Ac hspan hk
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      (∀ n, AEMeasurable (uh n) (M.QM M.η0)) → ∀ a : Fin (p + 2), M.CoverageAt Γ M.η0 uh eh a := by
  exact centNuis_jointbeta_prof_box_paper_coverage_F_51l hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ (centAssKi_of_joint hKJ) (assGlobalBetaGradLog_of_joint hKJ) hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε

set_option maxHeartbeats 6400000 in
/-- `centNuis_jointbeta_eta_field_F_51l` with K(i) read for the joint family (`centAssKiJoint`, supp/part3.tex l.775). -/
theorem centNuis_jointbeta_eta_field_J_51l (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKJ : centAssKiJoint L U H γ)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) (hDint : Dd ⊆ closure (interior Dd)) :
    haveI := centNuisU_isFiniteMeasure hHU.toAssHS hx₀
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let PF := P3FoldCov.fieldModelOf (centNuisU_fieldDensOf hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm) (cnJAtoms_KU 2 hHU.toAssHS (centAssKi_of_joint hKJ) hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)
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
  have := centNuisU_isFiniteMeasure hHU.toAssHS hx₀
  exact centNuis_jointbeta_eta_field_F_51l hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG2 hΓ (centAssKi_of_joint hKJ) (assGlobalBetaGradLog_of_joint hKJ) hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε hDint

end jointJ

end MLEJets.Bridge
