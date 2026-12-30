import MLEJets.Bridge.GridUnknownOneStepEta_51j
import MLEJets.Bridge.GridCompanion5bFallback

/-!
# Main-text `thm:grid`(b) = (c)(b), unknown smoothness: one step from the companion 5(b) pilot at any `η* ∈ H`,
# paper's norming, no G3

`grid_paper_F_unknown_companion5b_ev_FB_eta_51j`: the one-step estimator at any `η* ∈ H` (exact or Whittle
information at `(ũ, η*)`) started from the companion Theorem 5(b) pilot (fallback convention outside `𝓑`), in the
model normed by the paper's `Δ_h(η₀)`, Assumption G only at `η₀`: `grid_paper_F_unknown_onestep_eta_whittle_51j`
with the pilot of `grid_paper_F_unknown_companion5b_ev_FB` (`centPilot5bFB_OP_ev`, `centPilot5bFB_stage`). Replaces
`grid_paper_F_unknown_companion5b_ev_FB_G0_51h` (norming `Δ_h(η*)`, G3).

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton

noncomputable section

namespace MLEJets.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section unknown5bEta

open Set GaussianLean.L2Compression MLEJets.Partials19b

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **Main-text `thm:grid`(c)(b), one step at any `η* ∈ H` from the companion 5(b) pilot (fallback), paper's norming
`Δ_h(η₀)`, Assumption G only at `η₀`, no positivity hypothesis at `η*`.** -/
theorem grid_paper_F_unknown_companion5b_ev_FB_eta_51j (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) noise h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData.N)
    {J : ℕ} {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo lo hi)
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)}
    (hg : LinkOK5b (centDelta Dd (L η0) x₀ h) (ofJet x₀)
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (bβ β)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (bβ β)) bβ n μ β)) (C5b.snoc μ β) g) :
    type_of% (fun es (hes : es ∈ H) Ihat T =>
      grid_paper_F_unknown_onestep_eta_whittle_51j hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
        hgrid hG0 hG20 hΓ A es hes (centPilot5bFB x₀ N (centDelta Dd (L η0) x₀ h) h m Lc K₀ cc χ bβ β η lo hi b₀ g)
        Ihat T (centPilot5bFB_OP_ev hH hU hUc hx₀ N _ noise h m _ hh hh1 hm hb₀ hreg Mc hD hη1 hη2 hg A)
        (centPilot5bFB_stage hH hU hUc hx₀ N _ noise h m _ hh hh1 hm)) :=
  fun es hes Ihat T =>
      grid_paper_F_unknown_onestep_eta_whittle_51j hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
        hgrid hG0 hG20 hΓ A es hes (centPilot5bFB x₀ N (centDelta Dd (L η0) x₀ h) h m Lc K₀ cc χ bβ β η lo hi b₀ g)
        Ihat T (centPilot5bFB_OP_ev hH hU hUc hx₀ N _ noise h m _ hh hh1 hm hb₀ hreg Mc hD hη1 hη2 hg A)
        (centPilot5bFB_stage hH hU hUc hx₀ N _ noise h m _ hh hh1 hm)

end unknown5bEta

end MLEJets.Bridge
