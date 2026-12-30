import MLEJets.Bridge.GridCentGlobalMLE
import MLEJets.Bridge.P3CentModelULanS
import MLEJets.Bridge.P3CentModelURGrad
import MLEJets.Bridge.P3CentModelUFarLink

/-!
# `thm:grid` (unknown smoothness): the global ML theorem on the paper's parameter box

Paper: `supp/part3.tex`, `thm:grid` (unknown smoothness) = `thm:main2`(c), via `thm:globalmle`; `ass:K` (`Θ` a compact
convex box, a neighbourhood of `ϑ₀`, inside the open convex `Θ'` on which `ass:K`(i) holds uniformly).

* `grid_paper_globalmle_unknown_box`: for the **unclipped** centred grid model `cgMU` (`Θ'ₙ = A_h⁻¹U`,
  `P3CentModelU.lean`), every maximiser of the likelihood over `centU Θ` (`= Δₙ⁻¹(A_h⁻¹Θ - ϑᶜ₀)`) has the expansion of
  `thm:lk-main` and is asymptotically `N(0, Γ⁻¹)`, `Γ = lim Δ_hJ_hΔ_h`.

Compared with `grid_paper_globalmle_unknown_full` (model `cgM`, clipped to `U ∩ B(ϑ₀,1) ∩ {|β-β₀| < ε₀/2}`), the
restriction `Θ ⊆ U ∩ B(ϑ₀,1) ∩ {|β-β₀| < ε₀/2}` is replaced by the paper's `Θ ⊆ Θ' = U`.

Inputs (all re-run on `cgMU`): `P3_thm_lanSU`, `P3_lem_pc_local_S_CsU`, `centHypGlobalVerifU`, `cgMU_lk_d`,
`centPcSymbNearU`, `centPcKLowerFromU` with `centRGradNearU`, `centPcKSpecU`, `centGrid_nearLinkU`, `centRawNearU`,
`centHypPU`, `cgFarLinkU`, `cgMU_isCovModel`; general: `kLink_gridN`, `centEnvNear`, `P3PcSymbNear.mono`.

Hypotheses besides the paper's: no noise coordinate (Part I of the paper is without measurement error), `Nₙ > 0`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1600000 in
/-- **`thm:grid`, unknown smoothness, global ML, on the paper's box** (`Θ ⊆ U`, no clipping): see the module
docstring. -/
theorem grid_paper_globalmle_unknown_box {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
    {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (η0 : P3Vec r) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd L x₀ h n a)
      (p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 x₀) (hΘU : Θ ⊆ U)
    (hband : centBandK L x₀ Θ h) (hKiii : centKiii L x₀ Θ h (centDelta Dd L x₀ h))
    (nobs : ℕ → ℝ) :
    ∃ Cs : ℝ, ∀ A0 : P3Atoms (p + 2) r
        (cgMU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm (centDelta_pos hF hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N,
      let P := (cgMU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm
          (centDelta_pos hF hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel
        (cgAU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm (centDelta_pos hF hd hh hh1 hDd0 hG) Cs A0)
      ∀ uh eh, P.IsMax P.L (centU x₀ Θ h (centDelta Dd L x₀ h)) {P.η0} uh eh → P.Expand uh P.η0 ∧
        ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
          TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a := centDelta_pos hF hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hx₀Θ : x₀ ∈ Θ := mem_of_mem_nhds hΘn
  have hDint : (interior Dd).Nonempty := interior_nonempty_of_volume hDd0 hDf
  obtain ⟨Cb1, -, hGlob⟩ := centHypGlobalVerifU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ rfl hN hd htend
    hDd hDd0 hgrid' hG (Θ' := U) subset_rfl nobs hΓ
  obtain ⟨Cb2, -, hLoc⟩ := P3_lem_pc_local_S_CsU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ rfl hd htend
    hDd hDd0 hgrid' hG nobs hΓ
  obtain ⟨Cb3, -, hLk⟩ := cgMU_lk_d hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ hd htend hDd hDd0 hgrid' hG
  set Cs := max (max Cb1 Cb2) (max Cb3 1) with hCsdef
  have hC1 : max Cb1 1 ≤ Cs := max_le (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC2 : max Cb2 1 ≤ Cs := max_le (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC3 : max Cb3 1 ≤ Cs := le_max_right _ _
  refine ⟨Cs, fun A0 => ?_⟩
  intro P
  set M := cgMU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ with hMdef
  set A := cgAU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Cs A0 with hAdef
  -- `thm:lanS`
  obtain ⟨hΓn, -, hclt⟩ := P3_thm_lanSU hE hF hU hx₀ hLS hK hd N η0 none h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hG hG2 hΓ A
  obtain ⟨hL, hF5, -⟩ := hLoc Cs hC2 (centNuisAtomsU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ A0) hΓn
  have hglob := hGlob Cs hC1 A0 hΓn
  obtain ⟨hsup, hkl, htail⟩ := hLk Cs hC3 A0 nobs
  -- near-region inputs
  obtain ⟨Cb4, hCb4, hsymb⟩ := centPcSymbNearU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A htend
    (Θ' := U) subset_rfl
  have hCs' : (0 : ℝ) < max Cb4 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsymb' := P3PcSymbNear.mono hsymb (le_max_left Cb4 1)
    (fun n a ω => mul_nonneg (hΔ n a).le (centEnv_nonneg _ a ω))
  have hlow := centPcKLowerFromU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A hUc hd htend hDm hDd hDd0
    hDf hgrid hG hΘU hCs' (centRGradNearU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A hUc htend hΘU)
  exact P3_thm_globalmle_lan_dN (cgMU_isCovModel hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ A) nobs
    hsup hkl htail (centGridU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A)
    (centU x₀ Θ h (centDelta Dd L x₀ h)) (centU x₀ U h (centDelta Dd L x₀ h))
    (centGrid_nearLinkU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A hd hDd0 hG htend hΘU)
    (M.kLink_gridN A _ _ _ _ _ _ _ _ _ _) hΓn hΓ hL hF5 hclt
    (centHypPU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ A hd hDd0 hG htend hΘc hU hUc hΘU hΘn)
    hglob hsymb' hCs'.le (centEnvNear (fun j => (hF.order j).1) hh hh1 htend)
    (centRawNearU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A hΘc.isBounded) hlow
    (centPcKSpecU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A htend _)
    (cgFarLinkU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ hd htend hDd hDint hgrid Θ hΘc hΘv hx₀Θ hΘU A)
    hK hband hKiii

end MLEJets.Bridge
