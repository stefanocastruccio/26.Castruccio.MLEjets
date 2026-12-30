import MLEJets.Bridge.GridCentFarLink
import MLEJets.Bridge.GridCentDTriple
import MLEJets.Bridge.GridCentKLower
import MLEJets.Bridge.P3LanS

/-!
# `thm:grid` (unknown smoothness): the global ML theorem for the centred grid model

Paper: `supp/part3.tex`, `thm:grid` (unknown smoothness), via `thm:globalmle` (`P3_thm_globalmle_lan_dN`).

* `P3PcSymbNear.mono` (general): `P3PcSymbNear` is monotone in the constant `C_s`;
* `interior_nonempty_of_volume` (general): `D°` is nonempty when `|D̄| > 0`, `|∂D| = 0`.
* `grid_paper_globalmle_unknown`: for the centred grid model `cgM` (Assumptions E, F, G(first part), the log-scale
  structure, the grid design `G_h = hℤ^d ∩ D`, `ass:K`(i)–(iii) on the parameter box `Θ`), every maximiser of the
  likelihood over `centU Θ` (`= Δₙ⁻¹(A_h⁻¹Θ - ϑᶜ₀)`) has the expansion of `thm:lk-main` and is asymptotically
  `N(0, Γ⁻¹)`, `Γ = lim Δ_hJ_hΔ_h`.

Inputs: `P3_thm_lanS` (`Γₙ → Γ`, CLT), `P3_lem_pc_local_S_Cs` (Local, (F5)), `centHypP`, `centGrid_nearLink`,
`kLink_gridN`, `centRawNear`, `centEnvNear`, `centPcSymbNear`, `centPcKSpec`, `centHypGlobalVerif`, `cgM_lk_d`,
`centPcKLowerFrom`, `cgFarLink`.

Hypotheses besides the paper's:

* `hgrad : P3RGradNear …` (the `ω`-gradient of the folded ratio `r_u` off the truth on the near region,
  `|∇_ωr_u| ≤ Km̄_um₁`: the one analytic estimate of `lem:pc-K` not yet derived);
* no noise coordinate, `Nₙ > 0`; `Θ` compact, convex, a neighbourhood of `ϑ₀`; `Θ'` open, convex.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b

set_option linter.unusedSectionVars false

/-- `P3PcSymbNear` is monotone in `C_s` (nonnegative envelopes). -/
theorem P3PcSymbNear.mono {d q r : ℕ} {M : P3Model q r} {G : P3Grid M} {h : ℕ → ℝ}
    {fu : ℕ → P3Vec q → (Fin d → ℝ) → ℝ} {Dr : ℕ → (Fin q → ℝ) → (Fin d → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {Mh : ℕ → Fin q → (Fin d → ℝ) → ℝ} {Cs Cs' : ℝ} {S : ℕ → Set (P3Vec q)}
    (hS : P3PcSymbNear G h fu Dr Mh Cs S) (hle : Cs ≤ Cs') (hnn : ∀ n a ω, 0 ≤ M.Δ n a * Mh n a ω) :
    P3PcSymbNear G h fu Dr Mh Cs' S := by
  intro hA
  filter_upwards [hS hA] with n hn ω hω
  obtain ⟨h0, h1⟩ := hn ω hω
  exact ⟨h0, fun v hv => ⟨(h1 v hv).1, fun a => ((h1 v hv).2 a).trans
    (mul_le_mul_of_nonneg_right hle (hnn n a ω))⟩⟩

/-- `D°` is nonempty when `|D̄| > 0` and `|∂D| = 0` (`D̄ = D° ∪ ∂D`). -/
theorem interior_nonempty_of_volume {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD0 : 0 < (volume (closure D)).toReal) (hDf : volume (frontier D) = 0) : (interior D).Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  intro he
  have h1 : volume (closure D) = 0 := by
    rw [closure_eq_interior_union_frontier, he, Set.empty_union, hDf]
  rw [h1, ENNReal.toReal_zero] at hD0
  exact lt_irrefl _ hD0

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1600000 in
/-- **`thm:grid`, unknown smoothness, global ML** for the centred grid model (see the module docstring for the
hypotheses). -/
theorem grid_paper_globalmle_unknown {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
    {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hd : 1 ≤ d)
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
    {Θ Θ' : Set (Jet p)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 x₀)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hΘ'o : IsOpen Θ') (hΘ'v : Convex ℝ Θ') (hsub : Θ ⊆ Θ') (hΘ' : ∀ x ∈ Θ', x ∈ U ∧ dist x x₀ < 1)
    (hK : centAssKi L U γ) (hband : centBandK L x₀ Θ h) (hKiii : centKiii L x₀ Θ h (centDelta Dd L x₀ h))
    (hgrad : P3RGradNear h (cgM hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm (centDelta_pos hF hd hh hh1 hDd0 hG)).fuN
      (fun n a ω => centEnv γ (h n) a ω) (centDelta Dd L x₀ h)
      (fun n => {u | u ∈ centU x₀ Θ h (centDelta Dd L x₀ h) n ∧
        |centDelta Dd L x₀ h n (iBeta p) * u (iBeta p)| < 1 / Real.log (1 / h n)}))
    (nobs : ℕ → ℝ) :
    ∃ Cs : ℝ, ∀ A0 : P3Atoms (p + 2) r
        (cgM hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm (centDelta_pos hF hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N,
      let P := (cgM hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm (centDelta_pos hF hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel
        (cgA hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm (centDelta_pos hF hd hh hh1 hDd0 hG) Cs A0)
      ∀ uh eh, P.IsMax P.L (centU x₀ Θ h (centDelta Dd L x₀ h)) {P.η0} uh eh → P.Expand uh P.η0 ∧
        ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
          TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a := centDelta_pos hF hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hx₀Θ : x₀ ∈ Θ := mem_of_mem_nhds hΘn
  have hDint : (interior Dd).Nonempty := interior_nonempty_of_volume hDd0 hDf
  obtain ⟨Cb1, -, hGlob⟩ := centHypGlobalVerif hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ Θ rfl hN hd htend
    hDd hDd0 hgrid' hG hΘ' nobs hΓ
  obtain ⟨Cb2, -, hLoc⟩ := P3_lem_pc_local_S_Cs hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ rfl hd htend
    hDd hDd0 hgrid' hG nobs hΓ
  obtain ⟨Cb3, -, hLk⟩ := cgM_lk_d hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ hd htend hDd hDd0 hgrid' hG
  set Cs := max (max Cb1 Cb2) (max Cb3 1) with hCsdef
  have hC1 : max Cb1 1 ≤ Cs := max_le (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC2 : max Cb2 1 ≤ Cs := max_le (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC3 : max Cb3 1 ≤ Cs := le_max_right _ _
  refine ⟨Cs, fun A0 => ?_⟩
  intro P
  set M := cgM hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ with hMdef
  set A := cgA hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ Cs A0 with hAdef
  -- `thm:lanS`
  obtain ⟨hΓn, -, hclt⟩ := P3_thm_lanS hE hF hU hUc hx₀ hLS hd N η0 none h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hG hG2 hΓ A
  obtain ⟨hL, hF5, -⟩ := hLoc Cs hC2 (centNuisAtoms hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ A0) hΓn
  have hglob := hGlob Cs hC1 A0 hΓn
  obtain ⟨hsup, hkl, htail⟩ := hLk Cs hC3 A0 nobs
  -- near-region inputs
  obtain ⟨Cb4, hCb4, hsymb⟩ := centPcSymbNear hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ Θ A htend hΘ'
  have hCs' : (0 : ℝ) < max Cb4 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsymb' := P3PcSymbNear.mono hsymb (le_max_left Cb4 1)
    (fun n a ω => mul_nonneg (hΔ n a).le (centEnv_nonneg _ a ω))
  have hlow := centPcKLowerFrom hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ Θ A hd htend hDm hDd hDd0 hDf
    hgrid hG (fun x hx => (hΘ x hx).1) hCs' hgrad
  exact P3_thm_globalmle_lan_dN (cgM_isCovModel hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ A) nobs
    hsup hkl htail (centGrid hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ Θ A)
    (centU x₀ Θ h (centDelta Dd L x₀ h)) (centU x₀ Θ' h (centDelta Dd L x₀ h))
    (centGrid_nearLink hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ Θ A hd hDd0 hG htend hΘ)
    (M.kLink_gridN A _ _ _ _ _ _ _ _ _ _) hΓn hΓ hL hF5 hclt
    (centHypP hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ A hd hDd0 hG htend hΘc hΘ'o hΘ'v hsub hΘn)
    hglob hsymb' hCs'.le (centEnvNear (fun j => (hF.order j).1) hh hh1 htend)
    (centRawNear hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ Θ A hΘ) hlow
    (centPcKSpec hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ Θ A htend _)
    (cgFarLink hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ hd htend hK hDd hDint hgrid Θ hΘc hΘv hx₀Θ hΘ A)
    hK hband hKiii

end MLEJets.Bridge
