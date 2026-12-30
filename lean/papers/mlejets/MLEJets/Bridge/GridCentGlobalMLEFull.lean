import MLEJets.Bridge.GridCentGlobalMLE
import MLEJets.Bridge.GridCentRGrad

/-!
# `thm:grid` (unknown smoothness): the global ML theorem without the gradient hypothesis

Paper: `supp/part3.tex`, `thm:grid` (unknown smoothness), via `thm:globalmle`.

* `grid_paper_globalmle_unknown_full`: `grid_paper_globalmle_unknown` with its hypothesis `hgrad`
  (`P3RGradNear`, the `ω`-gradient of the folded ratio in `lem:pc-K`) discharged by `centRGradNear`
  (`GridCentRGrad.lean`), which uses only `ass:K`(i) (`centAssKi`, already a hypothesis) and the clipping
  restriction on `Θ` (already a hypothesis); and without the auxiliary set `Θ'` and its restriction
  `Θ' ⊆ U ∩ B(ϑ₀,1)`: `Θ'` does not occur in the conclusion (`ass:K`(i) is stated on `U`), so it is taken to be
  `U ∩ B(ϑ₀,1)` (open, convex, `⊇ Θ`).

Hypotheses besides the paper's (unchanged from `grid_paper_globalmle_unknown` otherwise):
* `Θ ⊆ U ∩ B(ϑ₀,1) ∩ {|β-β₀| < ε₀/2}` (the clipping domain of `centModel`; the paper's `Θ` is a box with
  `β ∈ [β₋,β₊]`);
* no noise coordinate (Part I of the paper is without measurement error), `Nₙ > 0`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b

set_option linter.unusedSectionVars false

/-- Atoms with every field trivial (used only to read the `A`-independent near set `P3near`). -/
def P3Atoms.triv (q r : ℕ) (N : ℕ → ℕ) : P3Atoms q r N :=
  ⟨fun _ _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0, fun _ => True,
    fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => True,
    fun _ _ _ => True, fun _ => True⟩

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1600000 in
/-- **`thm:grid`, unknown smoothness, global ML** for the centred grid model, without the gradient hypothesis. -/
theorem grid_paper_globalmle_unknown_full {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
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
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 x₀)
    (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    (hK : centAssKi L U γ) (hband : centBandK L x₀ Θ h) (hKiii : centKiii L x₀ Θ h (centDelta Dd L x₀ h))
    (nobs : ℕ → ℝ) :
    ∃ Cs : ℝ, ∀ A0 : P3Atoms (p + 2) r
        (cgM hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm (centDelta_pos hF hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N,
      let P := (cgM hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm (centDelta_pos hF hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel
        (cgA hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm (centDelta_pos hF hd hh hh1 hDd0 hG) Cs A0)
      ∀ uh eh, P.IsMax P.L (centU x₀ Θ h (centDelta Dd L x₀ h)) {P.η0} uh eh → P.Expand uh P.η0 ∧
        ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
          TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a := centDelta_pos hF hd hh hh1 hDd0 hG
  exact grid_paper_globalmle_unknown hE hF hU hUc hx₀ hLS hd N hN η0 h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hG hG2 hΓ (Θ' := U ∩ Metric.ball x₀ 1) hΘc hΘv hΘn hΘ (hU.inter Metric.isOpen_ball)
    (hUc.inter (convex_ball _ _)) (fun x hx => ⟨(hΘ x hx).1.1, Metric.mem_ball.2 (hΘ x hx).1.2⟩)
    (fun x hx => ⟨hx.1, Metric.mem_ball.1 hx.2⟩) hK hband hKiii
    (centRGradNear hE hF hU hUc hx₀ hLS N η0 none h m hh hh1 hm hΔ Θ (P3Atoms.triv _ _ _) hK htend hΘ) nobs

end MLEJets.Bridge
