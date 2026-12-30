import MLEJets.Bridge.P3MaternGrid
import MLEJets.Bridge.P3JointMlePaperH

/-!
# `cor:matern`(a), `ν` known, `d ≤ 3`: joint ML and the random limit of the fitted range

Paper: `sections/part1.tex` l.72 ("It is attained by ... maximum likelihood, whether the range is fixed at any value
or ... the likelihood is also maximised over the range; in the latter case the fitted range converges to a random
limit that depends on the particular realisation of the field, not to the true range").

* **`MaternParams.matern_grid_jointmle_field`**: `P3_thm_jointmle_paper_H` (thm:jointmle (a), (b), with the
  paper's assumptions) for the Matérn grid model of `MaternParams` (jet `log(C_νφ)`, range `α ∈ H = [c-ρ, c+ρ]`),
  every hypothesis on `f` discharged with the lemmas of `matern_grid_b`: for every closed nonempty `H₁ ⊆ H` the
  joint maximiser over `box × H₁` is efficient (`⇒ N(0,1)`), asymptotically independent of the field on `D`; the
  profile in the range converges uniformly on `H` to a continuous random field `L` (a version of the field on `D`),
  and the fitted range converges in probability to the set of maximisers of `L` over `H₁` (to the maximiser when
  it is a.s. unique). Extra paper condition used: `D ⊆ cl(int D)` (`sec:setting`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternGrid.MaternParams

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.MaternKernel
open MLEJets.Bridge GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ} (P : MaternParams d)

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 3200000 in
/-- **`cor:matern`(a), `ν` known: joint ML over `box × H₁` and the random limit of the fitted range**. -/
theorem matern_grid_jointmle_field (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 1 1 P.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {lo hi : Fin 1 → ℝ} (hlo : ∀ b, lo b < P.ϑ0.ofLp b) (hhi : ∀ b, P.ϑ0.ofLp b < hi b)
    (hL : P.L < lo 0) (hR : hi 0 < P.R) (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ)
    {H1 : Set (P3Vec 1)} (hH1 : H1 ⊆ P.model.H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    (hDint : Dd ⊆ closure (interior Dd)) :
    type_of% (P3FoldModelABH.P3_thm_jointmle_paper_H (M := P.model) one_pos hN A P.assBC2H hd hDm hDd hDd0 hDf
      hgrid P.assB2 P.evenH hlo hhi (P.hΘ hL hR) hh0 (fun _ => by simp [model]) (P.hC1 (cD_pos hDd0)) rfl nobs
      (P.hC2 (cD_pos hDd0)) Matrix.PosDef.one (P.hAssD (cD_pos hDd0)) (P.assHi hd3) (convex_closedBall _ _)
      hH1 hH1c hH1n hDint P.interior_H_nonempty) :=
  P3FoldModelABH.P3_thm_jointmle_paper_H (M := P.model) one_pos hN A P.assBC2H hd hDm hDd hDd0 hDf
      hgrid P.assB2 P.evenH hlo hhi (P.hΘ hL hR) hh0 (fun _ => by simp [model]) (P.hC1 (cD_pos hDd0)) rfl nobs
      (P.hC2 (cD_pos hDd0)) Matrix.PosDef.one (P.hAssD (cD_pos hDd0)) (P.assHi hd3) (convex_closedBall _ _)
      hH1 hH1c hH1n hDint P.interior_H_nonempty

end MLEJets.Bridge.MaternGrid.MaternParams
