import MLEJets.Bridge.CorMaternD3Inst_51q

/-!
# `cor:matern`(a), `d ≤ 3`, `ν` unknown: ML with the range held fixed, as a named corollary

Review point m2. **`matern_d3_fixedrange_ml_52n`**: the `H₁ = {a*}` instance of `matern_d3_joint_ml_51q`
(maximum likelihood over `Θb × H₁` for any closed nonempty `H₁ ⊆ H`), stated for a fixed range `a* ∈ H`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternNuisD3

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge Microergodic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), `d ≤ 3`, `ν` unknown, ML with the range held fixed at any value `a* ∈ H`** (review point m2):
the case `H₁ = {a*}` of `matern_d3_joint_ml_51q` on the true (unclipped) Gaussian likelihood. Every maximiser of the
likelihood over `Θb × {a*}` (the range fixed at `a*`) is efficient: `Expand` and `⇒ N(0, gram2⁻¹)` under the truth
(whose range `η0 ∈ H` need not equal `a*`). -/
theorem matern_d3_fixedrange_ml_52n (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θb : Set (Jet 0)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbn : Θb ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘbU : Θb ⊆ nBox τl τu βl βu) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (0 + 2) 1 N) (nobs : ℕ → ℝ) (astar : P3Vec 1),
    astar ∈ Metric.closedBall c ρ →
    let M := (centNuisDU (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).toAssHS (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N h m hh hh1 hm Dd hDd0 (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).toAssHS.η0_mem (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)).toModel
      (cnJAtoms_KU 2 (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).toAssHS (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N h m hh hh1 hm Dd hDd0 (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).toAssHS.η0_mem (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) Cr Cn A0)
    let Lik := centNuisLikU (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).toAssHS (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) none h m
      (centDelta_pos ((nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).toAssHS.F η0 (nassHSU_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).toAssHS.η0_mem) hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm
    ∀ uh eh, M.IsMax Lik (centU (nX0 τ₀ β₀) Θb h (centDelta Dd (nL η0) (nX0 τ₀ β₀) h)) {astar} uh eh →
      M.Expand uh M.η0 ∧ ((∀ n, AEMeasurable (uh n) (M.QM M.η0)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM M.η0) (multivariateGaussian 0 (gram2 d β₀)⁻¹)) := by
  obtain ⟨C₀, Cn, H⟩ := matern_d3_joint_ml_51q hd hd3 hτl hτu hβl hβlo hβhi hρ0 hρ hc hη0 N hN h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hΘbc hΘbv hΘbn hΘbU
  exact ⟨C₀, Cn, fun Cr hCr A0 nobs astar ha =>
    H Cr hCr A0 nobs {astar} (Set.singleton_subset_iff.2 ha) isClosed_singleton (Set.singleton_nonempty astar)⟩

end MLEJets.Bridge.MaternNuisD3
