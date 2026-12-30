import MLEJets.Bridge.GridMaternThmGridAllK
import MLEJets.Bridge.GridMaternKiii
/-!
# Main-text `thm:grid` for Matérn, `1 ≤ d ≤ 3`, all clauses: `ass:K`(ii) and `ass:K`(iii) discharged

* `grid_paper_globalmle_unknown_box_matern_KK`: the unknown-`ν` global ML box theorem for Matérn with both
  `ass:K`(ii) (`ncentBandK`) and `ass:K`(iii) (`ncentKiii`, `GridMaternKiii.lean`) proved;
* `matern_thm_grid_all_KK`: `matern_thm_grid_all_K` without `hKiii`.

Hypotheses beyond the paper's: clauses 1–3 as in `matern_thm_grid_all` (procedure choices only); clause 4: the range
fixed at the truth (no nuisance version of the box theorem), `Θ ⊆ U_b` (the box of `ass:K`).
-/

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton

noncomputable section

namespace MLEJets.Bridge

open Set GaussianLean.L2Compression MLEJets.Partials19b
open MLEJets.Bridge.MaternNuisD3 MLEJets.Bridge.MaternGrid GaussianLean.MaternKernel MLEJets.Bridge.MaternC5b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

variable {τ₀ β₀ : ℝ} {c η0 ηs : P3Vec 1} {ρ ρ' : ℝ}

/-- **The unknown-`ν` global ML box theorem for Matérn, `ass:K`(ii)–(iii) proved** (`ncentBandK`, `ncentKiii`). -/
theorem grid_paper_globalmle_unknown_box_matern_KK (hd : 1 ≤ d) {e : P3Vec 1} (ha : 0 < e.ofLp 0)
    {τ₀ β₀ T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1) (hεβ : (d : ℝ) < 2 * (β₀ - ε))
    {r : ℕ} (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (η0 : P3Vec r) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 0)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘU : Θ ⊆ nUb τ₀ β₀ T ε) (nobs : ℕ → ℝ) :
    type_of% (grid_paper_globalmle_unknown_box_matern_K hd ha hT hε hε1 hεβ N hN η0 h m hh hh1 hm htend hDm hDd
      hDd0 hDf hgrid hΘc hΘv hΘn hΘU (ncentKiii hd ha hε hεβ hDd0 hh hh1 htend hΘU) nobs) :=
  grid_paper_globalmle_unknown_box_matern_K hd ha hT hε hε1 hεβ N hN η0 h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hΘc hΘv hΘn hΘU (ncentKiii hd ha hε hεβ hDd0 hh hh1 htend hΘU) nobs

set_option maxHeartbeats 1600000 in
/-- **Main-text `thm:grid`, Matérn `1 ≤ d ≤ 3`, all clauses**, with `ass:K`(ii) and `ass:K`(iii) discharged in
clause 4 (`ncentBandK`, `ncentKiii`); see the module docstring. -/
theorem matern_thm_grid_all_KK (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ0 : 0 < ρ)
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hcl : Dd ⊆ closure (interior Dd))
    -- atoms (data)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).toAssHS (nU_isOpen β₀)
      (nU_convex β₀) (nX0_mem τ₀ β₀) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).F η0 (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).η0_mem)
        hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    (As : P3Atoms (0 + 1) 1 N) (nobs : ℕ → ℝ)
    (A5 : P3Atoms (0 + 2) 1 (centNuisCov (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0).F ηs hηs) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    -- the known-`ν` ML box (procedure)
    {lo hi : Fin (0 + 1) → ℝ} (hL : τ₀ - 1 < lo 0) (hlo : lo 0 < τ₀) (hhi : τ₀ < hi 0) (hR : hi 0 < τ₀ + 1)
    -- the companion 5(b) pilot tuning (procedure)
    {hiβ : ℝ} (hhiβ : β₀ < hiβ) {η : ℝ} (hη1 : (d : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 (fun _ : Fin (0 + 1) => (0 : ℝ)) 2) 2)))
    -- the unknown-`ν` global ML box
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1) (hεβ : (d : ℝ) < 2 * (β₀ - ε))
    {Θ : Set (Jet 0)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘU : Θ ⊆ nUb τ₀ β₀ T ε) :
    type_of% (grid_paper_F_unified_matern_ML hd hd3 hβ hρ0 hρ hc hη0 N hN noise h m hh hh1 hm htend hDm hDd hDd0
      hDf hgrid A As nobs hL hlo hhi hR) ∧
    type_of% (grid_paper_F_unified_matern_companion_paperD hd hd3 hβ hρ hc hη0 N hN noise h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid A As nobs hcl) ∧
    type_of% (grid_paper_F_unknown_companion5b_matern_mB_paper hd hd3 hβ hρ hc hη0 hηs N noise h m hh hh1 hm
      htend hDm hDd hDd0 hDf hgrid hcl A5 hhiβ hη1 hη2) ∧
    type_of% (grid_paper_globalmle_unknown_box_matern_KK hd (pos_of_mem_H hρ hc hη0) hT hε hε1 hεβ N hN η0 h m hh
      hh1 hm htend hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU nobs) :=
  ⟨grid_paper_F_unified_matern_ML hd hd3 hβ hρ0 hρ hc hη0 N hN noise h m hh hh1 hm htend hDm hDd hDd0
      hDf hgrid A As nobs hL hlo hhi hR,
    grid_paper_F_unified_matern_companion_paperD hd hd3 hβ hρ hc hη0 N hN noise h m hh hh1 hm htend
      hDm hDd hDd0 hDf hgrid A As nobs hcl,
    grid_paper_F_unknown_companion5b_matern_mB_paper hd hd3 hβ hρ hc hη0 hηs N noise h m hh hh1 hm
      htend hDm hDd hDd0 hDf hgrid hcl A5 hhiβ hη1 hη2,
    grid_paper_globalmle_unknown_box_matern_KK hd (pos_of_mem_H hρ hc hη0) hT hε hε1 hεβ N hN η0 h m hh
      hh1 hm htend hDm hDd hDd0 hDf hgrid hΘc hΘv hΘn hΘU nobs⟩

end MLEJets.Bridge
