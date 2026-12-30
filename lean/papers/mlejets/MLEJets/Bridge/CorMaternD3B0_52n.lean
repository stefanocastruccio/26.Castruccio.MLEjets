import MLEJets.Bridge.CorMaternD3Inst_51q

/-!
# `cor:matern`(a), `d ≤ 3`, `ν` unknown: the 5(b) pilot with an arbitrary fallback value

Review defect D2 of `cor_matern_paper_52k`: in `matern_d3_companion5b_U_51q` the fallback value of the gridded ratio
pilot (used on the event, of probability tending to 0, that the ratio pilot leaves `(d/2, hi)`) was the true `β₀`.
**`matern_d3_companion5b_U_52n`** takes any `b₀ ∈ (d/2, hi)` instead (the general theorem
`grid_paper_F_unknown_companion5b_U_51m` accepts any `b₀ ∈ 𝓑`), so the pilot is a statistic.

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

open MLEJets.Bridge.MaternC5b GaussianLean.MaternKernel

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), `d ≤ 3`, `ν` unknown: one step from the spectral moment (companion Theorem 5(b)) pilot,
with an arbitrary fallback value `b₀ ∈ (d/2, hi)`** of the gridded ratio pilot (used when the ratio pilot leaves
`(d/2, hi)`). `matern_d3_companion5b_U_51q` with `b₀ = β₀` replaced by any `b₀` (the estimator no longer contains the
unknown `β₀`). Same model data and taper construction as the 51q clause. -/
theorem matern_d3_companion5b_U_52n (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hcl : Dd ⊆ closure (interior Dd)) (noise : Option (Fin (0 + 2)))
    (A : P3Atoms (0 + 2) 1 (centNuisCovU (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F η0 hη0) hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {hi : ℝ} (hhi : β₀ < hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo ((d : ℝ) / 2) hi) {η : ℝ} (hη1 : (d : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 (fun _ : Fin (0 + 1) => (0 : ℝ)) 2) 2))) :
    ∃ (χ : Freq d → ℝ) (Lc : ℝ) (hLc : 0 < Lc) (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
      (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
      (hχD : tsupport χ ⊆ interior Dd) (x₀ : Freq d) (hx₀ : χ x₀ ≠ 0),
      type_of% (grid_paper_F_unknown_companion5b_U_51m (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hη0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A (b₀ := b₀) hb₀ (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
      (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc one_pos
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀)
      (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) hη1 hη2
      (linkOK5b_nL_ev hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend (fun _ => rfl) (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
        (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc one_pos
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀)
        (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) (Real.exp_pos τ₀) (κ := fun _ => 0) (by simp)
        ⟨0, 1, one_pos, fun _ _ => by simp⟩)) := by
  obtain ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, x₀, hx₀⟩ := exists_taper_interior_paper hDd0 hcl
  exact ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, x₀, hx₀,
    grid_paper_F_unknown_companion5b_U_51m (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hη0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A (b₀ := b₀) hb₀ (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
      (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc one_pos
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀)
      (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) hη1 hη2
      (linkOK5b_nL_ev hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend (fun _ => rfl) (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
        (MaternC5b.gridModelEv_mB (τ₀ := τ₀) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0 N h m hh hh1 hm hd htend hgrid hLc one_pos
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀)
        (assD_mB (by omega) hρ hc hη0 (by linarith : (d : ℝ) < 2 * β₀) hhi) (Real.exp_pos τ₀) (κ := fun _ => 0) (by simp)
        ⟨0, 1, one_pos, fun _ _ => by simp⟩)⟩

end MLEJets.Bridge.MaternNuisD3
