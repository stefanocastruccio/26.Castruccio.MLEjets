import MLEJets.GridTaper.CompanionShellCesaro
import MLEJets.GridTaper.CompanionBoundaryUpper
/-!
# Boundary case `γ_j = d/2`: the main (direction-profile) sum has the sharp log constant
(companion paper: `appendix.tex`, Section `app:grid`, "Riemann sums"; cor:closedform (a), step (b)+(c))

* **`GridModelPaper.mainSum_div_log_tendsto`**: for any `GridModelPaper`,
  `∑_{k ∈ 𝒦_N} |k|^{-d} ẽ_j(k̂)² / log(1/h) → C_j / (2 log 2)`,
  `C_j = (L/2π)^d ∫_{|u|≤1} |u|^{-d} 1_{|u|>1/2} ẽ_j(û)² du` (`= (L/2π)^d log 2 ∫_{S^{d-1}} ẽ_j² dσ`
  in polar coordinates, not formalised here).
  What remains for `D_{N,jj}/log(1/h)` is the error `D_{N,jj} - mainSum = o(log(1/h))`
  (`a_smooth_eta`, `gDir_sub_dir`, `M.C1`).
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

noncomputable section

namespace Microergodic

variable {d J : ℕ}

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
variable (M : GridModelPaper D f μ e β γ γR)
include M

theorem mainSum_div_log_tendsto (j : Fin (J + 1)) :
    Tendsto (fun N => (∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(d : ℝ)) *
        eDir e j (‖freqPt D.L k‖⁻¹ • freqPt D.L k) ^ 2) / Real.log (1 / D.h N)) atTop
      (𝓝 (((D.L / (2 * π)) ^ d * ∫ u in closedBall (0 : Freq d) 1,
        ‖u‖ ^ (-(d : ℝ)) * ((if 1 / 2 < ‖u‖ then 1 else 0) * eDir e j (‖u‖⁻¹ • u) ^ 2)) /
          (2 * Real.log 2))) := by
  have H := M.gcHyp
  have hd := M.d_pos
  have hL := M.design.L_pos
  have hK := M.design.K0_pos
  have hr := H.r_pos
  set w : Freq d → ℝ := fun y => eDir e j y ^ 2
  have hwc : ContinuousOn w (sphere 0 1) :=
    ((H.e_cont j).div (H.e_cont 0) fun y hy => (H.e0_pos y hy).ne').pow 2
  have hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y := fun y _ => sq_nonneg _
  have hwe : ∀ y, w (-y) = w y := fun y => by simp only [w, eDir, M.basis.e_even]
  have hT := (tendsto_halfSum_div_log hd hL hK hwc hw0 hwe).comp M.R_tendsto
  have hℓ : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT)
    exact this.congr fun N => by rw [Function.comp_apply, Function.comp_apply, one_div]
  have hratio : Tendsto (fun N => Real.log (D.c * π / D.h N) / Real.log (1 / D.h N)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N => Real.log (D.c * π) / Real.log (1 / D.h N)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hℓ
    have h1 := h0.const_add 1
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hℓ.eventually (eventually_gt_atTop 0)] with N hN
    have hh := M.design.h_pos N
    rw [show D.c * π / D.h N = D.c * π * (1 / D.h N) by ring, Real.log_mul hr.ne' (by positivity)]
    rw [add_div, div_self hN.ne', add_comm]
  have hprod := hT.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [(M.R_tendsto.eventually (eventually_gt_atTop 1)),
    hℓ.eventually (eventually_gt_atTop 0)] with N hN hℓN
  have hlR : Real.log (D.c * π / D.h N) ≠ 0 := (Real.log_pos hN).ne'
  simp only [Function.comp_apply, GridDesign.K, w]
  field_simp
  rfl

end GridModelPaper

end Microergodic
