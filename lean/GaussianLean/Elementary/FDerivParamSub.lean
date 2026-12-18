import Mathlib

/-!
# The derivative of a difference along a parameter path

* `norm_fderiv_sub_le_of_param`: if `G(t,·)` (`t ∈ [0,1]`) has `t`-derivative `Gₜ(t,·)`, each `Gₜ(t,·)` is
  differentiable with `‖∇Gₜ(t,y)‖ ≤ B(y)` and `B` is continuous at `x`, then the derivative at `x` of
  `y ↦ G(1,y) - G(0,y)` has norm `≤ B(x)`. No symmetry of mixed derivatives is used: the difference is
  Lipschitz near `x` with constant `B(x) + ε` by two mean value inequalities.
-/

namespace GaussianLean

open Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Derivative of a parameter difference.** -/
theorem norm_fderiv_sub_le_of_param {G Gt : ℝ → E → ℝ} {Gt' : ℝ → E → E →L[ℝ] ℝ} {B : E → ℝ} {x : E}
    {D : E →L[ℝ] ℝ}
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, HasDerivWithinAt (fun τ => G τ y) (Gt t y) (Icc 0 1) t)
    (hGt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, HasFDerivAt (Gt t) (Gt' t y) y)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖Gt' t y‖ ≤ B y) (hBc : ContinuousAt B x)
    (hD : HasFDerivAt (fun y => G 1 y - G 0 y) D x) : ‖D‖ ≤ B x := by
  have hB0 : 0 ≤ B x := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩ x)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev : ∀ᶠ y in 𝓝 x, B y < B x + ε := hBc.eventually (gt_mem_nhds (by linarith))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine hD.le_of_lip' (by linarith) ?_
  filter_upwards [ball_mem_nhds x hρ] with y hy
  -- `|Gₜ(t,y) - Gₜ(t,x)| ≤ (B x + ε)|y - x|`
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ‖Gt t y - Gt t x‖ ≤ (B x + ε) * ‖y - x‖ := fun t ht =>
    (convex_ball x ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hGt t ht z).hasFDerivWithinAt) (fun z hz => ((hB t ht z).trans (hball z hz).le))
      (mem_ball_self hρ) hy
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun τ => G τ y - G τ x)
    (f' := fun t => Gt t y - Gt t x) (C := (B x + ε) * ‖y - x‖)
    (fun t ht => (hG t ht y).sub (hG t ht x)) (fun t ht => hin t (Ico_subset_Icc_self ht)) 1
    ⟨zero_le_one, le_rfl⟩
  calc ‖(G 1 y - G 0 y) - (G 1 x - G 0 x)‖ = ‖(G 1 y - G 1 x) - (G 0 y - G 0 x)‖ := by ring_nf
    _ ≤ (B x + ε) * ‖y - x‖ * (1 - 0) := hseg
    _ = (B x + ε) * ‖y - x‖ := by ring

end GaussianLean
