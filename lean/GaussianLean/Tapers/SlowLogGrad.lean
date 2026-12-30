import Mathlib

/-!
# Slow variation of a spectral density from a bound on the frequency gradient of its logarithm

`ass:tr-density`(ii) (`sup{f(ω)/f(ω+ζ) : |ω| ≥ ρ, |ζ| ≤ R} → 1`) follows from `|∂_{ω_k} log f(ω)| ≤ C/(1+|ω|)` for each
coordinate `k` (the remark after `ass:tr-density`; the slow-variation clause of `ass:regjet`). The radius depends only
on `d`, `C`, `R` and `ε`, so the statement is uniform over every family with a common `C`.
-/

noncomputable section
set_option autoImplicit false

namespace GaussianLean

open Metric

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `‖L‖ ≤ ∑_k |L e_k|` for a linear functional on `ℝ^d`. -/
lemma norm_clm_le_sum_single (L : E →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ k, |L (EuclideanSpace.single k 1)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : v = ∑ k, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Real.norm_eq_abs]
  calc |∑ k, L (v k • EuclideanSpace.single k 1)| ≤ ∑ k, |L (v k • EuclideanSpace.single k 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |v k| * |L (EuclideanSpace.single k 1)| := by simp [map_smul, abs_mul]
    _ ≤ ∑ k, ‖v‖ * |L (EuclideanSpace.single k 1)| := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k) (abs_nonneg _)
    _ = (∑ k, |L (EuclideanSpace.single k 1)|) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]

/-- **Slow variation from the log-gradient bound, uniformly**: for `C, R, ε > 0` there is `ρ₀` such that every
positive differentiable `f` with `|∂_{ω_k} log f(ω)| ≤ C/(1+|ω|)` has `f(ω) ≤ (1+ε) f(ω+ζ)` for `|ω| ≥ ρ₀`, `|ζ| ≤ R`. -/
theorem slow_of_logGrad_unif (C : ℝ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, ∀ f : E → ℝ, (∀ ω, 0 < f ω) → Differentiable ℝ f →
      (∀ ω (k : Fin d), |fderiv ℝ (fun ξ => Real.log (f ξ)) ω (EuclideanSpace.single k 1)| ≤ C / (1 + ‖ω‖)) →
      ∀ ω ζ : E, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R → f ω ≤ (1 + ε) * f (ω + ζ) := by
  set C' := max C 0
  set L := Real.log (1 + ε)
  have hL : 0 < L := Real.log_pos (by linarith)
  set a := (d : ℝ) * C'
  have ha : 0 ≤ a := by positivity
  refine ⟨R + a * R / L, fun f hpos hdiff hC ω ζ hω hζ => ?_⟩
  set g : E → ℝ := fun ξ => Real.log (f ξ)
  have hg : Differentiable ℝ g := hdiff.log fun ξ => (hpos ξ).ne'
  have hbd : ∀ ξ, ‖fderiv ℝ g ξ‖ ≤ a / (1 + ‖ξ‖) := fun ξ => by
    refine (norm_clm_le_sum_single _).trans ?_
    calc ∑ k, |fderiv ℝ g ξ (EuclideanSpace.single k 1)| ≤ ∑ _k : Fin d, C' / (1 + ‖ξ‖) :=
          Finset.sum_le_sum fun k _ => (hC ξ k).trans
            (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      _ = a / (1 + ‖ξ‖) := by simp [a, mul_div_assoc]
  set B := a / (1 + a * R / L)
  have hB : ∀ ξ ∈ closedBall ω R, ‖fderiv ℝ g ξ‖ ≤ B := fun ξ hξ => by
    refine (hbd ξ).trans (div_le_div_of_nonneg_left ha (by positivity) ?_)
    have h1 : ‖ω‖ - R ≤ ‖ξ‖ := by
      have := norm_sub_norm_le ω ξ
      rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub] at hξ
      linarith
    linarith
  have hmv := (convex_closedBall ω R).norm_image_sub_le_of_norm_fderiv_le
    (fun ξ _ => hg ξ) hB (x := ω + ζ) (y := ω)
    (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hζ) (mem_closedBall_self hR.le)
  rw [sub_add_cancel_left, norm_neg] at hmv
  have hBR : B * R ≤ L := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : a * R / L * L = a * R := div_mul_cancel₀ _ hL.ne'
    nlinarith
  have hdiffg : g ω - g (ω + ζ) ≤ L := by
    have := (Real.norm_eq_abs _ ▸ hmv : |g ω - g (ω + ζ)| ≤ B * ‖ζ‖)
    have hB0 : 0 ≤ B := by positivity
    linarith [le_abs_self (g ω - g (ω + ζ)), mul_le_mul_of_nonneg_left hζ hB0]
  have h1 : f ω = Real.exp (g ω) := (Real.exp_log (hpos ω)).symm
  have h2 : f (ω + ζ) = Real.exp (g (ω + ζ)) := (Real.exp_log (hpos _)).symm
  have h3 : 1 + ε = Real.exp L := (Real.exp_log (by linarith)).symm
  rw [h1, h2, h3, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

end GaussianLean
