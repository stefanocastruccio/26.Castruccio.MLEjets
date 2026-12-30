import MLEJets.FarLatticeLip

/-!
# (FR3) of `cor:far`(b),(c) from the `ω`-gradient bound and the band condition `eq:far-bandK`

Paper: `supp/tool_far.tex`, (FR3) in the proof of `cor:far`: "In (b),(c), `|∇x| ≤ C/K` on the band by the
`ω`-gradient bounds at `p_Q` and `f₀`; `eq:far-bandK` applies at the scale `K` […] and
`∑_k min{x_k², 1} ≥ cC₀²mL^{-2} - CmR/K`". General (no model): `x` even, measurable, differentiable off the origin
with `|∇x(ω)| ≤ G(1+|ω|)^{-1}` (the difference of two log-densities satisfying `|∇_ω log f| ≤ C(1+|ω|)^{-1}`,
`ass:nlbeta`(i)).

* `lip_on_band`: on the band `K/2 ≤ |k| ≤ K`, `|x(k + ζ) - x(k)| ≤ (4G/K)|ζ|` for `|ζ| ≤ K/4` (mean value
  inequality on the segment, which stays in `|ω| ≥ K/4`).
* **`far_sep_grad`**: `lem:far-lattice` (`far_lattice_paper_lip`) with this gradient bound:
  `∑_{m ∈ 𝒦} min{x(sm)², 1} ≥ c'm(K^{-d}∫_B min{x², 1} - C'(s/K + 4Gs/K))`, `m = 2#𝒦`, `c K^d/s^d ≤ m ≤ C K^d/s^d`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.QuFar

open MeasureTheory Set Metric GaussianLean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Lipschitz bound on the band cells** from the gradient bound `|∇x(ω)| ≤ G(1+|ω|)^{-1}` off the origin. -/
theorem lip_on_band {x : E → ℝ} {x' : E → (E →L[ℝ] ℝ)} {G K : ℝ} (hG : 0 ≤ G) (hK : 0 < K)
    (hx : ∀ ω, ω ≠ 0 → HasFDerivAt x (x' ω) ω ∧ ‖x' ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    {k ζ : E} (hk : K / 2 ≤ ‖k‖) (hζ : ‖ζ‖ ≤ K / 4) :
    |x (k + ζ) - x k| ≤ 4 * G / K * ‖ζ‖ := by
  set seg := segment ℝ k (k + ζ)
  have hsub : seg ⊆ closedBall k ‖ζ‖ :=
    (convex_closedBall k ‖ζ‖).segment_subset (mem_closedBall_self (norm_nonneg _))
      (by rw [mem_closedBall, dist_eq_norm]; simp)
  have hlow : ∀ y ∈ seg, K / 4 ≤ ‖y‖ := by
    intro y hy
    have h1 : ‖y - k‖ ≤ ‖ζ‖ := by have := hsub hy; rwa [mem_closedBall, dist_eq_norm] at this
    have h2 : ‖k‖ ≤ ‖y‖ + ‖y - k‖ := by
      have := norm_sub_le y (y - k); simp at this; linarith [norm_sub_rev y k]
    linarith
  have hderiv : ∀ y ∈ seg, HasFDerivWithinAt x (x' y) seg y := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h; have := hlow y hy; rw [h, norm_zero] at this; linarith
    exact (hx y hy0).1.hasFDerivWithinAt
  have hbound : ∀ y ∈ seg, ‖x' y‖ ≤ 4 * G / K := by
    intro y hy
    have hy0 : y ≠ 0 := by
      intro h; have := hlow y hy; rw [h, norm_zero] at this; linarith
    refine (hx y hy0).2.trans ?_
    have h1 : K / 4 ≤ 1 + ‖y‖ := by linarith [hlow y hy]
    have hK4 : 0 < K / 4 := by linarith
    calc G * (1 + ‖y‖)⁻¹ ≤ G * (K / 4)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hK4 h1) hG
      _ = 4 * G / K := by field_simp
  have h := (convex_segment k (k + ζ)).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
    (left_mem_segment ℝ k (k + ζ)) (right_mem_segment ℝ k (k + ζ))
  rw [Real.norm_eq_abs, add_sub_cancel_left] at h
  exact h

/-- **(FR3) from the gradient bound** (`lem:far-lattice` in the paper's form, `far_lattice_paper_lip`): constants
depending only on `d`. -/
theorem far_sep_grad (hd : 0 < d) :
    ∃ C₀ c C c' C' : ℝ, 0 < C₀ ∧ 0 < c ∧ 0 < C ∧ 0 < c' ∧ 0 ≤ C' ∧
      ∀ (H : Set E) (u : E), HalfSpaceLike H u →
      ∀ (K s : ℝ), 1 ≤ K → 0 < s → s ≤ K / C₀ → Real.sqrt d * s ≤ K / 2 →
      c * K ^ d / s ^ d ≤ 2 * ((bandIdx d s K H).card : ℝ) ∧
      2 * ((bandIdx d s K H).card : ℝ) ≤ C * K ^ d / s ^ d ∧
      ∀ (G : ℝ) (x : E → ℝ) (x' : E → (E →L[ℝ] ℝ)), 0 ≤ G → (∀ ω, x (-ω) = x ω) → Measurable x →
        (∀ ω, ω ≠ 0 → HasFDerivAt x (x' ω) ω ∧ ‖x' ω‖ ≤ G * (1 + ‖ω‖)⁻¹) →
        c' * (2 * ((bandIdx d s K H).card : ℝ)) *
            ((∫ ω in closedAnnulus (K / 2) K, min (x ω ^ 2) 1) / K ^ d - C' * (s / K + 4 * G / K * s)) ≤
          ∑ m ∈ bandIdx d s K H, min (x (lcPt d s m) ^ 2) 1 := by
  obtain ⟨C₀, c, C, c', C', hC₀, hc, hC, hc', hC', h⟩ := far_lattice_paper_lip hd
  refine ⟨C₀, c, C, c', C', hC₀, hc, hC, hc', hC', fun H u hH K s hK hs hsK hsd => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h H u hH K s hK hs hsK
  refine ⟨h1, h2, fun G x x' hG hev hxm hx => ?_⟩
  have hK0 : 0 < K := by linarith
  refine h3 (4 * G / K) x (by positivity) hev hxm fun k hk ζ hζ => ?_
  have hkK : K / 2 ≤ ‖k‖ := hk.1
  have hζK : ‖ζ‖ ≤ K / 4 := by linarith
  exact lip_on_band hG hK0 hx hkK hζK

end MLEJets.QuFar
