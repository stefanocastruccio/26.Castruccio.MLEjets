import Mathlib

/-!
# Mean-value bounds along segments

Moved from `MLEJets.LkBounds` (general part). Namespace `GaussianLean.R1` kept.
* `mvt_jet`: if `F : ℝ^q → ℝ` has derivative `F' v` on a set containing `[0,u]` with `|F' v (e_a)| ≤ M_a`, then
  `|F u - F 0| ≤ ∑_a |u_a| M_a`;
* `mvt_nuis`: on a convex set, `‖G'‖ ≤ B` gives `|G η - G η₀| ≤ B ‖η - η₀‖`.
(Compare `GaussianLean.abs_sub_le_of_partial_bound` in `Elementary/ExpLogBounds.lean`: sup-norm form on a convex set.)
-/

namespace GaussianLean.R1

open Set

/-! ## Integrating (E) and (N) along segments (mean value theorem) -/

section MVT

/-- **Integrating (E) from `0` to `u`.** If `F = (u ↦ r_{u,η}(ω))` has derivative `F' v` at every point `v` of a set
containing the segment `[0,u]`, with `|∂_{u_a} F(v)| = |F' v (e_a)| ≤ M_a`, then `|F u - F 0| ≤ ∑_a |u_a| M_a`. -/
theorem mvt_jet {q : ℕ} (F : (Fin q → ℝ) → ℝ) (F' : (Fin q → ℝ) → ((Fin q → ℝ) →L[ℝ] ℝ)) (S : Set (Fin q → ℝ))
    (u : Fin q → ℝ) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • u ∈ S) (hF : ∀ v ∈ S, HasFDerivAt F (F' v) v)
    (M : Fin q → ℝ) (hM : ∀ v ∈ S, ∀ a, |F' v (Pi.single a 1)| ≤ M a) :
    |F u - F 0| ≤ ∑ a, |u a| * M a := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => F (t • u)) (F' (t • u) u) (Icc 0 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => t • u) u t := by simpa using (hasDerivAt_id t).smul_const u
    exact ((hF _ (hseg t ht)).comp_hasDerivAt t h1).hasDerivWithinAt
  have hu : u = ∑ a, u a • (Pi.single a (1 : ℝ) : Fin q → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖F' (t • u) u‖ ≤ ∑ a, |u a| * M a := by
    intro t ht
    have hv := hseg t (Ico_subset_Icc_self ht)
    have e : F' (t • u) u = ∑ a, u a * F' (t • u) (Pi.single a 1) := by
      calc F' (t • u) u = F' (t • u) (∑ a, u a • (Pi.single a (1 : ℝ) : Fin q → ℝ)) := by rw [← hu]
        _ = _ := by simp [map_sum, map_smul]
    rw [e, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _ hv a) (abs_nonneg _)
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simpa [Real.norm_eq_abs] using this

/-- **Integrating (N) along `[η₀, η]`.** On a convex set `H` of nuisance values, if `|∂_η r| ≤ B` then
`|r_η - r_{η₀}| ≤ B ‖η - η₀‖`. -/
theorem mvt_nuis {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (G : N → ℝ) (G' : N → N →L[ℝ] ℝ) (H : Set N)
    (hH : Convex ℝ H) (hG : ∀ η ∈ H, HasFDerivWithinAt G (G' η) H η) (B : ℝ) (hB : ∀ η ∈ H, ‖G' η‖ ≤ B)
    {η₀ η : N} (h0 : η₀ ∈ H) (h1 : η ∈ H) : |G η - G η₀| ≤ B * ‖η - η₀‖ := by
  simpa [Real.norm_eq_abs] using hH.norm_image_sub_le_of_norm_hasFDerivWithin_le hG hB h0 h1

end MVT

end GaussianLean.R1
