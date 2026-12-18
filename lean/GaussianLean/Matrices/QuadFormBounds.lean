import Mathlib

/-!
# Elementary bounds for real quadratic forms

General facts used across the libraries and the paper folders (consolidated, round 22a):
* `dotProduct_self_nonneg'`: `0 ≤ x ⬝ᵥ x` for real vectors;
* `abs_dotProduct_mulVec_le_opNorm`: `|xᵀYx| ≤ ‖Y‖_op xᵀx` (`ℓ²` operator norm);
* `posDef_quad_lower`: a positive definite matrix has `uᵀAu ≥ m‖u‖²` on `EuclideanSpace ℝ (Fin q)` for some `m > 0`.
-/

namespace GaussianLean

open Matrix

/-- `0 ≤ x ⬝ᵥ x` for a real vector. -/
lemma dotProduct_self_nonneg' {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

open scoped Matrix.Norms.L2Operator in
/-- `|xᵀYx| ≤ ‖Y‖_op xᵀx`. -/
lemma abs_dotProduct_mulVec_le_opNorm {n : Type*} [Fintype n] [DecidableEq n] (Y : Matrix n n ℝ)
    (x : n → ℝ) : |x ⬝ᵥ (Y *ᵥ x)| ≤ ‖Y‖ * (x ⬝ᵥ x) := by
  have h1 := abs_real_inner_le_norm (WithLp.toLp 2 x : EuclideanSpace ℝ n) (WithLp.toLp 2 (Y *ᵥ x))
  have e : ∀ a b : n → ℝ, inner ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ n) (WithLp.toLp 2 b) = a ⬝ᵥ b := by
    intro a b; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [e] at h1
  have h2 := Y.l2_opNorm_mulVec x
  have h3 : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := by
    rw [← real_inner_self_eq_norm_sq, e]
  calc _ ≤ _ := h1
    _ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ * (‖Y‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖Y‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 := by ring
    _ = _ := by rw [h3]

/-- **Coercivity of a positive definite form** (compactness of the unit sphere): `uᵀAu ≥ m‖u‖²`, `m > 0`. -/
lemma posDef_quad_lower {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (hA : A.PosDef) :
    ∃ m > 0, ∀ u : EuclideanSpace ℝ (Fin q),
      m * ‖u‖ ^ 2 ≤ (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u) := by
  set Q : EuclideanSpace ℝ (Fin q) → ℝ := fun u => (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u) with hQ
  have hcont : Continuous Q := by
    simp only [hQ, dotProduct, mulVec]
    fun_prop
  have hsmul : ∀ (t : ℝ) u, Q (t • u) = t ^ 2 * Q u := by
    intro t u
    simp [hQ, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    refine ⟨1, one_pos, fun u => ?_⟩
    have : u = 0 := Subsingleton.elim _ _
    subst this; simp
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin q)) 1).Nonempty := by
    have : Nontrivial (EuclideanSpace ℝ (Fin q)) := by
      have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
      infer_instance
    exact (NormedSpace.sphere_nonempty.mpr zero_le_one)
  obtain ⟨v, hv, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin q)) 1).exists_isMinOn hne
    hcont.continuousOn
  have hv0 : WithLp.ofLp v ≠ 0 := by
    intro h
    have : v = 0 := by
      have := congrArg (WithLp.toLp 2) h; simpa using this
    simp [this] at hv
  have hpos : 0 < Q v := hA.dotProduct_mulVec_pos hv0
  refine ⟨Q v, hpos, fun u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hw : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin q)) 1 := by
    simp [norm_smul, hnu.ne']
  have := hmin hw
  change Q v ≤ Q (‖u‖⁻¹ • u) at this
  rw [hsmul] at this
  have h2 : (‖u‖⁻¹) ^ 2 * ‖u‖ ^ 2 = 1 := by field_simp
  calc Q v * ‖u‖ ^ 2 ≤ (‖u‖⁻¹ ^ 2 * Q u) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
    _ = (‖u‖⁻¹ ^ 2 * ‖u‖ ^ 2) * Q u := by ring
    _ = Q u := by rw [h2, one_mul]

end GaussianLean
