import Mathlib

/-!
# Linear forms on `ℝ^q`

`clm_ext_single`: a continuous linear form on `Fin q → ℝ` is determined by its values on the basis vectors;
`norm_sum_smul_proj_le`: `‖∑ₐ cₐ proj_a‖ ≤ qK` when `|cₐ| ≤ K`.
-/

namespace GaussianLean

variable {q : ℕ}

/-- A linear form on `ℝ^q` is determined by its values on the basis vectors. -/
lemma clm_ext_single {L₁ L₂ : (Fin q → ℝ) →L[ℝ] ℝ} (h : ∀ a, L₁ (Pi.single a 1) = L₂ (Pi.single a 1)) : L₁ = L₂ := by
  refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext fun a x => ?_)
  have e : (Pi.single a x : Fin q → ℝ) = x • Pi.single a 1 := by
    ext b; by_cases hb : b = a <;> simp [hb]
  simp only [ContinuousLinearMap.coe_coe, e, map_smul, h a]

lemma norm_sum_smul_proj_le {c : Fin q → ℝ} {K : ℝ} (hc : ∀ a, |c a| ≤ K) :
    ‖∑ a, c a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a‖ ≤ q * K := by
  have hK : 0 ≤ q * K := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · simp [hq]
    · exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hc ⟨0, hq⟩))
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  rw [_root_.sum_apply, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a, |(c a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a) x|
      ≤ ∑ _a : Fin q, K * ‖x‖ := Finset.sum_le_sum fun a _ => by
        change |c a * x a| ≤ K * ‖x‖; rw [abs_mul]
        exact mul_le_mul (hc a) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x a) (abs_nonneg _)
          ((abs_nonneg _).trans (hc a))
    _ = q * K * ‖x‖ := by simp [Finset.sum_const]; ring

end GaussianLean
