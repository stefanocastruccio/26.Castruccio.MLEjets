import Mathlib
import AsymptoticStats.Rates.Slutsky
/-!
# Slutsky for normalized least-squares fits

`ls_slutsky`: if the normalized (random) Gram matrices `Â_N → G` in probability, the deterministic ones `B_N → G`,
`G` invertible, and the normalized scores satisfy `x̂_N - y_N = o_P(1)`, `y_N = O_P(1)`, then
`Â_N⁻¹x̂_N - B_N⁻¹y_N = o_P(1)`. Matrices are measured entrywise (as elements of `Fin p → Fin p → ℝ`, sup norm).

This is the final Slutsky step of Proposition `onestep` (companion supplement, step (e)): it compares the one-step
fit, in the score form `thetaHatC_score_form`, with the oracle fit.
-/

open MeasureTheory ProbabilityTheory Filter Matrix AsymptoticStats
open scoped Topology

noncomputable section

namespace Microergodic.C5b

variable {p : ℕ}

/-- A matrix as an element of `Fin p → Fin p → ℝ` (entrywise sup norm). -/
def toPi (M : Matrix (Fin p) (Fin p) ℝ) : Fin p → Fin p → ℝ := fun i j => M i j

lemma continuous_toPi : Continuous (toPi (p := p)) :=
  continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp (continuous_apply i)

lemma continuous_of_pi : Continuous (fun F : Fin p → Fin p → ℝ => Matrix.of F) :=
  continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp (continuous_apply i)

/-- `‖Mv‖ ≤ p‖M‖‖v‖` for the entrywise sup norm. -/
lemma norm_mulVec_le_pi (M : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) :
    ‖M *ᵥ v‖ ≤ p * (‖toPi M‖ * ‖v‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |M i j * v j| ≤ ∑ _j : Fin p, ‖toPi M‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have h1 : |M i j| ≤ ‖toPi M‖ := by
          have a1 : ‖toPi M i j‖ ≤ ‖toPi M i‖ := norm_le_pi_norm _ j
          have a2 : ‖toPi M i‖ ≤ ‖toPi M‖ := norm_le_pi_norm _ i
          rw [Real.norm_eq_abs] at a1
          exact a1.trans a2
        have h2 : |v j| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v j
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = p * (‖toPi M‖ * ‖v‖) := by simp

lemma continuousAt_matrix_inv_pi (G : Matrix (Fin p) (Fin p) ℝ) (hG : IsUnit G.det) :
    ContinuousAt (fun F : Fin p → Fin p → ℝ => toPi (Matrix.of F)⁻¹) (toPi G) := by
  have h : ContinuousAt (fun M : Matrix (Fin p) (Fin p) ℝ => M⁻¹) G := by
    refine continuousAt_matrix_inv G ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hG.ne_zero
  have hG' : Matrix.of (toPi G) = G := rfl
  have h' : ContinuousAt (fun M : Matrix (Fin p) (Fin p) ℝ => M⁻¹) (Matrix.of (toPi G)) := by rw [hG']; exact h
  exact continuous_toPi.continuousAt.comp (h'.comp continuous_of_pi.continuousAt)

/-- **Slutsky for normalized least-squares fits.** -/
theorem ls_slutsky {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    (A : ∀ N, Ω N → Matrix (Fin p) (Fin p) ℝ) (B : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (G : Matrix (Fin p) (Fin p) ℝ) (hG : IsUnit G.det)
    (hA : TendstoInProb P atTop (fun N ω => toPi (A N ω)) (toPi G))
    (hB : Tendsto (fun N => toPi (B N)) atTop (𝓝 (toPi G)))
    (x y : ∀ N, Ω N → Fin p → ℝ) (hxy : IsLittleOP P atTop (fun N ω => x N ω - y N ω) 1)
    (hy : IsBigOP P atTop y 1) :
    IsLittleOP P atTop (fun N ω => (A N ω)⁻¹ *ᵥ x N ω - (B N)⁻¹ *ᵥ y N ω) 1 := by
  set inv : (Fin p → Fin p → ℝ) → (Fin p → Fin p → ℝ) := fun F => toPi (Matrix.of F)⁻¹
  have hcont : ContinuousAt inv (toPi G) := continuousAt_matrix_inv_pi G hG
  have hinv : ∀ M : Matrix (Fin p) (Fin p) ℝ, inv (toPi M) = toPi M⁻¹ := fun M => rfl
  -- `Â⁻¹ - G⁻¹ = o_P(1)`
  have hAi : IsLittleOP P atTop (fun N ω => inv (toPi (A N ω)) - inv (toPi G)) 1 :=
    tendstoInProb_iff_isLittleOP.1 (hA.continuousAt_comp hcont)
  -- `B⁻¹ - G⁻¹ = o(1)`
  have hBi : IsLittleOP P atTop (fun N (_ : Ω N) => inv (toPi (B N)) - inv (toPi G)) 1 := by
    refine isLittleOP_of_isLittleO ?_
    have ht : Tendsto (fun N => inv (toPi (B N)) - inv (toPi G)) atTop (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.2 ((hcont.tendsto).comp hB)
    exact (Asymptotics.isLittleO_one_iff ℝ).2 ht
  -- `Â⁻¹ = O_P(1)`
  have hAb : IsBigOP P atTop (fun N ω => toPi (A N ω)⁻¹) 1 := by
    have hc : IsBigOP P atTop (fun N (_ : Ω N) => inv (toPi G)) 1 :=
      isBigOP_of_isBigO (Asymptotics.isBigO_const_one _ _ _)
    have := hAi.isBigOP.add hc
    simp only [sub_add_cancel, hinv] at this
    exact this
  have hAB : IsLittleOP P atTop (fun N ω => toPi ((A N ω)⁻¹ - (B N)⁻¹)) 1 := by
    have := hAi.sub hBi
    simp only [sub_sub_sub_cancel_right, hinv] at this
    exact this
  have t1 : IsLittleOP P atTop (fun N ω => (A N ω)⁻¹ *ᵥ (x N ω - y N ω)) (1 * 1) :=
    hAb.of_norm_le_mul_isLittleOP hxy p (Eventually.of_forall fun N ω => norm_mulVec_le_pi _ _)
  have t2 : IsLittleOP P atTop (fun N ω => ((A N ω)⁻¹ - (B N)⁻¹) *ᵥ y N ω) (1 * 1) :=
    hAB.of_norm_le_mul hy p (Eventually.of_forall fun N ω => norm_mulVec_le_pi _ _)
  have e : ∀ N ω, (A N ω)⁻¹ *ᵥ x N ω - (B N)⁻¹ *ᵥ y N ω =
      (A N ω)⁻¹ *ᵥ (x N ω - y N ω) + ((A N ω)⁻¹ - (B N)⁻¹) *ᵥ y N ω := by
    intro N ω; rw [mulVec_sub, sub_mulVec]; abel
  simp only [one_mul] at t1 t2
  simpa only [e] using t1.add t2

end Microergodic.C5b
