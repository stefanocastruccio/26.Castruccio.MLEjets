import GaussianLean.Traces.GramBessel
import GaussianLean.Densities.Jacobi

/-!
# Differentiating a spectral covariance matrix in a parameter of the density

`Σ[w] = specCov μ x w = (∫ cos⟨ω, x_j - x_k⟩ w(ω) dμ)_{jk}`. If `t ↦ w_t(ω)` is differentiable at `0` with derivative
`w'(ω)` and `|w_t - w_0| ≤ b|t|` near `0` with `b` integrable, then `t ↦ Σ[w_t]` is differentiable at `0` (in the
`L²` operator norm) with derivative `Σ[w']` (`∂Σ = Σ[∂f]`, the first step of the proof of `thm:info`).

* `hasDerivAt_integral_of_lip_at`: the scalar parametric-integral rule with a Lipschitz bound at the base point only
  (the `HasDerivAt` form of Mathlib's `hasFDerivAt_integral_of_dominated_loc_of_lip'`);
* `hasDerivAt_of_hasDerivAt_entry`: a matrix curve differentiable entrywise is differentiable in the `L²` operator
  norm (converse of `GaussianLean.Density.hasDerivAt_entry_of_hasDerivAt`);
* `hasDerivAt_specCov`: the derivative of `t ↦ Σ[w_t]`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace GaussianLean

open MeasureTheory Filter Topology Matrix Metric
open scoped RealInnerProductSpace

/-- **Derivative under the integral sign** with a Lipschitz bound at the base point only. -/
theorem hasDerivAt_integral_of_lip_at {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : ℝ → α → ℝ}
    {F' : α → ℝ} {x₀ : ℝ} {s : Set ℝ} {bound : α → ℝ} (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ x ∈ s, AEStronglyMeasurable (F x) μ) (hF_int : Integrable (F x₀) μ)
    (hF'_meas : AEStronglyMeasurable F' μ)
    (h_lip : ∀ᵐ a ∂μ, ∀ x ∈ s, |F x a - F x₀ a| ≤ bound a * |x - x₀|)
    (hb : Integrable bound μ) (h_diff : ∀ᵐ a ∂μ, HasDerivAt (F · a) (F' a) x₀) :
    Integrable F' μ ∧ HasDerivAt (fun x => ∫ a, F x a ∂μ) (∫ a, F' a ∂μ) x₀ := by
  set L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := StrongDual.smulRightL ℝ ℝ ℝ 1
  have hm : AEStronglyMeasurable (L ∘ F') μ := L.continuous.comp_aestronglyMeasurable hF'_meas
  obtain ⟨hF'_int, key⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' hs hF_meas hF_int hm
    (h_lip.mono fun a ha x hx => by simpa [Real.norm_eq_abs] using ha x hx) hb
    (h_diff.mono fun a ha => ha.hasFDerivAt)
  replace hF'_int : Integrable F' μ := by
    rw [← integrable_norm_iff hm] at hF'_int
    have h2 : Integrable (fun a => ‖F' a‖) μ := by simpa [L, (· ∘ ·), Real.norm_eq_abs] using! hF'_int
    exact (integrable_norm_iff hF'_meas).1 h2
  refine ⟨hF'_int, ?_⟩
  rw [hasDerivAt_iff_hasFDerivAt]
  simpa only [(· ∘ ·), ContinuousLinearMap.integral_comp_comm _ hF'_int] using! key

open scoped Matrix.Norms.L2Operator in
/-- A matrix curve differentiable entrywise is differentiable in the `L²` operator norm. -/
theorem hasDerivAt_of_hasDerivAt_entry {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℝ → Matrix ι ι ℝ}
    {A' : Matrix ι ι ℝ} {t : ℝ} (h : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t) : HasDerivAt A A' t := by
  let L : (ι → ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun M => Matrix.of M
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpi : HasDerivAt (fun s => fun i j => A s i j) (fun i j => A' i j) t :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h i j
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t hpi

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V}

open scoped Matrix.Norms.L2Operator in
/-- **`∂Σ = Σ[∂w]`.** If `t ↦ w_t(ω)` has derivative `w'(ω)` at `0` (a.e.), `|w_t - w_0| ≤ b|t|` for `|t| < ε`
with `b` integrable, `w_t` a.e.-strongly measurable for `|t| < ε`, `w_0` integrable and `w'` a.e.-strongly
measurable, then `t ↦ Σ[w_t]` has derivative `Σ[w']` at `0`. -/
theorem hasDerivAt_specCov {n : ℕ} (x : Fin n → V) {w : ℝ → V → ℝ} {w' : V → ℝ} {b : V → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hmeas : ∀ t ∈ ball (0 : ℝ) ε, AEStronglyMeasurable (w t) μ) (hint : Integrable (w 0) μ)
    (hmeas' : AEStronglyMeasurable w' μ) (hb : Integrable b μ)
    (hlip : ∀ᵐ ω ∂μ, ∀ t ∈ ball (0 : ℝ) ε, |w t ω - w 0 ω| ≤ b ω * |t|)
    (hdiff : ∀ᵐ ω ∂μ, HasDerivAt (fun t => w t ω) (w' ω) 0) :
    HasDerivAt (fun t => specCov μ x (w t)) (specCov μ x w') 0 := by
  refine hasDerivAt_of_hasDerivAt_entry fun j k => ?_
  simp only [specCov, of_apply]
  have hc : Continuous fun ω : V => Real.cos ⟪ω, x j - x k⟫ := by fun_prop
  have hcb : ∀ ω : V, |Real.cos ⟪ω, x j - x k⟫| ≤ 1 := fun ω => Real.abs_cos_le_one _
  refine (hasDerivAt_integral_of_lip_at (F := fun t ω => Real.cos ⟪ω, x j - x k⟫ * w t ω)
    (bound := b) (ball_mem_nhds 0 hε) (fun t ht => hc.aestronglyMeasurable.mul (hmeas t ht))
    (hint.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hcb ω)) (hc.aestronglyMeasurable.mul hmeas') ?_ hb ?_).2
  · filter_upwards [hlip] with ω hω t ht
    rw [← mul_sub, abs_mul, sub_zero]
    calc |Real.cos ⟪ω, x j - x k⟫| * |w t ω - w 0 ω| ≤ 1 * (b ω * |t|) :=
          mul_le_mul (hcb ω) (hω t ht) (abs_nonneg _) zero_le_one
      _ = b ω * |t| := one_mul _
  · filter_upwards [hdiff] with ω hω
    exact hω.const_mul _

end GaussianLean
