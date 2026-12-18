import GaussianLean.Matrices.L2CompressionLin
import GaussianLean.Elementary.ParamIntegralWithin

/-!
# Differentiation of the `L²` compression within a convex parameter set

For an orthonormal family `φ₁,…,φ_k` in `L²(ν)` and a symbol `F p` depending on a parameter `p` ranging over a
**convex** set `s` (derivatives within `s`), the entries `p ↦ ∫ F_p φᵢφₗ dν` of `l2Mat ν φ (F p)` are differentiable
within `s` with derivative `∫ φᵢφₗ F'_p dν`, and this derivative is continuous on `s` (dominated convergence), when the
pointwise derivatives `F' p x` are dominated by a bounded measurable envelope.

* `hasFDerivWithinAt_l2Mat_apply_convex`: the derivative within `s`;
* `continuousOn_l2MatDer`: continuity on `s` of `p ↦ ∫ φᵢφₗ F'_p dν`;
* `l2MatDer_apply`: `(∫ φᵢφₗ F'_p dν) v = l2Mat ν φ (F'_p · v)ᵢₗ`;
* `l2Mat_lincomb`: `l2Mat (∑ₐ cₐhₐ) = ∑ₐ cₐ l2Mat hₐ`.
-/

namespace GaussianLean.L2Compression

open MeasureTheory Filter Topology Matrix Set

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {k : ℕ} {φ : Fin k → X → ℝ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The derivative `∫ φᵢφₗ F' dν` of an entry of `l2Mat`. -/
noncomputable def l2MatDer (ν : Measure X) (φ : Fin k → X → ℝ) (F' : X → P →L[ℝ] ℝ) (i l : Fin k) : P →L[ℝ] ℝ :=
  ∫ x, (φ i x * φ l x) • F' x ∂ν

lemma l2MatDer_symm (F' : X → P →L[ℝ] ℝ) (i l : Fin k) : l2MatDer ν φ F' i l = l2MatDer ν φ F' l i := by
  simp only [l2MatDer, mul_comm]

/-- `(φᵢφₗ) • F'` is integrable for a dominated measurable `F'`. -/
lemma integrable_smul_der (hφ : L2Ortho ν φ) {F' : X → P →L[ℝ] ℝ} (hm : AEStronglyMeasurable F' ν)
    {Mb : X → ℝ} {BM : ℝ} (hMb : BddSymb ν Mb BM) (hb : ∀ᵐ x ∂ν, ‖F' x‖ ≤ Mb x) (i l : Fin k) :
    Integrable (fun x => (φ i x * φ l x) • F' x) ν := by
  have hp : AEStronglyMeasurable (fun x => φ i x * φ l x) ν :=
    (hφ.memLp i).aestronglyMeasurable.mul (hφ.memLp l).aestronglyMeasurable
  refine (integrable_symb_basis hφ hMb i l).norm.mono' (hp.smul hm) ?_
  filter_upwards [hb] with x hx
  rw [norm_smul, norm_mul (Mb x), mul_comm]
  exact mul_le_mul_of_nonneg_right (hx.trans (Real.le_norm_self _)) (norm_nonneg _)

/-- **Entries of the derivative**: `(∫ φᵢφₗ F' dν) v = (l2Mat ν φ (F' · v))ᵢₗ`. -/
lemma l2MatDer_apply (hφ : L2Ortho ν φ) {F' : X → P →L[ℝ] ℝ} (hm : AEStronglyMeasurable F' ν)
    {Mb : X → ℝ} {BM : ℝ} (hMb : BddSymb ν Mb BM) (hb : ∀ᵐ x ∂ν, ‖F' x‖ ≤ Mb x) (i l : Fin k) (v : P) :
    l2MatDer ν φ F' i l v = l2Mat ν φ (fun x => F' x v) i l := by
  rw [l2MatDer, ContinuousLinearMap.integral_apply (integrable_smul_der hφ hm hMb hb i l)]
  simp only [l2Mat, of_apply]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only; rw [_root_.smul_apply, smul_eq_mul]; ring)

/-- **Differentiation of an entry of `l2Mat` within a convex set**: if `p ↦ F p x` has derivative `F' p x` within
the convex `s` at every `p ∈ s`, with `‖F' p x‖ ≤ Mb x` for a bounded measurable `Mb`, `F p` measurable on `s`, `F p₀`
bounded and `F' p₀` measurable, then `p ↦ (l2Mat ν φ (F p))ᵢₗ` has derivative `∫ φᵢφₗ F'_{p₀} dν` within `s` at
`p₀`. -/
theorem hasFDerivWithinAt_l2Mat_apply_convex (hφ : L2Ortho ν φ) {F : P → X → ℝ} {F' : P → X → (P →L[ℝ] ℝ)}
    {s : Set P} (hs : Convex ℝ s) {p₀ : P} (hp₀ : p₀ ∈ s) (hFm : ∀ p ∈ s, AEStronglyMeasurable (F p) ν) {B : ℝ}
    (hF0 : BddSymb ν (F p₀) B) (hF'm : AEStronglyMeasurable (F' p₀) ν) {Mb : X → ℝ} {BM : ℝ}
    (hMb : BddSymb ν Mb BM) (hbound : ∀ x, ∀ p ∈ s, ‖F' p x‖ ≤ Mb x)
    (hdiff : ∀ x, ∀ p ∈ s, HasFDerivWithinAt (F · x) (F' p x) s p) (i l : Fin k) :
    HasFDerivWithinAt (fun p => l2Mat ν φ (F p) i l) (l2MatDer ν φ (F' p₀) i l) s p₀ := by
  have hp : AEStronglyMeasurable (fun x => φ i x * φ l x) ν :=
    (hφ.memLp i).aestronglyMeasurable.mul (hφ.memLp l).aestronglyMeasurable
  simp only [l2Mat, of_apply, l2MatDer]
  refine hasFDerivWithinAt_integral_of_dominated_of_fderiv_le_convex
    (F := fun p x => F p x * (φ i x * φ l x)) (F' := fun p x => (φ i x * φ l x) • F' p x)
    (bound := fun x : X => ‖Mb x * (φ i x * φ l x)‖) hs hp₀
    (fun p hp' => (hFm p hp').mul hp) (integrable_symb_basis hφ hF0 i l)
    (hp.smul hF'm) (ae_of_all _ fun x p hp' => ?_) (integrable_symb_basis hφ hMb i l).norm
    (ae_of_all _ fun x p hp' => (hdiff x p hp').mul_const _)
  calc ‖(φ i x * φ l x) • F' p x‖ = ‖F' p x‖ * ‖φ i x * φ l x‖ := by rw [norm_smul, mul_comm]
    _ ≤ ‖Mb x‖ * ‖φ i x * φ l x‖ :=
        mul_le_mul_of_nonneg_right ((hbound x p hp').trans (Real.le_norm_self _)) (norm_nonneg _)
    _ = _ := (norm_mul _ _).symm

/-- **Continuity of the derivative** (dominated convergence): `p ↦ ∫ φᵢφₗ F'_p dν` is continuous on `s` when
`p ↦ F' p x` is continuous on `s` for every `x`, `F' p` is measurable on `s` and dominated by a bounded `Mb`. -/
theorem continuousOn_l2MatDer (hφ : L2Ortho ν φ) {F' : P → X → (P →L[ℝ] ℝ)} {s : Set P}
    (hF'm : ∀ p ∈ s, AEStronglyMeasurable (F' p) ν) {Mb : X → ℝ} {BM : ℝ} (hMb : BddSymb ν Mb BM)
    (hbound : ∀ x, ∀ p ∈ s, ‖F' p x‖ ≤ Mb x) (hc : ∀ x, ContinuousOn (fun p => F' p x) s) (i l : Fin k) :
    ContinuousOn (fun p => l2MatDer ν φ (F' p) i l) s := by
  have hp : AEStronglyMeasurable (fun x => φ i x * φ l x) ν :=
    (hφ.memLp i).aestronglyMeasurable.mul (hφ.memLp l).aestronglyMeasurable
  have hb : ∀ p ∈ s, ∀ᵐ x ∂ν, ‖(φ i x * φ l x) • F' p x‖ ≤ ‖Mb x * (φ i x * φ l x)‖ := fun p hp' =>
    ae_of_all _ fun x => by
      rw [norm_smul, norm_mul (Mb x), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hbound x p hp').trans (Real.le_norm_self _)) (norm_nonneg _)
  have hcont : ∀ᵐ x ∂ν, ContinuousOn (fun p => (φ i x * φ l x) • F' p x) s :=
    ae_of_all _ fun x => (continuous_const_smul (φ i x * φ l x) : Continuous fun T : P →L[ℝ] ℝ =>
      (φ i x * φ l x) • T).comp_continuousOn (hc x)
  have hm : ∀ p ∈ s, AEStronglyMeasurable (fun x => (φ i x * φ l x) • F' p x) ν := fun p hp' =>
    hp.smul (hF'm p hp')
  show ContinuousOn (fun p => ∫ x, (φ i x * φ l x) • F' p x ∂ν) s
  exact continuousOn_of_dominated hm hb (integrable_symb_basis hφ hMb i l).norm hcont

/-- **Linearity**: `l2Mat (∑ₐ cₐhₐ) = ∑ₐ cₐ • l2Mat hₐ` for bounded symbols. -/
lemma l2Mat_lincomb (hφ : L2Ortho ν φ) {q : ℕ} (c : Fin q → ℝ) (h : Fin q → X → ℝ) (Bh : Fin q → ℝ)
    (hh : ∀ a, BddSymb ν (h a) (Bh a)) :
    l2Mat ν φ (fun x => ∑ a, c a * h a x) = ∑ a, c a • l2Mat ν φ (h a) := by
  ext i l
  rw [Matrix.sum_apply]
  simp only [l2Mat, of_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun a _ => by
    simpa only [mul_assoc] using (integrable_symb_basis hφ (hh a) i l).const_mul (c a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_apply, of_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

end GaussianLean.L2Compression
