import GaussianLean.Matrices.L2Compression
import GaussianLean.Matrices.QuadFormBounds

/-!
# Linearity and differentiation of the `L²` compression `l2Mat`

For an orthonormal family `φ₁,…,φ_k` in `L²(ν)` and bounded symbols, the compression
`l2Mat ν φ g = (∫ g φᵢφₗ dν)ᵢₗ` is linear in `g`, and differentiable in a parameter `u` when the symbol is
differentiable pointwise with a bounded measurable envelope on the derivative (dominated differentiation).

* `integrable_symb_basis`: `gφᵢφₗ ∈ L¹` for a bounded symbol `g`;
* `l2Mat_sub_lincomb`: `l2Mat (g - ∑ₐ cₐhₐ) = l2Mat g - ∑ₐ cₐ l2Mat hₐ`;
* `l2Mat_add`, `l2Mat_sub`;
* `integrable_chrW`, `integrable_bdd_mul_chrW`: `Π ∈ L¹`, `hΠ ∈ L¹` for bounded measurable `h`;
* `abs_trace_mul_l2Mat_le`: `|tr(A·ΠGΠ)| ≤ ‖A‖_op ∫|g|Π dν`;
* `hasFDerivAt_l2Mat_apply`: `u ↦ (∫ F_u φᵢφₗ dν)` has derivative `∫ φᵢφₗ F'_{u₀} dν` at `u₀`.
-/

namespace GaussianLean.L2Compression

open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {k : ℕ} {φ : Fin k → X → ℝ}

/-- `gφᵢφₗ` is integrable for a bounded symbol `g`. -/
lemma integrable_symb_basis (hφ : L2Ortho ν φ) {g : X → ℝ} {B : ℝ} (hg : BddSymb ν g B) (i l : Fin k) :
    Integrable (fun x => g x * (φ i x * φ l x)) ν := by
  have := (memLp_symb_mul hφ hg (hφ.memLp i)).integrable_mul (hφ.memLp l)
  exact this.congr (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)

/-- **Linearity**: `l2Mat (g - ∑ₐ cₐhₐ) = l2Mat g - ∑ₐ cₐ • l2Mat hₐ` for bounded symbols. -/
lemma l2Mat_sub_lincomb (hφ : L2Ortho ν φ) {g : X → ℝ} {B : ℝ} (hg : BddSymb ν g B) {q : ℕ} (c : Fin q → ℝ)
    (h : Fin q → X → ℝ) (Bh : Fin q → ℝ) (hh : ∀ a, BddSymb ν (h a) (Bh a)) :
    l2Mat ν φ (fun x => g x - ∑ a, c a * h a x) = l2Mat ν φ g - ∑ a, c a • l2Mat ν φ (h a) := by
  ext i l
  rw [Matrix.sub_apply, Matrix.sum_apply]
  simp only [l2Mat, smul_apply, of_apply, smul_eq_mul]
  have e : (fun x => (g x - ∑ a, c a * h a x) * (φ i x * φ l x)) =
      fun x => g x * (φ i x * φ l x) - ∑ a, c a * (h a x * (φ i x * φ l x)) := by
    ext x; rw [sub_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun a _ => by ring
  rw [e, integral_sub (integrable_symb_basis hφ hg i l)
    (integrable_finsetSum _ fun a _ => (integrable_symb_basis hφ (hh a) i l).const_mul (c a)),
    integral_finsetSum _ fun a _ => (integrable_symb_basis hφ (hh a) i l).const_mul (c a)]
  simp_rw [integral_const_mul]
  rfl

/-- `l2Mat (g + h) = l2Mat g + l2Mat h` for bounded symbols. -/
lemma l2Mat_add (hφ : L2Ortho ν φ) {g h : X → ℝ} {B B' : ℝ} (hg : BddSymb ν g B) (hh : BddSymb ν h B') :
    l2Mat ν φ (fun x => g x + h x) = l2Mat ν φ g + l2Mat ν φ h := by
  ext i l
  simp only [l2Mat, add_apply, of_apply, add_mul]
  exact integral_add (integrable_symb_basis hφ hg i l) (integrable_symb_basis hφ hh i l)

/-- `l2Mat (g - h) = l2Mat g - l2Mat h` for bounded symbols. -/
lemma l2Mat_sub (hφ : L2Ortho ν φ) {g h : X → ℝ} {B B' : ℝ} (hg : BddSymb ν g B) (hh : BddSymb ν h B') :
    l2Mat ν φ (fun x => g x - h x) = l2Mat ν φ g - l2Mat ν φ h := by
  ext i l
  simp only [l2Mat, sub_apply, of_apply, sub_mul]
  exact integral_sub (integrable_symb_basis hφ hg i l) (integrable_symb_basis hφ hh i l)

/-- The Christoffel weight `Π = ∑ᵢφᵢ²` is integrable. -/
lemma integrable_chrW (hφ : L2Ortho ν φ) : Integrable (chrW φ) ν := by
  have := integrable_finsetSum Finset.univ fun i _ => (hφ.memLp i).integrable_sq
  exact this.congr (Eventually.of_forall fun x => by simp [chrW])

/-- `hΠ` is integrable for a bounded symbol `h`. -/
lemma integrable_bdd_mul_chrW (hφ : L2Ortho ν φ) {h : X → ℝ} {B : ℝ} (hh : BddSymb ν h B) :
    Integrable (fun x => h x * chrW φ x) ν :=
  (integrable_chrW hφ).bdd_mul hh.meas (hh.bound.mono fun x hx => by rwa [Real.norm_eq_abs])

/-- **Trace against a compression**: `|tr(A·ΠGΠ)| ≤ ‖A‖_op ∫|g|Π dν` (`ℓ²` operator norm). -/
lemma abs_trace_mul_l2Mat_le (hφ : L2Ortho ν φ) {g : X → ℝ} {B : ℝ} (hg : BddSymb ν g B)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    |(A * l2Mat ν φ g).trace| ≤ ‖A‖ * ∫ x, |g x| * chrW φ x ∂ν := by
  set v : X → Fin k → ℝ := fun x i => φ i x
  have e : (A * l2Mat ν φ g).trace = ∫ x, g x * (v x ⬝ᵥ (A *ᵥ v x)) ∂ν := by
    have hpt : (fun x => g x * (v x ⬝ᵥ (A *ᵥ v x))) =
        fun x => ∑ i, ∑ l, A i l * (g x * (φ l x * φ i x)) := by
      ext x; simp only [v, dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hpt, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun l _ => (integrable_symb_basis hφ hg l i).const_mul (A i l)]
    simp only [trace, diag, Matrix.mul_apply, l2Mat, of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun l _ => (integrable_symb_basis hφ hg l i).const_mul (A i l)]
    exact Finset.sum_congr rfl fun l _ => (integral_const_mul _ _).symm
  have hq : ∀ x, |v x ⬝ᵥ (A *ᵥ v x)| ≤ ‖A‖ * chrW φ x := fun x =>
    (GaussianLean.abs_dotProduct_mulVec_le_opNorm A (v x)).trans_eq (by simp [v, chrW, dotProduct, sq])
  have hint : Integrable (fun x => |g x| * chrW φ x) ν :=
    integrable_bdd_mul_chrW hφ ⟨hg.meas.norm, hg.bound.mono fun x hx => by rwa [abs_abs]⟩
  rw [e, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
    (hint.const_mul _) (ae_of_all _ fun x => ?_))
  dsimp only
  rw [abs_mul]
  calc |g x| * |v x ⬝ᵥ (A *ᵥ v x)| ≤ |g x| * (‖A‖ * chrW φ x) := mul_le_mul_of_nonneg_left (hq x) (abs_nonneg _)
    _ = _ := by ring

/-- **Differentiation under the integral**: if `u ↦ F u x` has derivative `F' u x` for `u ∈ s ∈ 𝓝 u₀`, with
`‖F' u x‖ ≤ Mb x` for a bounded measurable `Mb`, `F u` measurable on `s`, `F u₀` bounded and `F' u₀` measurable,
then every entry `u ↦ ∫ F u φᵢφₗ dν` of `l2Mat ν φ (F u)` has derivative `∫ φᵢφₗ F'_{u₀} dν` at `u₀`. -/
theorem hasFDerivAt_l2Mat_apply (hφ : L2Ortho ν φ) {q : ℕ} {F : (Fin q → ℝ) → X → ℝ}
    {F' : (Fin q → ℝ) → X → ((Fin q → ℝ) →L[ℝ] ℝ)} {u₀ : Fin q → ℝ} {s : Set (Fin q → ℝ)} (hs : s ∈ 𝓝 u₀)
    (hFm : ∀ u ∈ s, AEStronglyMeasurable (F u) ν) {B : ℝ} (hF0 : BddSymb ν (F u₀) B)
    (hF'm : AEStronglyMeasurable (F' u₀) ν) {Mb : X → ℝ} {BM : ℝ} (hMb : BddSymb ν Mb BM)
    (hbound : ∀ x, ∀ u ∈ s, ‖F' u x‖ ≤ Mb x) (hdiff : ∀ x, ∀ u ∈ s, HasFDerivAt (F · x) (F' u x) u)
    (i l : Fin k) :
    HasFDerivAt (fun u => l2Mat ν φ (F u) i l) (∫ x, (φ i x * φ l x) • F' u₀ x ∂ν) u₀ := by
  have hp : AEStronglyMeasurable (fun x => φ i x * φ l x) ν :=
    (hφ.memLp i).aestronglyMeasurable.mul (hφ.memLp l).aestronglyMeasurable
  simp only [l2Mat, of_apply]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun u x => F u x * (φ i x * φ l x))
    (F' := fun u x => (φ i x * φ l x) • F' u x) (bound := fun x : X => ‖Mb x * (φ i x * φ l x)‖) hs
    (Filter.eventually_of_mem hs fun u hu => (hFm u hu).mul hp) (integrable_symb_basis hφ hF0 i l)
    (hp.smul hF'm) (ae_of_all _ fun x u hu => ?_) (integrable_symb_basis hφ hMb i l).norm
    (ae_of_all _ fun x u hu => (hdiff x u hu).mul_const _)
  calc ‖(φ i x * φ l x) • F' u x‖ = ‖F' u x‖ * ‖φ i x * φ l x‖ := by rw [norm_smul, mul_comm]
    _ ≤ ‖Mb x‖ * ‖φ i x * φ l x‖ :=
        mul_le_mul_of_nonneg_right ((hbound x u hu).trans (Real.le_norm_self _)) (norm_nonneg _)
    _ = _ := (norm_mul _ _).symm

end GaussianLean.L2Compression
