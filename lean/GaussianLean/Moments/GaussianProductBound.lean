import Mathlib
import GaussianLean.SamplePaths.Isserlis
/-!
# Fourth-moment product bounds for jointly Gaussian variables

Let `S` be a subspace of `L²(P)` all of whose elements are centred Gaussian (e.g. a Gaussian Hilbert space
`gaussianSpace μ U`). A real function `f : Ω → ℝ` is *in the Gaussian space* (`InGaussSpace S f`) if it is a.e.
equal to (a representative of) an element of `S`; such functions are closed under finite real linear combinations,
so any finite family of them is jointly centred Gaussian.

* `integral_sq_mul_sq_le`: for `x, a` in the Gaussian space, `E x² a² ≤ 3 E x² E a²` (Isserlis:
  `E x² a² = E x² E a² + 2 (E x a)²`, and Cauchy–Schwarz);
* `integral_sq_mul_normSq_le`: for real `x` and complex `z = a + i b` with `x, a, b` in the Gaussian space,
  `E x² |z|² ≤ 3 E x² E |z|²`;
* `integral_normSq_mul_normSq_le`: for complex `z, w` with real and imaginary parts in the Gaussian space,
  `E |z|² |w|² ≤ 3 E |z|² E |w|²`.

These are the bounds `E Y²|S|² ≤ 3 E Y² E|S|²` and `E|A|²|B|² ≤ 3 E|A|² E|B|²` used in the proof of `lem:quadleak`
of the MLE-jets paper.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (S : Submodule ℝ (Lp ℝ 2 P))

/-- `f` is a.e. equal to an element of the (Gaussian) subspace `S ⊆ L²(P)`. -/
def InGaussSpace (f : Ω → ℝ) : Prop := ∃ F ∈ S, f =ᵐ[P] (F : Ω → ℝ)

namespace InGaussSpace

variable {S}

lemma zero : InGaussSpace S (fun _ => (0 : ℝ)) :=
  ⟨0, S.zero_mem, by filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω h; rw [h]; rfl⟩

lemma congr {f g : Ω → ℝ} (hf : InGaussSpace S f) (hfg : f =ᵐ[P] g) : InGaussSpace S g := by
  obtain ⟨F, hF, h⟩ := hf
  exact ⟨F, hF, hfg.symm.trans h⟩

lemma add {f g : Ω → ℝ} (hf : InGaussSpace S f) (hg : InGaussSpace S g) :
    InGaussSpace S (fun ω => f ω + g ω) := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨G, hG, h'⟩ := hg
  refine ⟨F + G, S.add_mem hF hG, ?_⟩
  filter_upwards [h, h', Lp.coeFn_add F G] with ω h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2]

lemma const_mul {f : Ω → ℝ} (hf : InGaussSpace S f) (c : ℝ) : InGaussSpace S (fun ω => c * f ω) := by
  obtain ⟨F, hF, h⟩ := hf
  refine ⟨c • F, S.smul_mem c hF, ?_⟩
  filter_upwards [h, Lp.coeFn_smul c F] with ω h1 h2
  rw [h2, Pi.smul_apply, h1, smul_eq_mul]

lemma neg {f : Ω → ℝ} (hf : InGaussSpace S f) : InGaussSpace S (fun ω => -f ω) := by
  simpa using hf.const_mul (-1)

lemma sub {f g : Ω → ℝ} (hf : InGaussSpace S f) (hg : InGaussSpace S g) :
    InGaussSpace S (fun ω => f ω - g ω) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, InGaussSpace S (f i)) :
    InGaussSpace S (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (S := S))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end InGaussSpace

variable {S} (hS : ∀ X ∈ S, IsCenteredGaussianL2 X)
include hS

lemma InGaussSpace.integrable_sq {f : Ω → ℝ} (hf : InGaussSpace S f) : Integrable (fun ω => f ω ^ 2) P := by
  obtain ⟨F, _, h⟩ := hf
  have : Integrable (fun ω => (F ω) ^ 2) P := by
    have := L2.integrable_inner (𝕜 := ℝ) F F
    simpa [real_inner_eq_re_inner, sq] using this
  exact this.congr (by filter_upwards [h] with ω h; rw [h])

lemma InGaussSpace.integral_sq {f : Ω → ℝ} {F : Lp ℝ 2 P} (h : f =ᵐ[P] (F : Ω → ℝ)) :
    ∫ ω, f ω ^ 2 ∂P = ‖F‖ ^ 2 := by
  rw [← integral_sq_eq_norm_sq]
  exact integral_congr_ae (by filter_upwards [h] with ω h; rw [h])

lemma InGaussSpace.integrable_sq_mul_sq {f g : Ω → ℝ} (hf : InGaussSpace S f) (hg : InGaussSpace S g) :
    Integrable (fun ω => f ω ^ 2 * g ω ^ 2) P := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨G, hG, h'⟩ := hg
  exact (GaussianLean.integrable_sq_mul_sq S hS hF hG).congr (by filter_upwards [h, h'] with ω h h'; rw [h, h'])

/-- **Product bound** `E x² a² ≤ 3 E x² E a²` for jointly centred Gaussian real `x, a`. -/
theorem integral_sq_mul_sq_le {f g : Ω → ℝ} (hf : InGaussSpace S f) (hg : InGaussSpace S g) :
    ∫ ω, f ω ^ 2 * g ω ^ 2 ∂P ≤ 3 * ((∫ ω, f ω ^ 2 ∂P) * ∫ ω, g ω ^ 2 ∂P) := by
  obtain ⟨F, hF, h⟩ := hf
  obtain ⟨G, hG, h'⟩ := hg
  have e1 : ∫ ω, f ω ^ 2 * g ω ^ 2 ∂P = ∫ ω, (F ω) ^ 2 * (G ω) ^ 2 ∂P :=
    integral_congr_ae (by filter_upwards [h, h'] with ω h h'; rw [h, h'])
  rw [e1, integral_sq_mul_sq S hS hF hG, InGaussSpace.integral_sq hS h, InGaussSpace.integral_sq hS h']
  have := abs_real_inner_le_norm F G
  have h2 : ⟪F, G⟫_ℝ ^ 2 ≤ (‖F‖ * ‖G‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  nlinarith

/-- **Product bound, real × complex**: `E x² |z|² ≤ 3 E x² E |z|²` when `x`, `Re z`, `Im z` are jointly centred
Gaussian. -/
theorem integral_sq_mul_normSq_le {x : Ω → ℝ} {z : Ω → ℂ} (hx : InGaussSpace S x)
    (hre : InGaussSpace S (fun ω => (z ω).re)) (him : InGaussSpace S (fun ω => (z ω).im)) :
    ∫ ω, x ω ^ 2 * ‖z ω‖ ^ 2 ∂P ≤ 3 * ((∫ ω, x ω ^ 2 ∂P) * ∫ ω, ‖z ω‖ ^ 2 ∂P) := by
  have hn : ∀ ω, ‖z ω‖ ^ 2 = (z ω).re ^ 2 + (z ω).im ^ 2 := fun ω => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [hn, mul_add]
  rw [integral_add (hx.integrable_sq_mul_sq hS hre) (hx.integrable_sq_mul_sq hS him),
    integral_add (hre.integrable_sq hS) (him.integrable_sq hS)]
  have h1 := integral_sq_mul_sq_le hS hx hre
  have h2 := integral_sq_mul_sq_le hS hx him
  nlinarith

lemma integrable_sq_mul_normSq {x : Ω → ℝ} {z : Ω → ℂ} (hx : InGaussSpace S x)
    (hre : InGaussSpace S (fun ω => (z ω).re)) (him : InGaussSpace S (fun ω => (z ω).im)) :
    Integrable (fun ω => x ω ^ 2 * ‖z ω‖ ^ 2) P := by
  have hn : (fun ω => x ω ^ 2 * ‖z ω‖ ^ 2) =
      fun ω => x ω ^ 2 * (z ω).re ^ 2 + x ω ^ 2 * (z ω).im ^ 2 := by
    funext ω; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hn]; exact (hx.integrable_sq_mul_sq hS hre).add (hx.integrable_sq_mul_sq hS him)

lemma integrable_normSq {z : Ω → ℂ}
    (hre : InGaussSpace S (fun ω => (z ω).re)) (him : InGaussSpace S (fun ω => (z ω).im)) :
    Integrable (fun ω => ‖z ω‖ ^ 2) P := by
  have hn : (fun ω => ‖z ω‖ ^ 2) = fun ω => (z ω).re ^ 2 + (z ω).im ^ 2 := by
    funext ω; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hn]; exact (hre.integrable_sq hS).add (him.integrable_sq hS)

/-- **Product bound, complex × complex**: `E |z|² |w|² ≤ 3 E |z|² E |w|²` for complex `z, w` whose real and imaginary
parts are jointly centred Gaussian. -/
theorem integral_normSq_mul_normSq_le {z w : Ω → ℂ}
    (hzr : InGaussSpace S (fun ω => (z ω).re)) (hzi : InGaussSpace S (fun ω => (z ω).im))
    (hwr : InGaussSpace S (fun ω => (w ω).re)) (hwi : InGaussSpace S (fun ω => (w ω).im)) :
    ∫ ω, ‖z ω‖ ^ 2 * ‖w ω‖ ^ 2 ∂P ≤ 3 * ((∫ ω, ‖z ω‖ ^ 2 ∂P) * ∫ ω, ‖w ω‖ ^ 2 ∂P) := by
  have hn : ∀ ω, ‖z ω‖ ^ 2 = (z ω).re ^ 2 + (z ω).im ^ 2 := fun ω => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [hn, add_mul]
  rw [integral_add (integrable_sq_mul_normSq hS hzr hwr hwi) (integrable_sq_mul_normSq hS hzi hwr hwi),
    integral_add (hzr.integrable_sq hS) (hzi.integrable_sq hS)]
  have h1 := integral_sq_mul_normSq_le hS hzr hwr hwi
  have h2 := integral_sq_mul_normSq_le hS hzi hwr hwi
  nlinarith

end GaussianLean
