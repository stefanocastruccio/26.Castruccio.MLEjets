import GaussianLean.Matrices.L2CompressionLin

/-!
# Compressions of unbounded symbols: the operator-norm bound by splitting

`L2Compression` bounds `‖ΠGΠ‖_op ≤ ‖g‖_∞` for bounded symbols. Log-type scores (the smoothness score
`log(a + |ω|²)` of a Matérn family) are unbounded, and the restricted-norm condition (F2) is then obtained by
splitting `|g| ≤ δ + h`, a bounded part and a part `h ≥ 0` integrable against the Christoffel weight:

* `abs_mul_le_chrW`: `|φᵢφₗ| ≤ Π(ω,ω)`;
* `quad_l2Mat_of_integrable`: `cᵀ(ΠGΠ)c = ∫ g(∑cᵢφᵢ)²` when only `|g|Π ∈ L¹`;
* `norm_le_of_quad`: a symmetric matrix with `|cᵀAc| ≤ B|c|²` has `‖A‖_op ≤ B`;
* `norm_l2Mat_le_split`: `|g| ≤ δ + h` with `h ≥ 0`, `hΠ ∈ L¹` gives `‖ΠGΠ‖_op ≤ δ + ∫hΠ`;
* square-integrable symbols (`g²Π ∈ L¹`, no bound): `integrable_abs_mul_chrW_of_sq`, `memLp_symb_mul_basis_of_sq`,
  `sum_sq_l2Mat_le_of_sq`, `trace_sq_l2Mat_le_of_sq` (Bessel), `l2Mat_sub_lincomb_of_int` (linearity).
-/

namespace GaussianLean.L2Compression

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator ENNReal

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {k : ℕ}

/-- `|φᵢ(ω)φₗ(ω)| ≤ Π(ω,ω)`. -/
lemma abs_mul_le_chrW (φ : Fin k → X → ℝ) (i l : Fin k) (x : X) : |φ i x * φ l x| ≤ chrW φ x := by
  have hi : φ i x ^ 2 ≤ chrW φ x :=
    Finset.single_le_sum (f := fun j => φ j x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hl : φ l x ^ 2 ≤ chrW φ x :=
    Finset.single_le_sum (f := fun j => φ j x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  rw [abs_mul]
  nlinarith [sq_nonneg (|φ i x| - |φ l x|), sq_abs (φ i x), sq_abs (φ l x)]

/-- A *linear* `‖·‖`-free bound for `(∑ cᵢφᵢ)²`, in the form used below. -/
lemma lin_sq_le' (φ : Fin k → X → ℝ) (c : Fin k → ℝ) (x : X) :
    lin φ c x ^ 2 ≤ (c ⬝ᵥ c) * chrW φ x := by
  have := lin_sq_le φ c x
  simpa [dotProduct, sq] using this

section Ortho

variable {φ : Fin k → X → ℝ} (hφ : L2Ortho ν φ)
include hφ

lemma aestronglyMeasurable_lin (c : Fin k → ℝ) : AEStronglyMeasurable (lin φ c) ν :=
  (memLp_lin hφ c).aestronglyMeasurable

variable {g : X → ℝ} (hgm : AEStronglyMeasurable g ν) (hgi : Integrable (fun x => |g x| * chrW φ x) ν)
include hgm hgi

lemma integrable_symb_mul_basis (i l : Fin k) : Integrable (fun x => g x * (φ i x * φ l x)) ν := by
  refine hgi.mono' (hgm.mul ((hφ.memLp i).aestronglyMeasurable.mul (hφ.memLp l).aestronglyMeasurable))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_mul_le_chrW φ i l x) (abs_nonneg _)

lemma integrable_symb_mul_lin_sq (c : Fin k → ℝ) : Integrable (fun x => g x * lin φ c x ^ 2) ν := by
  refine (hgi.const_mul (c ⬝ᵥ c)).mono' (hgm.mul ((aestronglyMeasurable_lin hφ c).pow 2))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (lin φ c x))]
  calc |g x| * lin φ c x ^ 2 ≤ |g x| * ((c ⬝ᵥ c) * chrW φ x) :=
        mul_le_mul_of_nonneg_left (lin_sq_le' φ c x) (abs_nonneg _)
    _ = (c ⬝ᵥ c) * (|g x| * chrW φ x) := by ring

/-- **Quadratic form, integrable symbol**: `cᵀ(ΠGΠ)c = ∫ g(∑ cᵢφᵢ)²` when `|g|Π ∈ L¹`. -/
lemma quad_l2Mat_of_integrable (c : Fin k → ℝ) :
    c ⬝ᵥ (l2Mat ν φ g *ᵥ c) = ∫ x, g x * lin φ c x ^ 2 ∂ν := by
  have hi := integrable_symb_mul_basis hφ hgm hgi
  have e : (fun x => g x * lin φ c x ^ 2) =
      fun x => ∑ i, ∑ l, c i * c l * (g x * (φ i x * φ l x)) := by
    funext x
    simp only [lin]
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => (hi i l).const_mul _]
  simp only [dotProduct, mulVec, l2Mat, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun l _ => (hi i l).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]; ring

end Ortho

/-- **Operator norm from the quadratic form**: a symmetric `A` with `|cᵀAc| ≤ B cᵀc` for every `c` has
`‖A‖_op ≤ B`. -/
theorem norm_le_of_quad {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : Fin k → ℝ, |c ⬝ᵥ (A *ᵥ c)| ≤ B * (c ⬝ᵥ c)) : ‖A‖ ≤ B := by
  rw [← AsymptoticStats.specFun_id hA, AsymptoticStats.norm_specFun]
  refine (pi_norm_le_iff_of_nonneg hB).2 fun i => ?_
  have hq : ∀ c : Fin k → ℝ, (1 - B) * (c ⬝ᵥ c) ≤ c ⬝ᵥ ((1 + A) *ᵥ c) ∧
      c ⬝ᵥ ((1 + A) *ᵥ c) ≤ (1 + B) * (c ⬝ᵥ c) := fun c => by
    rw [add_mulVec, one_mulVec, dotProduct_add]
    have := abs_le.1 (h c)
    constructor <;> nlinarith
  obtain ⟨h1, h2⟩ := AsymptoticStats.eigenvalues_one_add_mem_of_quad hA hq i
  rw [Real.norm_eq_abs, id, abs_le]; constructor <;> linarith

/-- **`‖ΠGΠ‖_op` by splitting an unbounded symbol**: if `|g| ≤ δ + h` pointwise with `δ ≥ 0`, `h ≥ 0` measurable
and `hΠ ∈ L¹`, then `‖ΠGΠ‖_op ≤ δ + ∫ hΠ`. -/
theorem norm_l2Mat_le_split {φ : Fin k → X → ℝ} (hφ : L2Ortho ν φ) {g h : X → ℝ}
    (hgm : AEStronglyMeasurable g ν) (hhm : AEStronglyMeasurable h ν) (hh0 : ∀ x, 0 ≤ h x)
    (hhi : Integrable (fun x => h x * chrW φ x) ν) {δ : ℝ} (hδ : 0 ≤ δ) (hgh : ∀ x, |g x| ≤ δ + h x) :
    ‖l2Mat ν φ g‖ ≤ δ + ∫ x, h x * chrW φ x ∂ν := by
  have hC := integrable_chrW hφ
  have hgi : Integrable (fun x => |g x| * chrW φ x) ν := by
    refine ((hC.const_mul δ).add hhi).mono' (hgm.norm.mul hC.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (chrW_nonneg _ x))]
    have := mul_le_mul_of_nonneg_right (hgh x) (chrW_nonneg φ x)
    simp only [Pi.add_apply]; linarith
  have hI0 : 0 ≤ ∫ x, h x * chrW φ x ∂ν := integral_nonneg fun x => mul_nonneg (hh0 x) (chrW_nonneg _ x)
  refine norm_le_of_quad (l2Mat_isHermitian φ g) (by positivity) fun c => ?_
  rw [quad_l2Mat_of_integrable hφ hgm hgi]
  have hL := memLp_lin hφ c
  have hcc : ∫ x, lin φ c x ^ 2 ∂ν = c ⬝ᵥ c := by
    rw [integral_lin_sq hφ]; simp [dotProduct, sq]
  have hhL : Integrable (fun x => h x * lin φ c x ^ 2) ν := by
    have := integrable_symb_mul_lin_sq hφ hhm
      (hhi.congr (Filter.Eventually.of_forall fun x => by simp [abs_of_nonneg (hh0 x)])) c
    exact this
  calc |∫ x, g x * lin φ c x ^ 2 ∂ν| ≤ ∫ x, |g x * lin φ c x ^ 2| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ x, (δ * lin φ c x ^ 2 + h x * lin φ c x ^ 2) ∂ν := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
          ((hL.integrable_sq.const_mul δ).add hhL) (Filter.Eventually.of_forall fun x => ?_)
        show |g x * lin φ c x ^ 2| ≤ δ * lin φ c x ^ 2 + h x * lin φ c x ^ 2
        rw [abs_mul, abs_of_nonneg (sq_nonneg (lin φ c x))]
        have := mul_le_mul_of_nonneg_right (hgh x) (sq_nonneg (lin φ c x))
        linarith
    _ = δ * (c ⬝ᵥ c) + ∫ x, h x * lin φ c x ^ 2 ∂ν := by
        rw [integral_add (hL.integrable_sq.const_mul δ) hhL, integral_const_mul, hcc]
    _ ≤ δ * (c ⬝ᵥ c) + ∫ x, (c ⬝ᵥ c) * (h x * chrW φ x) ∂ν := by
        refine add_le_add le_rfl (integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x => mul_nonneg (hh0 x) (sq_nonneg _))
          (hhi.const_mul _) (Filter.Eventually.of_forall fun x => ?_))
        have := mul_le_mul_of_nonneg_left (lin_sq_le' φ c x) (hh0 x)
        simp only; linarith
    _ = (δ + ∫ x, h x * chrW φ x ∂ν) * (c ⬝ᵥ c) := by rw [integral_const_mul]; ring

/-! ### Square-integrable symbols -/

section Sq

variable {φ : Fin k → X → ℝ} (hφ : L2Ortho ν φ) {g : X → ℝ} (hgm : AEStronglyMeasurable g ν)
include hφ hgm

/-- `g²Π ∈ L¹` gives `|g|Π ∈ L¹` (`|g| ≤ g² + 1`, `Π ∈ L¹`). -/
lemma integrable_abs_mul_chrW_of_sq (hg2 : Integrable (fun x => g x ^ 2 * chrW φ x) ν) :
    Integrable (fun x => |g x| * chrW φ x) ν := by
  refine (hg2.add (integrable_chrW hφ)).mono' (hgm.norm.mul (integrable_chrW hφ).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  have hc := chrW_nonneg φ x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hc)]
  have : |g x| ≤ g x ^ 2 + 1 := by nlinarith [sq_abs (g x), sq_nonneg (|g x| - 1)]
  have := mul_le_mul_of_nonneg_right this hc
  simp only [Pi.add_apply]; linarith

/-- `g²Π ∈ L¹` gives `gφᵢ ∈ L²`. -/
lemma memLp_symb_mul_basis_of_sq (hg2 : Integrable (fun x => g x ^ 2 * chrW φ x) ν) (i : Fin k) :
    MemLp (fun x => g x * φ i x) 2 ν := by
  refine (memLp_two_iff_integrable_sq (hgm.mul (hφ.memLp i).aestronglyMeasurable)).2 ?_
  refine hg2.mono' ((hgm.mul (hφ.memLp i).aestronglyMeasurable).pow 2) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  show (g x * φ i x) ^ 2 ≤ g x ^ 2 * chrW φ x
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => φ j x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _)

/-- **Bessel for a square-integrable symbol**: `∑ᵢₗ(∫gφᵢφₗ)² ≤ ∫g²Π` (no boundedness). -/
lemma sum_sq_l2Mat_le_of_sq (hg2 : Integrable (fun x => g x ^ 2 * chrW φ x) ν) :
    ∑ i, ∑ l, l2Mat ν φ g i l ^ 2 ≤ ∫ x, g x ^ 2 * chrW φ x ∂ν := by
  have hm := memLp_symb_mul_basis_of_sq hφ hgm hg2
  have hrow : ∀ i, ∑ l, l2Mat ν φ g i l ^ 2 ≤ ∫ x, (g x * φ i x) ^ 2 ∂ν := fun i => by
    have e : ∀ l, l2Mat ν φ g i l = ∫ x, (g x * φ i x) * φ l x ∂ν := fun l => by
      simp only [l2Mat, of_apply]; congr 1; ext x; ring
    simp_rw [e]
    exact bessel hφ (hm i)
  have hi : ∀ i, Integrable (fun x => (g x * φ i x) ^ 2) ν := fun i => (hm i).integrable_sq
  have e : (fun x => g x ^ 2 * chrW φ x) = fun x => ∑ i, (g x * φ i x) ^ 2 := by
    ext x; simp only [chrW, Finset.mul_sum, mul_pow]
  rw [e, integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_le_sum fun i _ => hrow i

/-- `tr((ΠGΠ)²) ≤ ∫ g²Π` for a square-integrable symbol. -/
lemma trace_sq_l2Mat_le_of_sq (hg2 : Integrable (fun x => g x ^ 2 * chrW φ x) ν) :
    (l2Mat ν φ g * l2Mat ν φ g).trace ≤ ∫ x, g x ^ 2 * chrW φ x ∂ν := by
  refine le_trans (le_of_eq ?_) (sum_sq_l2Mat_le_of_sq hφ hgm hg2)
  simp only [trace, diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := congrFun (congrFun (l2Mat_transpose (ν := ν) φ g) l) i
  rw [transpose_apply] at this
  rw [this, sq]

end Sq

/-- **Linearity, integrable symbols**: `l2Mat (g - ∑ₐ cₐhₐ) = l2Mat g - ∑ₐ cₐ • l2Mat hₐ` when `|g|Π`, `|hₐ|Π ∈ L¹`. -/
lemma l2Mat_sub_lincomb_of_int {φ : Fin k → X → ℝ} (hφ : L2Ortho ν φ) {g : X → ℝ}
    (hgm : AEStronglyMeasurable g ν) (hgi : Integrable (fun x => |g x| * chrW φ x) ν) {q : ℕ} (c : Fin q → ℝ)
    (h : Fin q → X → ℝ) (hhm : ∀ a, AEStronglyMeasurable (h a) ν)
    (hhi : ∀ a, Integrable (fun x => |h a x| * chrW φ x) ν) :
    l2Mat ν φ (fun x => g x - ∑ a, c a * h a x) = l2Mat ν φ g - ∑ a, c a • l2Mat ν φ (h a) := by
  ext i l
  rw [Matrix.sub_apply, Matrix.sum_apply]
  simp only [l2Mat, smul_apply, of_apply, smul_eq_mul]
  have e : (fun x => (g x - ∑ a, c a * h a x) * (φ i x * φ l x)) =
      fun x => g x * (φ i x * φ l x) - ∑ a, c a * (h a x * (φ i x * φ l x)) := by
    ext x; rw [sub_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun a _ => by ring
  have hg := integrable_symb_mul_basis hφ hgm hgi i l
  have hh := fun a => integrable_symb_mul_basis hφ (hhm a) (hhi a) i l
  rw [e, integral_sub hg (integrable_finsetSum _ fun a _ => (hh a).const_mul (c a)),
    integral_finsetSum _ fun a _ => (hh a).const_mul (c a)]
  simp_rw [integral_const_mul]
  simp [Matrix.smul_apply]

end GaussianLean.L2Compression
