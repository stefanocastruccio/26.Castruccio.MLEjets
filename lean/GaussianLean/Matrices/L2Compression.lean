import Mathlib
import AsymptoticStats.ContiguityEigen
import AsymptoticStats.MatrixExpansions

/-!
# Compressions of multiplication operators to a finite orthonormal family in `L²(ν)`

The infinite-dimensional form of the finite whitened representation `Φᵀdiag(g)Φ`: for an orthonormal family
`φ₁,…,φ_k` in `L²(X,ν)` (the whitened design, `V ≅ ℝ^k` inside `L²(C_h)`) and a bounded symbol `g`, the compression
`ΠGΠ|_V` is the `k × k` matrix `l2Mat ν φ g = (∫ g φᵢ φₗ dν)ᵢₗ`, and the spectral weight of the design is the
**Christoffel–Darboux kernel on the diagonal** `chrW φ = ∑ᵢ φᵢ² = Π(ω,ω)` (the paper's `μ = Π(ω,ω)dω`).

Main results (all for `‖g‖_∞ ≤ B` a.e.):
* `quad_l2Mat`: `cᵀ(l2Mat g)c = ∫ g (∑ cᵢφᵢ)²`; `integral_lin_sq`: `∫(∑ cᵢφᵢ)² = |c|²`;
* `trace_l2Mat`: `tr(l2Mat g) = ∫ g Π(ω,ω)`;
* `sum_sq_l2Mat_le`, `trace_sq_l2Mat_le` (Bessel): `tr((ΠGΠ)²) = ∑ᵢₗ(∫gφᵢφₗ)² ≤ ∫ g²Π(ω,ω) = ‖GΠ‖²_HS`;
* `eigen_l2Mat_of_range`: `c ≤ 1 + g ≤ C` a.e. ⇒ the eigenvalues of `I + l2Mat g` lie in `[c,C]`;
* `norm_l2Mat_le`: `‖l2Mat g‖_op ≤ B`;
* `chrW_le_of_unit` (pointwise, the Christoffel function): `Π(ω,ω) = sup_{|c|≤1}(∑cᵢφᵢ(ω))²`, so any bound `κ` on
  the values at `ω` of unit-norm elements of `V` bounds `Π(ω,ω)`. This is the exact form of the Christoffel bound
  `μ ≤ κ dω` with no discretisation (no sampling inequality is needed).
-/

namespace GaussianLean.L2Compression

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator ENNReal

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {k : ℕ}

/-- `φ₁,…,φ_k` is an orthonormal family in `L²(ν)`. -/
structure L2Ortho (ν : Measure X) (φ : Fin k → X → ℝ) : Prop where
  memLp : ∀ i, MemLp (φ i) 2 ν
  orth : ∀ i l, ∫ x, φ i x * φ l x ∂ν = if i = l then 1 else 0

/-- `g` is an a.e. bounded (by `B`), a.e. strongly measurable symbol. -/
structure BddSymb (ν : Measure X) (g : X → ℝ) (B : ℝ) : Prop where
  meas : AEStronglyMeasurable g ν
  bound : ∀ᵐ x ∂ν, |g x| ≤ B

/-- The compression `ΠGΠ|_V` in the coordinates `φ`: `(∫ g φᵢ φₗ dν)ᵢₗ`. -/
noncomputable def l2Mat (ν : Measure X) (φ : Fin k → X → ℝ) (g : X → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i l => ∫ x, g x * (φ i x * φ l x) ∂ν

/-- The Christoffel–Darboux kernel on the diagonal, `Π(ω,ω) = ∑ᵢ φᵢ(ω)²`. -/
def chrW (φ : Fin k → X → ℝ) : X → ℝ := fun x => ∑ i, φ i x ^ 2

/-- The element `∑ᵢ cᵢφᵢ` of `V`. -/
def lin (φ : Fin k → X → ℝ) (c : Fin k → ℝ) : X → ℝ := fun x => ∑ i, c i * φ i x

lemma chrW_nonneg (φ : Fin k → X → ℝ) (x : X) : 0 ≤ chrW φ x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma l2Mat_transpose (φ : Fin k → X → ℝ) (g : X → ℝ) : (l2Mat ν φ g)ᵀ = l2Mat ν φ g := by
  ext i l; simp only [transpose_apply, l2Mat, of_apply]; congr 1; ext x; ring

lemma l2Mat_isHermitian (φ : Fin k → X → ℝ) (g : X → ℝ) : (l2Mat ν φ g).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, l2Mat_transpose]

section Ortho

variable {φ : Fin k → X → ℝ} (hφ : L2Ortho ν φ)
include hφ

lemma memLp_lin (c : Fin k → ℝ) : MemLp (lin φ c) 2 ν := by
  have := memLp_finsetSum' Finset.univ fun i _ => (hφ.memLp i).const_mul (c i)
  convert this using 1; ext x; simp [lin]

lemma BddSymb.memLp_top {g : X → ℝ} {B : ℝ} (hg : BddSymb ν g B) : MemLp g ∞ ν :=
  memLp_top_of_bound hg.meas B (hg.bound.mono fun x hx => by rwa [Real.norm_eq_abs])

/-- `∫ f·(∑ₗ cₗφₗ) = ∑ₗ cₗ ∫ fφₗ` for `f ∈ L²`. -/
lemma integral_mul_lin {f : X → ℝ} (hf : MemLp f 2 ν) (c : Fin k → ℝ) :
    ∫ x, f x * lin φ c x ∂ν = ∑ l, c l * ∫ x, f x * φ l x ∂ν := by
  have hi : ∀ l, Integrable (fun x => f x * φ l x) ν := fun l => hf.integrable_mul (hφ.memLp l)
  have e : (fun x => f x * lin φ c x) = fun x => ∑ l, c l * (f x * φ l x) := by
    ext x; simp only [lin, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [e, integral_finsetSum _ fun l _ => (hi l).const_mul (c l)]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

/-- `∫ φₗ·(∑ cᵢφᵢ) = c_l`. -/
lemma integral_basis_mul_lin (c : Fin k → ℝ) (l : Fin k) : ∫ x, φ l x * lin φ c x ∂ν = c l := by
  rw [integral_mul_lin hφ (hφ.memLp l)]
  simp_rw [hφ.orth l]
  simp [Finset.sum_ite_eq]

/-- **Parseval on `V`**: `∫(∑ cᵢφᵢ)² = |c|²`. -/
lemma integral_lin_sq (c : Fin k → ℝ) : ∫ x, lin φ c x ^ 2 ∂ν = ∑ i, c i ^ 2 := by
  have e : (fun x => lin φ c x ^ 2) = fun x => lin φ c x * lin φ c x := by ext x; ring
  rw [e, integral_mul_lin hφ (memLp_lin hφ c)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e2 : ∫ x, lin φ c x * φ l x ∂ν = ∫ x, φ l x * lin φ c x ∂ν := by congr 1; ext x; ring
  rw [e2, integral_basis_mul_lin hφ, sq]

/-- **Bessel's inequality**: `∑ₗ (∫ fφₗ)² ≤ ∫ f²` for `f ∈ L²`. -/
lemma bessel {f : X → ℝ} (hf : MemLp f 2 ν) : ∑ l, (∫ x, f x * φ l x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  set c : Fin k → ℝ := fun l => ∫ x, f x * φ l x ∂ν
  have hL := memLp_lin hφ c
  have h0 : 0 ≤ ∫ x, (f x - lin φ c x) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have e : (fun x => (f x - lin φ c x) ^ 2) =
      fun x => (f x ^ 2 - 2 * (f x * lin φ c x)) + lin φ c x ^ 2 := by ext x; ring
  have i1 : Integrable (fun x => f x ^ 2) ν := hf.integrable_sq
  have i2 : Integrable (fun x => f x * lin φ c x) ν := hf.integrable_mul hL
  have i3 : Integrable (fun x => lin φ c x ^ 2) ν := hL.integrable_sq
  have i12 : Integrable (fun x => f x ^ 2 - 2 * (f x * lin φ c x)) ν := i1.sub (i2.const_mul 2)
  rw [e, integral_add i12 i3, integral_sub i1 (i2.const_mul 2), integral_const_mul,
    integral_mul_lin hφ hf, integral_lin_sq hφ] at h0
  have : ∑ l, c l * c l = ∑ l, c l ^ 2 := Finset.sum_congr rfl fun l _ => (sq _).symm
  rw [this] at h0
  linarith

variable {g : X → ℝ} {B : ℝ} (hg : BddSymb ν g B)
include hg

lemma memLp_symb_mul {f : X → ℝ} (hf : MemLp f 2 ν) : MemLp (fun x => g x * f x) 2 ν :=
  MemLp.mul (r := 2) (hg.memLp_top hφ) hf

lemma l2Mat_apply_eq (i l : Fin k) : l2Mat ν φ g i l = ∫ x, (g x * φ i x) * φ l x ∂ν := by
  simp only [l2Mat, of_apply]; congr 1; ext x; ring

/-- **Quadratic form**: `cᵀ(ΠGΠ)c = ∫ g(∑ cᵢφᵢ)²`. -/
lemma quad_l2Mat (c : Fin k → ℝ) : c ⬝ᵥ (l2Mat ν φ g *ᵥ c) = ∫ x, g x * lin φ c x ^ 2 ∂ν := by
  have hgL := memLp_symb_mul hφ hg (memLp_lin hφ c)
  have e : (fun x => g x * lin φ c x ^ 2) = fun x => (g x * lin φ c x) * lin φ c x := by ext x; ring
  rw [e, integral_mul_lin hφ hgL, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec, dotProduct]
  have e2 : ∫ x, g x * lin φ c x * φ i x ∂ν = ∫ x, (g x * φ i x) * lin φ c x ∂ν := by congr 1; ext x; ring
  rw [e2, integral_mul_lin hφ (memLp_symb_mul hφ hg (hφ.memLp i)), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [l2Mat_apply_eq hφ hg]; ring

/-- **Trace**: `tr(ΠGΠ) = ∫ g Π(ω,ω)`. -/
lemma trace_l2Mat : (l2Mat ν φ g).trace = ∫ x, g x * chrW φ x ∂ν := by
  have hi : ∀ i, Integrable (fun x => g x * (φ i x * φ i x)) ν := fun i => by
    have := (memLp_symb_mul hφ hg (hφ.memLp i)).integrable_mul (hφ.memLp i)
    exact this.congr (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have e : (fun x => g x * chrW φ x) = fun x => ∑ i, g x * (φ i x * φ i x) := by
    ext x; simp only [chrW, Finset.mul_sum, sq]
  rw [e, integral_finsetSum _ fun i _ => hi i]
  simp [trace, l2Mat]

/-- **Bessel for the compression**: `∑ᵢₗ (∫ gφᵢφₗ)² ≤ ∫ g²Π(ω,ω)` (`‖ΠGΠ‖²_HS ≤ ‖GΠ‖²_HS`). -/
lemma sum_sq_l2Mat_le : ∑ i, ∑ l, l2Mat ν φ g i l ^ 2 ≤ ∫ x, g x ^ 2 * chrW φ x ∂ν := by
  have hrow : ∀ i, ∑ l, l2Mat ν φ g i l ^ 2 ≤ ∫ x, (g x * φ i x) ^ 2 ∂ν := fun i => by
    simp_rw [l2Mat_apply_eq hφ hg]
    exact bessel hφ (memLp_symb_mul hφ hg (hφ.memLp i))
  have hi : ∀ i, Integrable (fun x => (g x * φ i x) ^ 2) ν := fun i =>
    (memLp_symb_mul hφ hg (hφ.memLp i)).integrable_sq
  have e : (fun x => g x ^ 2 * chrW φ x) = fun x => ∑ i, (g x * φ i x) ^ 2 := by
    ext x; simp only [chrW, Finset.mul_sum, mul_pow]
  rw [e, integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_le_sum fun i _ => hrow i

/-- `tr((ΠGΠ)²) ≤ ∫ g²Π(ω,ω)`. -/
lemma trace_sq_l2Mat_le : (l2Mat ν φ g * l2Mat ν φ g).trace ≤ ∫ x, g x ^ 2 * chrW φ x ∂ν := by
  refine le_trans (le_of_eq ?_) (sum_sq_l2Mat_le hφ hg)
  simp only [trace, diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := congrFun (congrFun (l2Mat_transpose (ν := ν) φ g) l) i
  rw [transpose_apply] at this
  rw [this, sq]

/-- **(F1), bounded case**: `c ≤ 1 + g ≤ C` a.e. ⇒ every eigenvalue of `I + ΠGΠ` lies in `[c,C]`. -/
theorem eigen_l2Mat_of_range {c C : ℝ} (hr : ∀ᵐ x ∂ν, c ≤ 1 + g x ∧ 1 + g x ≤ C) (i : Fin k) :
    c ≤ 1 + (l2Mat_isHermitian (ν := ν) φ g).eigenvalues i ∧
      1 + (l2Mat_isHermitian (ν := ν) φ g).eigenvalues i ≤ C := by
  refine AsymptoticStats.eigenvalues_one_add_mem_of_quad _ (fun v => ?_) i
  have hL := memLp_lin hφ v
  have hgL : Integrable (fun x => g x * lin φ v x ^ 2) ν :=
    ((memLp_symb_mul hφ hg hL).integrable_mul hL).congr
      (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have hvv : v ⬝ᵥ v = ∫ x, lin φ v x ^ 2 ∂ν := by
    rw [integral_lin_sq hφ]; simp [dotProduct, sq]
  have hq : v ⬝ᵥ ((1 + l2Mat ν φ g) *ᵥ v) = ∫ x, (1 + g x) * lin φ v x ^ 2 ∂ν := by
    rw [add_mulVec, one_mulVec, dotProduct_add, quad_l2Mat hφ hg, hvv, ← integral_add hL.integrable_sq hgL]
    congr 1; ext x; ring
  rw [hq, hvv, ← integral_const_mul, ← integral_const_mul]
  have hi1 : Integrable (fun x => (1 + g x) * lin φ v x ^ 2) ν :=
    (hL.integrable_sq.add hgL).congr (Filter.Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  exact ⟨integral_mono_ae (hL.integrable_sq.const_mul c) hi1
      (hr.mono fun x hx => mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)),
    integral_mono_ae hi1 (hL.integrable_sq.const_mul C)
      (hr.mono fun x hx => mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _))⟩

/-- **`‖ΠGΠ‖_op ≤ ‖g‖_∞`**. -/
theorem norm_l2Mat_le (hB : 0 ≤ B) : ‖l2Mat ν φ g‖ ≤ B := by
  have hE := l2Mat_isHermitian (ν := ν) φ g
  have hr : ∀ᵐ x ∂ν, 1 - B ≤ 1 + g x ∧ 1 + g x ≤ 1 + B :=
    hg.bound.mono fun x hx => by constructor <;> linarith [abs_le.1 hx]
  rw [← AsymptoticStats.specFun_id hE, AsymptoticStats.norm_specFun]
  refine (pi_norm_le_iff_of_nonneg hB).2 fun i => ?_
  obtain ⟨h1, h2⟩ := eigen_l2Mat_of_range hφ hg hr i
  rw [Real.norm_eq_abs, id, abs_le]; constructor <;> linarith

end Ortho

/-! ### The Christoffel function (pointwise) -/

/-- Cauchy–Schwarz: `(∑ cᵢφᵢ(ω))² ≤ |c|²Π(ω,ω)`. -/
lemma lin_sq_le (φ : Fin k → X → ℝ) (c : Fin k → ℝ) (x : X) :
    lin φ c x ^ 2 ≤ (∑ i, c i ^ 2) * chrW φ x := by
  simpa [lin, chrW] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c fun i => φ i x

/-- **The Christoffel bound without discretisation**: if every unit-norm element `∑ cᵢφᵢ` of `V` satisfies
`(∑ cᵢφᵢ(ω))² ≤ κ`, then `Π(ω,ω) ≤ κ` (test with `c = φ(ω)/Π(ω,ω)^{1/2}`). -/
theorem chrW_le_of_unit (φ : Fin k → X → ℝ) (x : X) {κ : ℝ}
    (h : ∀ c : Fin k → ℝ, ∑ i, c i ^ 2 ≤ 1 → lin φ c x ^ 2 ≤ κ) : chrW φ x ≤ κ := by
  set s := chrW φ x
  have hs0 : 0 ≤ s := chrW_nonneg φ x
  rcases hs0.eq_or_lt with h0 | hpos
  · rw [← h0]; simpa [lin] using h 0 (by simp)
  set c : Fin k → ℝ := fun i => φ i x / Real.sqrt s
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  have hsq0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hpos
  have hc : ∑ i, c i ^ 2 = 1 := by
    simp only [c, div_pow, hsq, ← Finset.sum_div]; exact div_self hpos.ne'
  have hl : lin φ c x = Real.sqrt s := by
    simp only [lin, c, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_eq_iff hsq0.ne', ← sq, hsq]; simp [s, chrW, sq]
  have := h c hc.le
  rwa [hl, hsq] at this

end GaussianLean.L2Compression
