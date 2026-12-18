import GaussianLean.Traces.HSTestVectors
import GaussianLean.Elementary.WeightedSquares
import GaussianLean.Matrices.QuadFormBounds

/-!
# Signal directions of the identifiability lemma (`lem:kl-main`(b)) and its integral form (`cor:kl-int`), matrix form

**Setting (finite-rank form).** As in `L1FiniteKL.lean`: `𝓗 = 𝓗₁ ⊕ 𝓗₂` is `ℝ^α ⊕ ℝ^β` (field block `α`, noise block `β`),
`Π` the orthogonal projection onto `V`, `R_p = r_p ⊕ r_n I` with `r_p = c_p I + g_p` (`g_p` symmetric on the field block; a
multiplication operator is the special case of a diagonal `g_p`), and `E_p = Π R_p Π`, so `tr(E_p²) = tr((Π R_p Π)²)`. The test
vectors are `U_k = (r_k^{1/2} u_k, w_k) ∈ V` (`testVec`), with the structure of `lem:tv-generic`: `u_k` unit, `U_k` unit,
`r_k ∈ (0,1]`, `|∑ c_k r_k^{-1/2} w_k| ≤ ε_W |c|`. Every quantity is a finite sum of inner products of these vectors with
compressions of `R_p`, so the finite-dimensional statement is the paper's statement for the finite-rank operators involved.

* `hadamard_of_op`, `hadamard_of_rowsum`: the two Gram bounds of `lem:lower` (`g ≥ ‖G_U‖_op` or
  `g ≥ max_k ∑_l ⟨U_k,U_l⟩²`) each give the Hadamard-square bound used by `trace_proj_test_ge`.
* `tv_generic_a`: `lem:tv-generic`(a), both claims (`r_k ≥ (1+ε_W²)⁻¹`, `1 - r_k ≤ ε_W²`, and
  `‖G_U‖_op ≤ (‖G̃‖_op^{1/2} + ε_U + ε_W)²`, with the operator norms in their quadratic-form meaning).
* `kl_main_b`: `lem:kl-main`(b), class 1.
* `cor_kl_int`: `cor:kl-int`, from `kl_main_b`, `tv_generic_a` and the two lattice/Fourier estimates (b), (c) of
  `lem:tv-sum` as hypotheses (`TvSumBC`).

The general sections (vector facts, `lem:lower` for any index types, Hadamard-square Gram bounds, `trace_compress_sq`) are
in `GaussianLean.Traces.HSTestVectors` (same names).
-/

namespace GaussianLean.R1

open Matrix

set_option linter.unusedSectionVars false

/-! ## Test vectors `U_k = (r_k^{1/2} u_k, w_k)` -/

section Test

variable {α β K : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype K]

/-- The test vector `(r^{1/2} u, w) ∈ ℝ^α ⊕ ℝ^β`. -/
noncomputable def testVec (r : ℝ) (u : α → ℝ) (w : β → ℝ) : α ⊕ β → ℝ := Sum.elim (Real.sqrt r • u) w

lemma testVec_dot (r : ℝ) (hr : 0 ≤ r) (u : α → ℝ) (w : β → ℝ) :
    testVec r u w ⬝ᵥ testVec r u w = r * (u ⬝ᵥ u) + w ⬝ᵥ w := by
  simp only [testVec, sumElim_dotProduct_sumElim, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Real.mul_self_sqrt hr]

/-- `⟨(rp ⊕ rn I) U, U⟩ = r ⟨rp u, u⟩ + rn |w|²`. -/
lemma testVec_quad (r : ℝ) (hr : 0 ≤ r) (u : α → ℝ) (w : β → ℝ) (rp : Matrix α α ℝ) (rn : ℝ) :
    testVec r u w ⬝ᵥ (fromBlocks rp 0 0 (rn • (1 : Matrix β β ℝ)) *ᵥ testVec r u w) =
      r * (u ⬝ᵥ (rp *ᵥ u)) + rn * (w ⬝ᵥ w) := by
  rw [fromBlocks_mulVec]
  have h1 : testVec r u w ∘ Sum.inl = Real.sqrt r • u := rfl
  have h2 : testVec r u w ∘ Sum.inr = w := rfl
  rw [h1, h2]
  simp only [zero_mulVec, add_zero, zero_add, testVec, sumElim_dotProduct_sumElim, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_mulVec, one_mulVec, smul_zero]
  rw [← mul_assoc, Real.mul_self_sqrt hr]

/-- `∑_k c_k U_k = (∑_k c_k r_k^{1/2} u_k, ∑_k c_k w_k)`. -/
lemma sum_testVec (r : K → ℝ) (u : K → α → ℝ) (w : K → β → ℝ) (c : K → ℝ) :
    ∑ k, c k • testVec (r k) (u k) (w k) =
      Sum.elim (∑ k, (c k * Real.sqrt (r k)) • u k) (∑ k, c k • w k) := by
  funext i
  rcases i with i | i
  · simp [testVec, Finset.sum_apply, mul_assoc]
  · simp [testVec, Finset.sum_apply]

/-- **`lem:tv-generic`(a), first claim.** Under the structure hypothesis (`U_k = (r_k^{1/2}u_k, w_k)` unit, `u_k` unit,
`|∑ c_k r_k^{-1/2} w_k| ≤ ε_W|c|`), `r_k ≥ (1 + ε_W²)⁻¹` and `1 - r_k ≤ ε_W²`. -/
theorem tv_generic_a_r (r : K → ℝ) (u : K → α → ℝ) (w : K → β → ℝ) (εW : ℝ)
    (hr0 : ∀ k, 0 < r k) (hu : ∀ k, u k ⬝ᵥ u k = 1)
    (hU : ∀ k, testVec (r k) (u k) (w k) ⬝ᵥ testVec (r k) (u k) (w k) = 1)
    (hW : ∀ c : K → ℝ, (∑ k, (c k / Real.sqrt (r k)) • w k) ⬝ᵥ (∑ k, (c k / Real.sqrt (r k)) • w k) ≤
      εW ^ 2 * ∑ k, c k ^ 2) (k : K) :
    (1 + εW ^ 2)⁻¹ ≤ r k ∧ 1 - r k ≤ εW ^ 2 := by
  classical
  have hsq : ∀ k, Real.sqrt (r k) ≠ 0 := fun k => (Real.sqrt_pos.mpr (hr0 k)).ne'
  -- `|w_k|² ≤ ε_W² r_k` from the structure hypothesis with `c = r_k^{1/2} e_k`
  have hw := hW (Pi.single k (Real.sqrt (r k)) : K → ℝ)
  have e1 : ∑ l, ((Pi.single k (Real.sqrt (r k)) : K → ℝ) l / Real.sqrt (r l)) • w l = w k := by
    rw [Fintype.sum_eq_single k (fun l hl => by simp [hl])]
    simp [div_self (hsq k)]
  have e2 : ∑ l, (Pi.single k (Real.sqrt (r k)) : K → ℝ) l ^ 2 = r k := by
    rw [Fintype.sum_eq_single k (fun l hl => by simp [hl])]
    simp [Real.sq_sqrt (hr0 k).le]
  rw [e1, e2] at hw
  have hsum : r k + w k ⬝ᵥ w k = 1 := by
    have := hU k; rw [testVec_dot _ (hr0 k).le, hu, mul_one] at this; exact this
  have hw0 := GaussianLean.dotProduct_self_nonneg' (w k)
  have hr := hr0 k
  refine ⟨?_, by nlinarith [sq_nonneg εW]⟩
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith

/-- **`lem:tv-generic`(a), second claim.** If the model Gram matrix has `‖G̃‖_op ≤ γ̃` (`|∑ c_k ũ_k|² ≤ γ̃|c|²`) and
`ε_U ≥ ‖U - Ũ‖_op` (`|∑ c_k (u_k - ũ_k)| ≤ ε_U |c|`), then `‖G_U‖_op ≤ (γ̃^{1/2} + ε_U + ε_W)²`, i.e.
`|∑ c_k U_k|² ≤ (γ̃^{1/2} + ε_U + ε_W)² |c|²`. -/
theorem tv_generic_a (r : K → ℝ) (u ut : K → α → ℝ) (w : K → β → ℝ) (εW εU γt : ℝ)
    (hr0 : ∀ k, 0 < r k) (hr1 : ∀ k, r k ≤ 1)
    (hW : ∀ c : K → ℝ, (∑ k, (c k / Real.sqrt (r k)) • w k) ⬝ᵥ (∑ k, (c k / Real.sqrt (r k)) • w k) ≤
      εW ^ 2 * ∑ k, c k ^ 2)
    (hεW : 0 ≤ εW) (hεU : 0 ≤ εU) (hγt : 0 ≤ γt)
    (hGt : ∀ c : K → ℝ, (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) ≤ γt * ∑ k, c k ^ 2)
    (hUt : ∀ c : K → ℝ, (∑ k, c k • (u k - ut k)) ⬝ᵥ (∑ k, c k • (u k - ut k)) ≤ εU ^ 2 * ∑ k, c k ^ 2)
    (c : K → ℝ) :
    (∑ k, c k • testVec (r k) (u k) (w k)) ⬝ᵥ (∑ k, c k • testVec (r k) (u k) (w k)) ≤
      (Real.sqrt γt + εU + εW) ^ 2 * ∑ k, c k ^ 2 := by
  have hsq : ∀ k, Real.sqrt (r k) ≠ 0 := fun k => (Real.sqrt_pos.mpr (hr0 k)).ne'
  set c' : K → ℝ := fun k => c k * Real.sqrt (r k)
  set N := Real.sqrt (∑ k, c k ^ 2)
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = ∑ k, c k ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hc' : ∑ k, c' k ^ 2 ≤ ∑ k, c k ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [c', mul_pow, Real.sq_sqrt (hr0 k).le]
    nlinarith [sq_nonneg (c k), hr1 k]
  rw [sum_testVec, sumElim_dotProduct_sumElim]
  -- field part
  have hsplit : ∑ k, c' k • u k = ∑ k, c' k • ut k + ∑ k, c' k • (u k - ut k) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_sub]; abel
  have hF1 : (∑ k, c' k • ut k) ⬝ᵥ (∑ k, c' k • ut k) ≤ (Real.sqrt γt * N) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hγt, hN2]
    exact (hGt c').trans (mul_le_mul_of_nonneg_left hc' hγt)
  have hF2 : (∑ k, c' k • (u k - ut k)) ⬝ᵥ (∑ k, c' k • (u k - ut k)) ≤ (εU * N) ^ 2 := by
    rw [mul_pow, hN2]
    exact (hUt c').trans (mul_le_mul_of_nonneg_left hc' (sq_nonneg _))
  have hF : (∑ k, c' k • u k) ⬝ᵥ (∑ k, c' k • u k) ≤ ((Real.sqrt γt + εU) * N) ^ 2 := by
    rw [hsplit, add_mul]
    exact dot_add_le (by positivity) (by positivity) hF1 hF2
  -- noise part
  have hW' : (∑ k, c k • w k) ⬝ᵥ (∑ k, c k • w k) ≤ (εW * N) ^ 2 := by
    have e : ∑ k, c k • w k = ∑ k, (c' k / Real.sqrt (r k)) • w k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c', mul_div_assoc, div_self (hsq k), mul_one]
    rw [e, mul_pow, hN2]
    exact (hW c').trans (mul_le_mul_of_nonneg_left hc' (sq_nonneg _))
  have hA0 : 0 ≤ (Real.sqrt γt + εU) * N := by positivity
  calc (∑ k, c' k • u k) ⬝ᵥ (∑ k, c' k • u k) + (∑ k, c k • w k) ⬝ᵥ (∑ k, c k • w k)
      ≤ ((Real.sqrt γt + εU) * N) ^ 2 + (εW * N) ^ 2 := add_le_add hF hW'
    _ ≤ ((Real.sqrt γt + εU) * N + εW * N) ^ 2 := by nlinarith [mul_nonneg hA0 (mul_nonneg hεW hN0)]
    _ = (Real.sqrt γt + εU + εW) ^ 2 * ∑ k, c k ^ 2 := by rw [← hN2]; ring

/-- Scalar step of `lem:kl-main`(b): with `x = r_p(k)`, `z = σ_k(g_p) - g_p(k)`,
`(r x + r z + (1 - r) r_n)² ≥ (1-η)(1+ε²)⁻² x² - 2η⁻¹ z² - 2η⁻¹ ε⁴ r_n²`. -/
lemma kl_b_scalar (r x z rn ε η : ℝ) (hr : (1 + ε ^ 2)⁻¹ ≤ r) (hr1 : r ≤ 1) (h1r : 1 - r ≤ ε ^ 2)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (1 - η) / (1 + ε ^ 2) ^ 2 * x ^ 2 - 2 / η * z ^ 2 - 2 / η * ε ^ 4 * rn ^ 2 ≤
      (r * x + (r * z + (1 - r) * rn)) ^ 2 := by
  have hbase := sq_add_ge (r * x) (r * z + (1 - r) * rn) η hη0
  have hpos : 0 < 1 + ε ^ 2 := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le (inv_pos.mpr hpos) hr
  have hr2 : ((1 + ε ^ 2) ^ 2)⁻¹ ≤ r ^ 2 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (inv_pos.mpr hpos).le hr 2
  have h1 : (1 - η) / (1 + ε ^ 2) ^ 2 * x ^ 2 ≤ (1 - η) * (r * x) ^ 2 := by
    rw [div_eq_mul_inv, mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hr2 (sq_nonneg x)]
  have h2 : (r * z + (1 - r) * rn) ^ 2 ≤ 2 * z ^ 2 + 2 * ε ^ 4 * rn ^ 2 := by
    have a1 : (r * z) ^ 2 ≤ z ^ 2 := by
      rw [mul_pow]; nlinarith [mul_nonneg (show 0 ≤ 1 - r ^ 2 by nlinarith) (sq_nonneg z)]
    have a2 : ((1 - r) * rn) ^ 2 ≤ ε ^ 4 * rn ^ 2 := by
      rw [mul_pow]
      have : (1 - r) ^ 2 ≤ ε ^ 4 := by
        have h0 : 0 ≤ 1 - r := by linarith
        calc (1 - r) ^ 2 ≤ (ε ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1r 2
          _ = ε ^ 4 := by ring
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    nlinarith [sq_nonneg (r * z - (1 - r) * rn)]
  have h3 : (r * z + (1 - r) * rn) ^ 2 / η ≤ 2 / η * z ^ 2 + 2 / η * ε ^ 4 * rn ^ 2 := by
    rw [div_le_iff₀ hη0]
    have e : (2 / η * z ^ 2 + 2 / η * ε ^ 4 * rn ^ 2) * η = 2 * z ^ 2 + 2 * ε ^ 4 * rn ^ 2 := by
      field_simp
    rw [e]; exact h2
  linarith

/-- The symbol `R_p = (c_p I + g_p) ⊕ r_n I`. -/
noncomputable def symbolR (gp : Matrix α α ℝ) (cp rn : ℝ) : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  fromBlocks (cp • 1 + gp) 0 0 (rn • 1)

lemma symbolR_transpose (gp : Matrix α α ℝ) (hgp : gpᵀ = gp) (cp rn : ℝ) :
    (symbolR (β := β) gp cp rn)ᵀ = symbolR gp cp rn := by
  simp [symbolR, fromBlocks_transpose, hgp]

/-- **`lem:kl-main`(b), signal directions (class 1, matrix form).** Let `U_k = (r_k^{1/2}u_k, w_k) ∈ V` be unit vectors with
`u_k` unit, `r_k ∈ (0,1]` and `|∑ c_k r_k^{-1/2} w_k| ≤ ε_W|c|`, and let `g > 0` satisfy the Gram bound of `lem:lower`
(here in the Hadamard-square form; `hadamard_of_op` and `hadamard_of_rowsum` give it from `g ≥ ‖G_U‖_op` or
`g ≥ max_k ∑_l ⟨U_k,U_l⟩²`). Let `r_p = c_p + g_p`, `gval k` any reals (the values `g_p(k)`), `r_p(k) = c_p + g_p(k)`,
`σ_k(g_p) = ⟨g_p u_k, u_k⟩`. Then for `η ∈ (0,1]`
`tr(E_p²) ≥ g⁻¹{(1-η)(1+ε_W²)⁻² ∑ r_p(k)² - 2η⁻¹ ∑(σ_k(g_p) - g_p(k))² - 2η⁻¹ ε_W⁴ #𝒦 r_n²}`. -/
theorem kl_main_b (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hP : Pi * Pi = Pi) (hPt : Piᵀ = Pi)
    (gp : Matrix α α ℝ) (hgp : gpᵀ = gp) (cp rn : ℝ)
    (r : K → ℝ) (u : K → α → ℝ) (w : K → β → ℝ) (εW : ℝ)
    (hr0 : ∀ k, 0 < r k) (hr1 : ∀ k, r k ≤ 1) (hu : ∀ k, u k ⬝ᵥ u k = 1)
    (hU : ∀ k, testVec (r k) (u k) (w k) ⬝ᵥ testVec (r k) (u k) (w k) = 1)
    (hV : ∀ k, Pi *ᵥ testVec (r k) (u k) (w k) = testVec (r k) (u k) (w k))
    (hW : ∀ c : K → ℝ, (∑ k, (c k / Real.sqrt (r k)) • w k) ⬝ᵥ (∑ k, (c k / Real.sqrt (r k)) • w k) ≤
      εW ^ 2 * ∑ k, c k ^ 2)
    (g : ℝ) (hg0 : 0 < g)
    (hg : ∀ a : K → ℝ, ∑ k, ∑ l, a k * a l *
      (testVec (r k) (u k) (w k) ⬝ᵥ testVec (r l) (u l) (w l)) ^ 2 ≤ g * ∑ k, a k ^ 2)
    (gval : K → ℝ) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (1 / g) * ((1 - η) / (1 + εW ^ 2) ^ 2 * ∑ k, (cp + gval k) ^ 2 -
        2 / η * ∑ k, (u k ⬝ᵥ (gp *ᵥ u k) - gval k) ^ 2 - 2 / η * εW ^ 4 * (Fintype.card K) * rn ^ 2) ≤
      (Pi * symbolR gp cp rn * Pi * (Pi * symbolR gp cp rn * Pi)).trace := by
  classical
  set S : Matrix (α ⊕ β) (α ⊕ β) ℝ := symbolR gp cp rn
  set U : K → α ⊕ β → ℝ := fun k => testVec (r k) (u k) (w k)
  have hSt : Sᵀ = S := symbolR_transpose gp hgp cp rn
  -- the per-vector bounds `r_k ≥ (1+ε²)⁻¹`, `1 - r_k ≤ ε²` (`lem:tv-generic`(a))
  have hstruct := tv_generic_a_r r u w εW hr0 hu hU hW
  -- σ_k = ⟨S U_k, U_k⟩
  have hσ : ∀ k, U k ⬝ᵥ S *ᵥ U k = r k * (cp + gval k) +
      (r k * (u k ⬝ᵥ (gp *ᵥ u k) - gval k) + (1 - r k) * rn) := by
    intro k
    have hsum : r k + w k ⬝ᵥ w k = 1 := by
      have := hU k; rw [testVec_dot _ (hr0 k).le, hu, mul_one] at this; exact this
    have := testVec_quad (r k) (hr0 k).le (u k) (w k) (cp • 1 + gp) rn
    simp only [S, symbolR, U]
    rw [this, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, hu, smul_eq_mul]
    have hw : w k ⬝ᵥ w k = 1 - r k := by linarith
    rw [hw]; ring
  have hbase := trace_proj_test_ge_gen Pi S hP hPt hSt U hV g hg0 hg
  rw [trace_compress_sq Pi S hP]
  refine le_trans ?_ hbase
  rw [one_div_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hg0.le
  have hcard : (Fintype.card K : ℝ) * (2 / η * εW ^ 4 * rn ^ 2) = ∑ _k : K, 2 / η * εW ^ 4 * rn ^ 2 := by
    simp
  calc (1 - η) / (1 + εW ^ 2) ^ 2 * ∑ k, (cp + gval k) ^ 2 - 2 / η * ∑ k, (u k ⬝ᵥ (gp *ᵥ u k) - gval k) ^ 2 -
        2 / η * εW ^ 4 * (Fintype.card K) * rn ^ 2
      = ∑ k, ((1 - η) / (1 + εW ^ 2) ^ 2 * (cp + gval k) ^ 2 - 2 / η * (u k ⬝ᵥ (gp *ᵥ u k) - gval k) ^ 2 -
          2 / η * εW ^ 4 * rn ^ 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hcard]; ring
    _ ≤ ∑ k, (U k ⬝ᵥ S *ᵥ U k) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hσ k]
        exact kl_b_scalar (r k) _ _ rn εW η (hstruct k).1 (hr1 k) (hstruct k).2 hη0 hη1

/-! ## `cor:kl-int` -/

/-- `κ_U = (1 + ε_W²)⁻² (γ̃^{1/2} + ε_U + ε_W)⁻²` (`lem:tv-generic`(c), with `γ̃ ≥ ‖G̃‖_op`). -/
noncomputable def kappaU (εW εU γt : ℝ) : ℝ := ((1 + εW ^ 2) ^ 2)⁻¹ * ((Real.sqrt γt + εU + εW) ^ 2)⁻¹

/-- **Named hypothesis: `lem:tv-sum`(b),(c)** (Fourier/lattice estimates for tapered exponentials; not formalized: they
need the Fourier construction of `sec:tv-taper` and the envelope systems). With `ϖ` the cell volume of `Λ`,
`σ_k = σ_k(g_p)`, `g_p(k)` the values at the lattice points, `r_p(k) = c_p + g_p(k)`, `Iint = ∫_{ρ≤|ω|≤K} r_p²`:
* (b) `ϖ ∑_k (σ_k(g_p) - g_p(k))² ≤ E_diag` (the constant part of `r_p` does not contribute);
* (c) `ϖ ∑_k r_p(k)² ≥ ∫_{ρ≤|ω|≤K} r_p² - E_lat`. -/
structure TvSumBC (ϖ : ℝ) (σ gval rval : K → ℝ) (Iint Elat Ediag : ℝ) : Prop where
  diag : ϖ * ∑ k, (σ k - gval k) ^ 2 ≤ Ediag
  lat : Iint - Elat ≤ ϖ * ∑ k, rval k ^ 2

/-- **`cor:kl-int` (class 2: from `lem:tv-sum`(b),(c)).** Under the structure of `lem:tv-generic` with model vectors
`ũ_k` (`‖G̃‖_op ≤ γ̃`, `‖U - Ũ‖_op ≤ ε_U`), for every `η ∈ (0,1]`,
`tr(E_p²) ≥ (1+ε_W²)² κ_U ϖ⁻¹ {(1-η)(1+ε_W²)⁻² (∫_{ρ≤|ω|≤K} r_p² - E_lat) - 2η⁻¹ E_diag - 2η⁻¹ ε_W⁴ ϖ #𝒦 r_n²}`,
with `κ_U = (1+ε_W²)⁻²(γ̃^{1/2} + ε_U + ε_W)⁻²`. The proof is the paper's: `lem:kl-main`(b) with
`g = (γ̃^{1/2} + ε_U + ε_W)² ≥ ‖G_U‖_op` (`lem:tv-generic`(a), proved here as `tv_generic_a`), and `lem:tv-sum`(b),(c).
Not formalized: the asymptotic lower bound on `(1+ε_W²)²κ_Uϖ⁻¹` under `ass:tr-density`(ii) and `ϖ#𝒦 ≤ CK^d`. -/
theorem cor_kl_int (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hP : Pi * Pi = Pi) (hPt : Piᵀ = Pi)
    (gp : Matrix α α ℝ) (hgp : gpᵀ = gp) (cp rn : ℝ)
    (r : K → ℝ) (u ut : K → α → ℝ) (w : K → β → ℝ) (εW εU γt : ℝ)
    (hr0 : ∀ k, 0 < r k) (hr1 : ∀ k, r k ≤ 1) (hu : ∀ k, u k ⬝ᵥ u k = 1)
    (hU : ∀ k, testVec (r k) (u k) (w k) ⬝ᵥ testVec (r k) (u k) (w k) = 1)
    (hV : ∀ k, Pi *ᵥ testVec (r k) (u k) (w k) = testVec (r k) (u k) (w k))
    (hW : ∀ c : K → ℝ, (∑ k, (c k / Real.sqrt (r k)) • w k) ⬝ᵥ (∑ k, (c k / Real.sqrt (r k)) • w k) ≤
      εW ^ 2 * ∑ k, c k ^ 2)
    (hεW : 0 ≤ εW) (hεU : 0 ≤ εU) (hγt : 0 ≤ γt)
    (hGt : ∀ c : K → ℝ, (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) ≤ γt * ∑ k, c k ^ 2)
    (hUt : ∀ c : K → ℝ, (∑ k, c k • (u k - ut k)) ⬝ᵥ (∑ k, c k • (u k - ut k)) ≤ εU ^ 2 * ∑ k, c k ^ 2)
    (gval : K → ℝ) (ϖ Iint Elat Ediag : ℝ) (hϖ : 0 < ϖ)
    (hTv : TvSumBC ϖ (fun k => u k ⬝ᵥ (gp *ᵥ u k)) gval (fun k => cp + gval k) Iint Elat Ediag)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (1 + εW ^ 2) ^ 2 * kappaU εW εU γt * ϖ⁻¹ *
        ((1 - η) / (1 + εW ^ 2) ^ 2 * (Iint - Elat) - 2 / η * Ediag -
          2 / η * εW ^ 4 * ϖ * (Fintype.card K) * rn ^ 2) ≤
      (Pi * symbolR gp cp rn * Pi * (Pi * symbolR gp cp rn * Pi)).trace := by
  set g := (Real.sqrt γt + εU + εW) ^ 2 with hgdef
  have hpre : (1 + εW ^ 2) ^ 2 * kappaU εW εU γt = 1 / g := by
    have hne : (1 + εW ^ 2) ^ 2 ≠ 0 := by positivity
    rw [kappaU, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, one_div]
  rw [hpre]
  have htr0 := trace_compress_sq_nonneg Pi (symbolR (β := β) gp cp rn) hPt (symbolR_transpose gp hgp cp rn)
  rcases (sq_nonneg (Real.sqrt γt + εU + εW)).lt_or_eq with hg0 | hg0
  · rw [← hgdef] at hg0
    have hop := tv_generic_a r u ut w εW εU γt hr0 hr1 hW hεW hεU hγt hGt hUt
    have hhad := hadamard_of_op (fun k => testVec (r k) (u k) (w k)) hU g hop
    have hb := kl_main_b Pi hP hPt gp hgp cp rn r u w εW hr0 hr1 hu hU hV hW g hg0 hhad gval η hη0 hη1
    refine le_trans ?_ hb
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [inv_mul_le_iff₀ hϖ]
    have h1 := hTv.lat
    have h2 := hTv.diag
    have hc1 : 0 ≤ (1 - η) / (1 + εW ^ 2) ^ 2 := div_nonneg (by linarith) (by positivity)
    have hc2 : 0 < 2 / η := by positivity
    have a1 := mul_le_mul_of_nonneg_left h1 hc1
    have a2 := mul_le_mul_of_nonneg_left h2 hc2.le
    nlinarith
  · rw [← hgdef] at hg0
    rw [← hg0]; simpa using htr0

end Test

end GaussianLean.R1
