import Mathlib

/-!
# Covering a bounded set by cubes centred in the set

`exists_cube_cover`: a set `S ⊆ ℝ^q` contained in the sup-norm ball of radius `R` is covered by at most
`(4R/ρ + 3)^q` sup-norm cubes of side `ρ` (open balls of radius `ρ/2`) **centred in `S`**: one centre per cell of the
lattice `(ρ/2)ℤ^q` that meets `S` (`cor:far`, "cover `P_far` by `N' ≤ Cρ^{-q}` cubes of side `ρ` centred in
`P_far`").
-/

noncomputable section
set_option autoImplicit false

namespace GaussianLean.Covering
open Finset

/-- The index of the cell of `(ρ/2)ℤ^q` containing `x`. -/
def cellIdx {q : ℕ} (ρ : ℝ) (x : Fin q → ℝ) : Fin q → ℤ := fun i => ⌊2 * x i / ρ⌋

lemma norm_sub_lt_of_cellIdx_eq {q : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {x y : Fin q → ℝ}
    (h : cellIdx ρ x = cellIdx ρ y) : ‖x - y‖ < ρ / 2 := by
  rw [pi_norm_lt_iff (by positivity)]
  intro i
  have hi := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h i)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have e : 2 * x i / ρ - 2 * y i / ρ = (x i - y i) / (ρ / 2) := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : 0 < ρ / 2), div_lt_one (by positivity)] at hi
  exact hi

/-- **Cube cover centred in the set.** -/
theorem exists_cube_cover {q : ℕ} {S : Set (Fin q → ℝ)} {R ρ : ℝ} (hR : 0 ≤ R) (hS : ∀ x ∈ S, ‖x‖ ≤ R)
    (hρ : 0 < ρ) :
    ∃ (s : Finset (Fin q → ℤ)) (ctr : (Fin q → ℤ) → Fin q → ℝ), (∀ k ∈ s, ctr k ∈ S) ∧
      (∀ x ∈ S, ∃ k ∈ s, ‖x - ctr k‖ < ρ / 2) ∧ (s.card : ℝ) ≤ (4 * R / ρ + 3) ^ q := by
  classical
  set N : ℤ := ⌈2 * R / ρ⌉
  have hN0 : 0 ≤ N := Int.ceil_nonneg (by positivity)
  set B : Finset (Fin q → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-N) N
  have hmem : ∀ x ∈ S, cellIdx ρ x ∈ B := by
    intro x hx
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, cellIdx]
    intro i
    have hxi : |x i| ≤ R := (norm_le_pi_norm x i).trans (hS x hx)
    have h1 : -(2 * R / ρ) ≤ 2 * x i / ρ := by
      rw [neg_div', div_le_div_iff_of_pos_right hρ]; linarith [neg_abs_le (x i)]
    have h2 : 2 * x i / ρ ≤ 2 * R / ρ := by
      rw [div_le_div_iff_of_pos_right hρ]; linarith [le_abs_self (x i)]
    constructor
    · have : ⌊-(2 * R / ρ)⌋ ≤ ⌊2 * x i / ρ⌋ := Int.floor_mono h1
      rwa [Int.floor_neg] at this
    · exact (Int.floor_mono h2).trans (Int.floor_le_ceil _)
  let P : (Fin q → ℤ) → Prop := fun k => ∃ x ∈ S, cellIdx ρ x = k
  refine ⟨B.filter P, fun k => if h : P k then h.choose else 0, ?_, ?_, ?_⟩
  · intro k hk
    have hk' : P k := (Finset.mem_filter.1 hk).2
    beta_reduce; rw [dite_eq_left hk']
    exact hk'.choose_spec.1
  · intro x hx
    have hP : P (cellIdx ρ x) := ⟨x, hx, rfl⟩
    refine ⟨cellIdx ρ x, Finset.mem_filter.2 ⟨hmem x hx, hP⟩, ?_⟩
    beta_reduce; rw [dite_eq_left hP]
    exact norm_sub_lt_of_cellIdx_eq hρ hP.choose_spec.2.symm
  · have hc : ((B.filter P).card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_filter_le _ _
    refine hc.trans ?_
    have hB : (B.card : ℝ) = (2 * N + 1 : ℤ) ^ q := by
      simp only [B, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
      rw [show N + 1 - -N = 2 * N + 1 by ring]
      have h2 : (((2 * N + 1).toNat : ℤ) : ℝ) = ((2 * N + 1 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      push_cast at h2 ⊢
      rw [h2]
    rw [hB]
    push_cast
    have hNle : (N : ℝ) ≤ 2 * R / ρ + 1 := (Int.ceil_lt_add_one _).le
    have hN0' : (0 : ℝ) ≤ N := by exact_mod_cast hN0
    have : (0 : ℝ) ≤ 2 * N + 1 := by linarith
    refine pow_le_pow_left₀ this ?_ q
    have : 4 * R / ρ = 2 * (2 * R / ρ) := by ring
    linarith

end GaussianLean.Covering
