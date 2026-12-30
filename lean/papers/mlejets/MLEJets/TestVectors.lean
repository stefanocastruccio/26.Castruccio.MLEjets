import MLEJets.KLMain
import GaussianLean.Matrices.QuadFormBounds
import GaussianLean.Traces.TestVectorTrace

/-!
# `lem:tv-generic` (b), (c) (matrix form)

Setting of `KLMain.lean` (finite-rank form): field block `α`, noise block `β`, test vectors
`U_k = (r_k^{1/2}u_k, w_k)` (`testVec`), a symbol `g` acting on the field block as a matrix `gp` (a multiplication operator
is the diagonal case), `g(k)` = `gval k`, model vectors `ũ_k` (`ut k`), `δ_k = u_k - ũ_k`, `X = g - g(k)`,
`e_k(g) = |⟨Xũ_k,ũ_k⟩|`, `d_k(g) = ‖Xδ_k‖ + ‖Xũ_k‖‖δ_k‖` (Euclidean norms `‖v‖ = √(v⬝v)`).

* `abs_dot_le`: `|x⬝y| ≤ ‖x‖‖y‖`;
* `sigma_sub_le`: `|σ_k(g) - g(k)| ≤ e_k(g) + d_k(g)` for unit `u_k` (the decomposition
  `⟨Xu,u⟩ = ⟨Xũ,ũ⟩ + ⟨Xδ,u⟩ + ⟨Xũ,δ⟩`);
* `tv_generic_b`: **`lem:tv-generic`(b)**: `⟨(g ⊕ cI)U_k,U_k⟩ = r_kσ_k(g) + c(1-r_k)`, `1 - r_k ≤ ε_W²`,
  `|σ_k(g) - g(k)| ≤ e_k(g) + d_k(g)`;
* `tv_generic_c_full`: **`lem:tv-generic`(c)**: `tr{Π(g⊕0)Π(g⊕0)} ≥ κ_U{(1-η)∑g(k)² - η⁻¹∑(σ_k(g)-g(k))²}` with
  `κ_U = (1+ε_W²)⁻²(‖G̃‖_op^{1/2} + ε_U + ε_W)⁻²` (`kappaU`), from (a) (`tv_generic_a`) and `lem:lower`.
-/

namespace GaussianLean.R1

open Matrix

set_option linter.unusedSectionVars false

section TV

variable {α β K : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype K]

/-- Cauchy–Schwarz: `|x⬝y| ≤ √(x⬝x) √(y⬝y)`. -/
lemma abs_dot_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  rw [← Real.sqrt_mul (GaussianLean.dotProduct_self_nonneg' x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (dot_sq_le x y)

/-- **`|σ_k(g) - g(k)| ≤ e_k(g) + d_k(g)`** for a unit vector `u` and any `ũ` (`X = g - g(k)`, `δ = u - ũ`). -/
theorem sigma_sub_le (gp : Matrix α α ℝ) (gk : ℝ) (u ut : α → ℝ) (hu : u ⬝ᵥ u = 1) :
    |u ⬝ᵥ (gp *ᵥ u) - gk| ≤ |ut ⬝ᵥ ((gp - gk • 1) *ᵥ ut)| +
      (Real.sqrt (((gp - gk • 1) *ᵥ (u - ut)) ⬝ᵥ ((gp - gk • 1) *ᵥ (u - ut))) +
        Real.sqrt (((gp - gk • 1) *ᵥ ut) ⬝ᵥ ((gp - gk • 1) *ᵥ ut)) * Real.sqrt ((u - ut) ⬝ᵥ (u - ut))) := by
  set X := gp - gk • (1 : Matrix α α ℝ)
  set δ := u - ut
  have hX : u ⬝ᵥ (gp *ᵥ u) - gk = (X *ᵥ δ) ⬝ᵥ u + (X *ᵥ ut) ⬝ᵥ ut + (X *ᵥ ut) ⬝ᵥ δ := by
    have e1 : u ⬝ᵥ (X *ᵥ u) = u ⬝ᵥ (gp *ᵥ u) - gk := by
      simp only [X, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, hu, smul_eq_mul,
        mul_one]
    have hXu : X *ᵥ u = X *ᵥ δ + X *ᵥ ut := by rw [← mulVec_add]; simp [δ]
    have hut : (X *ᵥ ut) ⬝ᵥ u = (X *ᵥ ut) ⬝ᵥ ut + (X *ᵥ ut) ⬝ᵥ δ := by
      rw [← dotProduct_add]; simp [δ]
    rw [← e1, dotProduct_comm, hXu, add_dotProduct, hut]
    ring
  rw [hX, dotProduct_comm ut (X *ᵥ ut)]
  have h1 := abs_dot_le (X *ᵥ δ) u
  have h2 := abs_dot_le (X *ᵥ ut) δ
  rw [hu, Real.sqrt_one, mul_one] at h1
  calc |(X *ᵥ δ) ⬝ᵥ u + (X *ᵥ ut) ⬝ᵥ ut + (X *ᵥ ut) ⬝ᵥ δ|
      ≤ |(X *ᵥ δ) ⬝ᵥ u| + |(X *ᵥ ut) ⬝ᵥ ut| + |(X *ᵥ ut) ⬝ᵥ δ| := abs_add_three _ _ _
    _ ≤ _ := by linarith

/-- **`lem:tv-generic`(b).** Under the structure hypothesis of `lem:tv-generic`, for `G = g ⊕ cI`:
`⟨GU_k,U_k⟩ = r_k σ_k(g) + c(1 - r_k)`, `1 - r_k ≤ ε_W²`, and `|σ_k(g) - g(k)| ≤ e_k(g) + d_k(g)`. -/
theorem tv_generic_b (r : K → ℝ) (u ut : K → α → ℝ) (w : K → β → ℝ) (εW : ℝ)
    (hr0 : ∀ k, 0 < r k) (hu : ∀ k, u k ⬝ᵥ u k = 1)
    (hU : ∀ k, testVec (r k) (u k) (w k) ⬝ᵥ testVec (r k) (u k) (w k) = 1)
    (hW : ∀ c : K → ℝ, (∑ k, (c k / Real.sqrt (r k)) • w k) ⬝ᵥ (∑ k, (c k / Real.sqrt (r k)) • w k) ≤
      εW ^ 2 * ∑ k, c k ^ 2)
    (gp : Matrix α α ℝ) (c : ℝ) (gval : K → ℝ) (k : K) :
    testVec (r k) (u k) (w k) ⬝ᵥ (fromBlocks gp 0 0 (c • (1 : Matrix β β ℝ)) *ᵥ testVec (r k) (u k) (w k)) =
        r k * (u k ⬝ᵥ (gp *ᵥ u k)) + c * (1 - r k) ∧
      1 - r k ≤ εW ^ 2 ∧
      |u k ⬝ᵥ (gp *ᵥ u k) - gval k| ≤ |ut k ⬝ᵥ ((gp - gval k • 1) *ᵥ ut k)| +
        (Real.sqrt (((gp - gval k • 1) *ᵥ (u k - ut k)) ⬝ᵥ ((gp - gval k • 1) *ᵥ (u k - ut k))) +
          Real.sqrt (((gp - gval k • 1) *ᵥ ut k) ⬝ᵥ ((gp - gval k • 1) *ᵥ ut k)) *
            Real.sqrt ((u k - ut k) ⬝ᵥ (u k - ut k))) := by
  have hsum : r k + w k ⬝ᵥ w k = 1 := by
    have := hU k; rw [testVec_dot _ (hr0 k).le, hu, mul_one] at this; exact this
  refine ⟨?_, (tv_generic_a_r r u w εW hr0 hu hU hW k).2, sigma_sub_le gp (gval k) (u k) (ut k) (hu k)⟩
  rw [testVec_quad (r k) (hr0 k).le (u k) (w k) gp c]
  have : w k ⬝ᵥ w k = 1 - r k := by linarith
  rw [this]

/-- **`lem:tv-generic`(c).** Under the hypotheses of `lem:tv-generic` with `‖G̃‖_op ≤ γ̃` and `‖U - Ũ‖_op ≤ ε_U`, for
every `η > 0` (the paper takes `η ∈ (0,1]`),
`tr{Π(g⊕0)Π(g⊕0)} ≥ κ_U {(1-η) ∑_k g(k)² - η⁻¹ ∑_k (σ_k(g) - g(k))²}`. -/
theorem tv_generic_c_full (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hP : Pi * Pi = Pi) (hPt : Piᵀ = Pi)
    (gp : Matrix α α ℝ) (hgp : gpᵀ = gp)
    (r : K → ℝ) (u ut : K → α → ℝ) (w : K → β → ℝ) (εW εU γt : ℝ)
    (hr0 : ∀ k, 0 < r k) (hr1 : ∀ k, r k ≤ 1) (hu : ∀ k, u k ⬝ᵥ u k = 1)
    (hU : ∀ k, testVec (r k) (u k) (w k) ⬝ᵥ testVec (r k) (u k) (w k) = 1)
    (hV : ∀ k, Pi *ᵥ testVec (r k) (u k) (w k) = testVec (r k) (u k) (w k))
    (hW : ∀ c : K → ℝ, (∑ k, (c k / Real.sqrt (r k)) • w k) ⬝ᵥ (∑ k, (c k / Real.sqrt (r k)) • w k) ≤
      εW ^ 2 * ∑ k, c k ^ 2)
    (hεW : 0 ≤ εW) (hεU : 0 ≤ εU) (hγt : 0 ≤ γt)
    (hGt : ∀ c : K → ℝ, (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) ≤ γt * ∑ k, c k ^ 2)
    (hUt : ∀ c : K → ℝ, (∑ k, c k • (u k - ut k)) ⬝ᵥ (∑ k, c k • (u k - ut k)) ≤ εU ^ 2 * ∑ k, c k ^ 2)
    (gval : K → ℝ) (η : ℝ) (hη0 : 0 < η) :
    kappaU εW εU γt * ((1 - η) * ∑ k, gval k ^ 2 - (1 / η) * ∑ k, (u k ⬝ᵥ (gp *ᵥ u k) - gval k) ^ 2) ≤
      (Pi * fromBlocks gp 0 0 0 * Pi * fromBlocks gp 0 0 0).trace := by
  classical
  set S : Matrix (α ⊕ β) (α ⊕ β) ℝ := fromBlocks gp 0 0 0
  have hS0 : S = fromBlocks gp 0 0 ((0 : ℝ) • (1 : Matrix β β ℝ)) := by simp [S]
  have hSt : Sᵀ = S := by simp [S, fromBlocks_transpose, hgp]
  set U : K → α ⊕ β → ℝ := fun k => testVec (r k) (u k) (w k)
  set g := (Real.sqrt γt + εU + εW) ^ 2 with hgdef
  have htr0 : 0 ≤ (Pi * S * Pi * S).trace := by
    rw [← trace_compress_sq Pi S hP]; exact trace_compress_sq_nonneg Pi S hPt hSt
  have hstruct := tv_generic_a_r r u w εW hr0 hu hU hW
  rcases (sq_nonneg (Real.sqrt γt + εU + εW)).lt_or_eq with hg0 | hg0
  · rw [← hgdef] at hg0
    have hop := tv_generic_a r u ut w εW εU γt hr0 hr1 hW hεW hεU hγt hGt hUt
    have hhad := hadamard_of_op U hU g hop
    have hbase := trace_proj_test_ge_gen Pi S hP hPt hSt U hV g hg0 hhad
    have hσ : ∀ k, U k ⬝ᵥ S *ᵥ U k = r k * (u k ⬝ᵥ (gp *ᵥ u k)) := by
      intro k
      rw [hS0]
      have := testVec_quad (r k) (hr0 k).le (u k) (w k) gp 0
      simp only [U] at this ⊢
      rw [this]; ring
    have hpos : 0 < (1 + εW ^ 2) ^ 2 := by positivity
    have hk : ∀ k, ((1 + εW ^ 2) ^ 2)⁻¹ * ((1 - η) * gval k ^ 2 - (1 / η) * (u k ⬝ᵥ (gp *ᵥ u k) - gval k) ^ 2) ≤
        (U k ⬝ᵥ S *ᵥ U k) ^ 2 := by
      intro k
      rw [hσ k]
      set σ := u k ⬝ᵥ (gp *ᵥ u k)
      have hsq := GaussianLean.sq_add_ge (gval k) (σ - gval k) η hη0
      rw [show gval k + (σ - gval k) = σ by ring] at hsq
      have hr2 : ((1 + εW ^ 2) ^ 2)⁻¹ ≤ r k ^ 2 := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + εW ^ 2)).le (hstruct k).1 2
      set Bk := (1 - η) * gval k ^ 2 - (1 / η) * (σ - gval k) ^ 2
      have hB : Bk ≤ σ ^ 2 := by simp only [Bk]; rw [one_div_mul_eq_div]; linarith
      rcases le_or_gt 0 Bk with hB0 | hB0
      · calc ((1 + εW ^ 2) ^ 2)⁻¹ * Bk ≤ r k ^ 2 * Bk := mul_le_mul_of_nonneg_right hr2 hB0
          _ ≤ r k ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_left hB (sq_nonneg _)
          _ = (r k * σ) ^ 2 := by ring
      · have : ((1 + εW ^ 2) ^ 2)⁻¹ * Bk ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hpos).le hB0.le
        exact this.trans (sq_nonneg _)
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
    rw [← Finset.mul_sum] at hsum
    have e : ∑ k, ((1 - η) * gval k ^ 2 - (1 / η) * (u k ⬝ᵥ (gp *ᵥ u k) - gval k) ^ 2) =
        (1 - η) * ∑ k, gval k ^ 2 - (1 / η) * ∑ k, (u k ⬝ᵥ (gp *ᵥ u k) - gval k) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [e] at hsum
    have hκ : kappaU εW εU γt = g⁻¹ * ((1 + εW ^ 2) ^ 2)⁻¹ := by rw [kappaU, hgdef]; ring
    rw [hκ, mul_assoc]
    calc g⁻¹ * (((1 + εW ^ 2) ^ 2)⁻¹ * ((1 - η) * ∑ k, gval k ^ 2 -
          (1 / η) * ∑ k, (u k ⬝ᵥ (gp *ᵥ u k) - gval k) ^ 2))
        ≤ g⁻¹ * ∑ k, (U k ⬝ᵥ S *ᵥ U k) ^ 2 := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hg0).le
      _ = (∑ k, (U k ⬝ᵥ S *ᵥ U k) ^ 2) / g := by rw [div_eq_inv_mul]
      _ ≤ _ := hbase
  · have hκ : kappaU εW εU γt = 0 := by rw [kappaU, ← hg0]; simp
    rw [hκ, zero_mul]; exact htr0

end TV

/-! `lem:tv-gridsum`(c) (`tv_gridsum_c`) moved to the library: `GaussianLean/Traces/TestVectorTrace.lean`
(round-28 merge; same name `GaussianLean.R1.tv_gridsum_c`). -/

end GaussianLean.R1
