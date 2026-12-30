import MLEJets.GridTaper.CompanionBoundaryJ
/-!
# Companion `thm:grid`(a), boundary case `γ_J = d/2`: the matching logarithmic upper bound
(companion paper: `appendix.tex`, Section `app:grid`, "Riemann sums", the case `γ_j = d/2`:
`D_{N,jj} = ∑_{k∈𝒦_N} a_j(k)² ≍ log(1/h)`)

* **`GridModelPaper.diag_rate_boundary_upper`**: `D_{N,jj} ≤ C log(1/h)` eventually, when `γ_j = d/2`
  (`|a_j(k)| ≤ C|k|^{-d/2}` and the logarithmic lattice sum `sum_rpow_neg_d_le`);
* **`GridModelPaper.diag_boundary_two_sided`**: with `diag_rate_boundary`,
  `c log(1/h) ≤ D_{N,jj} ≤ C log(1/h)` eventually: the order of the boundary Gram diagonal, hence of the
  variance `μ₀²κ_χ/D_{N,jj}` of the `j`-th coordinate in Theorem 5(a) (`thm_grid_a_J_full`).

No `sorry`, no `axiom`.
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

noncomputable section

namespace Microergodic

variable {d J : ℕ}

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
variable (M : GridModelPaper D f μ e β γ γR)
include M

/-- **The logarithmic upper bound** `D_{N,jj} ≤ C log(1/h)` (eventually) when `γ_j = d/2`. -/
theorem diag_rate_boundary_upper (j : Fin (J + 1)) (hj : γ j = d / 2) :
    ∃ C > 0, ∀ᶠ N in atTop, gramDiag (D.K N) (D.a N) j ≤ C * Real.log (1 / D.h N) := by
  have H := M.gcHyp
  have hr := H.r_pos
  have hd := M.d_pos
  have hL := M.design.L_pos
  have hK := M.design.K0_pos
  obtain ⟨C, hC⟩ := M.C1
  obtain ⟨C₂, hC₂0, hC₂⟩ := sum_rpow_neg_d_le hd (a := 2 * π / D.L) (by positivity) hK
  have hRt := M.R_tendsto
  have hℓ : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT)
    exact this.congr fun N => by rw [Function.comp_apply, Function.comp_apply, one_div]
  refine ⟨C ^ 2 * C₂ * 2 + 1, by positivity, ?_⟩
  filter_upwards [hRt.eventually_ge_atTop (max D.K₀ 1), hℓ.eventually_ge_atTop (max 0 (1 + Real.log (D.c * π)))]
    with N hRN hℓN
  have hh := M.design.h_pos N
  set R := D.c * π / D.h N
  set ℓ := Real.log (1 / D.h N)
  have hRK : D.K₀ ≤ R := le_trans (le_max_left _ _) hRN
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hRN
  have hℓ0 : 0 ≤ ℓ := le_trans (le_max_left _ _) hℓN
  have hℓc : 1 + Real.log (D.c * π) ≤ ℓ := le_trans (le_max_right _ _) hℓN
  have hexp : -(2 * γ j) = -(d : ℝ) := by rw [hj]; ring
  have h1 : gramDiag (D.K N) (D.a N) j ≤ ∑ k ∈ D.K N, C ^ 2 * ‖freqPt D.L k‖ ^ (-(d : ℝ)) := by
    unfold gramDiag
    refine Finset.sum_le_sum fun k hk => ?_
    have hkm := hk
    rw [GridDesign.K, mem_freqSet hL] at hkm
    have hkp : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le hK hkm.2.1
    have ha := hC N k hk j
    have hpp : ‖freqPt D.L k‖ ^ (-(d : ℝ)) = ‖freqPt D.L k‖ ^ (-γ j) * ‖freqPt D.L k‖ ^ (-γ j) := by
      rw [← hexp, show -(2 * γ j) = -γ j + -γ j by ring, Real.rpow_add hkp]
    rw [hpp, ← sq_abs]
    calc |D.a N k j| ^ 2 ≤ (C * ‖freqPt D.L k‖ ^ (-γ j)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
      _ = _ := by ring
  have h2 : ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(d : ℝ)) ≤ C₂ * (1 + Real.log R) := by
    refine hC₂ R hRK hR1 _ fun k hk => ?_
    rw [GridDesign.K, mem_freqSet hL] at hk
    exact ⟨hk.2.1, hk.2.2⟩
  have hlogR : Real.log R = Real.log (D.c * π) + ℓ := by
    rw [show R = D.c * π * (1 / D.h N) by simp [R, div_eq_mul_inv],
      Real.log_mul hr.ne' (by positivity)]
  rw [← Finset.mul_sum] at h1
  have h3 : 1 + Real.log R ≤ 2 * ℓ := by rw [hlogR]; linarith
  calc gramDiag (D.K N) (D.a N) j ≤ C ^ 2 * (C₂ * (1 + Real.log R)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    _ ≤ C ^ 2 * (C₂ * (2 * ℓ)) := by gcongr
    _ ≤ (C ^ 2 * C₂ * 2 + 1) * ℓ := by nlinarith

/-- **The boundary Gram diagonal has exact order `log(1/h)`**: `c log(1/h) ≤ D_{N,jj} ≤ C log(1/h)`
eventually, when `γ_j = d/2`. -/
theorem diag_boundary_two_sided (j : Fin (J + 1)) (hj : γ j = d / 2) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ N in atTop,
      c * Real.log (1 / D.h N) ≤ gramDiag (D.K N) (D.a N) j ∧
        gramDiag (D.K N) (D.a N) j ≤ C * Real.log (1 / D.h N) := by
  obtain ⟨c, hc, hl⟩ := M.diag_rate_boundary j hj
  obtain ⟨C, hC, hu⟩ := M.diag_rate_boundary_upper j hj
  exact ⟨c, hc, C, hC, hl.and hu⟩

end GridModelPaper

end Microergodic
