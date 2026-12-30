import MLEJets.Bridge.P1CorVerifyGridEnv

/-!
# The number of grid points tends to infinity

`G_h = hℤ^d ∩ D` with `|D̄| > 0` and `|∂D| = 0` (so `D` has interior points): if `h → 0` then `#G_h → ∞`.
This removes the hypothesis `Nₙ → ∞` from `cor:verify`(c) (it is the paper's convention `n = #G_h → ∞` as `h → 0`,
`supp/part3.tex` l.5-6).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.Poisson Metric

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `|D̄| > 0`, `|∂D| = 0` ⇒ `D` contains a ball. -/
lemma exists_ball_subset_of_vol {Dd : Set E} (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) : ∃ x0 : E, ∃ r > 0, ball x0 r ⊆ Dd := by
  have hint : (interior Dd).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : volume (closure Dd) ≤ volume (interior Dd) + volume (frontier Dd) := by
      rw [closure_eq_interior_union_frontier]; exact measure_union_le _ _
    rw [hne, measure_empty, hDf, add_zero, nonpos_iff_eq_zero] at h1
    rw [h1, ENNReal.toReal_zero] at hDd0
    exact lt_irrefl _ hDd0
  obtain ⟨x0, hx0⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x0 hx0
  exact ⟨x0, r, hr, hball.trans interior_subset⟩

/-- **`#(hℤ^d ∩ D) → ∞` as `h → 0`** (`D` with an interior point, `d ≥ 1`). -/
theorem grid_card_tendsto (hd : 1 ≤ d) {Dd : Set E} (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) {Nn : ℕ → ℕ} {h : ℕ → ℝ} {m : ∀ n, Fin (Nn n) → Fin d → ℤ}
    (hh : ∀ n, 0 < h n) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hh0 : Tendsto h atTop (𝓝 0)) : Tendsto Nn atTop atTop := by
  obtain ⟨x0, r, hr, hball⟩ := exists_ball_subset_of_vol hDd0 hDf
  set i0 : Fin d := ⟨0, by omega⟩
  refine tendsto_atTop.2 fun K => ?_
  set B := √d * ((K : ℝ) + 1) + 1 with hB
  have hB0 : 0 < B := by positivity
  filter_upwards [hh0.eventually (gt_mem_nhds (div_pos hr hB0))] with n hn
  set hn' := h n
  have hpos := hh n
  -- the points `k_j = ⌊x₀/h⌋ + j e_{i₀}`, `j < K`
  set f : Fin K → Fin d → ℤ := fun j i => ⌊x0.ofLp i / h n⌋ + if i = i0 then (j : ℤ) else 0 with hfdef
  have hfin : ∀ j, h n • zE (f j) ∈ Dd := by
    intro j
    refine hball ?_
    rw [mem_ball, dist_eq_norm]
    set v : Fin d → ℝ := fun i => h n * (f j i : ℝ) - x0.ofLp i with hv
    have hvE : h n • zE (f j) - x0 = WithLp.toLp 2 v := by
      ext i; simp [hv, zE, zvec]
    rw [hvE]
    refine (norm_toLp_le_sqrt v).trans_lt ?_
    have hvb : ‖v‖ ≤ h n * ((K : ℝ) + 1) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Real.norm_eq_abs, hv]
      have hf1 := Int.floor_le (x0.ofLp i / h n)
      have hf2 := Int.lt_floor_add_one (x0.ofLp i / h n)
      have e1 : h n * (⌊x0.ofLp i / h n⌋ : ℝ) ≤ x0.ofLp i := by
        have := mul_le_mul_of_nonneg_left hf1 hpos.le; rwa [mul_div_cancel₀ _ hpos.ne'] at this
      have e2 : x0.ofLp i < h n * (⌊x0.ofLp i / h n⌋ : ℝ) + h n := by
        have := mul_lt_mul_of_pos_left hf2 hpos; rw [mul_div_cancel₀ _ hpos.ne'] at this; linarith
      have hj : (0 : ℝ) ≤ (if i = i0 then ((j : ℤ) : ℝ) else 0) ∧
          (if i = i0 then ((j : ℤ) : ℝ) else 0) ≤ K := by
        split_ifs
        · exact ⟨by positivity, by exact_mod_cast j.isLt.le⟩
        · exact ⟨le_rfl, by positivity⟩
      have hfj : ((f j i : ℤ) : ℝ) = (⌊x0.ofLp i / h n⌋ : ℝ) + (if i = i0 then ((j : ℤ) : ℝ) else 0) := by
        simp only [hfdef]; push_cast; split_ifs <;> simp
      show |h n * ((f j i : ℤ) : ℝ) - x0.ofLp i| ≤ _
      rw [hfj, abs_le]
      constructor <;> nlinarith [hj.1, hj.2]
    calc √d * ‖v‖ ≤ √d * (h n * ((K : ℝ) + 1)) := mul_le_mul_of_nonneg_left hvb (Real.sqrt_nonneg _)
      _ = h n * (√d * ((K : ℝ) + 1)) := by ring
      _ < h n * B := mul_lt_mul_of_pos_left (by rw [hB]; linarith) hpos
      _ < r := by rw [lt_div_iff₀ hB0] at hn; linarith
  have hf_inj : Function.Injective f := by
    intro j j' hjj
    have := congrFun hjj i0
    simp only [hfdef, add_right_inj, ite_true] at this
    exact Fin.ext (by exact_mod_cast this)
  choose g hg using fun j => (hgrid n (f j)).1 (hfin j)
  have hg_inj : Function.Injective g := fun j j' hjj => hf_inj (by rw [← hg j, ← hg j', hjj])
  simpa using Fintype.card_le_of_injective g hg_inj

end MLEJets.Bridge
