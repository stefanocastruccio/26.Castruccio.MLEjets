import GaussianLean.Lattice.FoldingGeneral

/-!
# Value bounds for folded sums on all of `ℝ^d`; ratio of folded densities

* `fold_two_value_all`: the value claim of `lem:fold`(2) at **every** `ω ∈ ℝ^d` (lattice points included), with no
  differentiability hypothesis: `|g| ≤ A w_γ f`, `0 ≤ f ≤ C(1+|η|)^{-s}`, `s > d` give `|g_h| ≤ A m_γ f_h`
  (from the cell version `fold_two_value` by periodicity);
* `fold_ratio_bounds`: two folded densities with `c(1+|η|)^{-s} ≤ f, f' ≤ C(1+|η|)^{-s}` have
  `c/C₁ ≤ f_h/f'_h ≤ C₁/c` (`C₁ = foldOneConst C s d`), from `fold_one`;
* `fold_value_div_le`: `|g_h/f'_h| ≤ A(C₁/c) m_γ` under the hypotheses of both.
-/

namespace GaussianLean

open Real

variable {d : ℕ}

/-- **`lem:fold`(2), value claim on all of `ℝ^d`**: if `|g| ≤ A w_γ f` and `0 ≤ f ≤ C(1+|η|)^{-s}` with `s > d`,
then `|g_h(ω)| ≤ A m_γ(ω) f_h(ω)` for every `ω` (no differentiability needed). -/
theorem fold_two_value_all {g f : (Fin d → ℝ) → ℝ} {A γ C s h : ℝ} (hs : (d : ℝ) < s) (hγ : 0 ≤ γ)
    (hh : 0 < h) (hA : 0 ≤ A) (hC : 0 ≤ C) (hf0 : ∀ η, 0 ≤ f η) (hfC : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hgf : ∀ η, |g η| ≤ A * wEnv γ η * f η) (ω : Fin d → ℝ) :
    |foldSum h g ω| ≤ A * mEnv h γ ω * foldSum h f ω := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  obtain ⟨p, hp⟩ := exists_rep_cell hh ω
  set ω' := ω - (2 * π / h) • intVec p
  have e : ω = ω' + (2 * π / h) • intVec p := by simp [ω']
  have hgb : ∀ η, |g η| ≤ A * C * (1 + ‖η‖) ^ (-s) := fun η => by
    calc |g η| ≤ A * wEnv γ η * f η := hgf η
      _ ≤ A * 1 * (C * (1 + ‖η‖) ^ (-s)) := by
          have := wEnv_nonneg γ η
          gcongr
          · exact hf0 η
          · exact wEnv_le_one hγ η
          · exact hfC η
      _ = A * C * (1 + ‖η‖) ^ (-s) := by ring
  have hsg : Summable fun q : Fin d → ℤ => |g (ω' + (2 * π / h) • intVec q)| :=
    Summable.of_nonneg_of_le (fun q => abs_nonneg _)
      (le_foldMajorant_all (N := fun η => |g η|) hs0 (mul_nonneg hA hC) hh hgb hp) (summable_foldMajorant hs)
  have hsf : Summable fun q : Fin d → ℤ => f (ω' + (2 * π / h) • intVec q) :=
    Summable.of_nonneg_of_le (fun q => hf0 _) (le_foldMajorant_all hs0 hC hh hfC hp) (summable_foldMajorant hs)
  have hv := fold_two_value hγ hh hA hf0 hgf hp hsg hsf
  rw [e, foldSum_periodic, foldSum_periodic, ← e, mEnv_eq_wEnv_rep hh ω p hp]
  exact hv

/-- **Ratio of folded densities** (`lem:fold`(1)): if `c(1+|η|)^{-s} ≤ f, f' ≤ C(1+|η|)^{-s}`, `s > d`, `0 < h ≤ 1`,
then `f'_h > 0` and `c/C₁ ≤ f_h/f'_h ≤ C₁/c` with `C₁ = foldOneConst C s d`. -/
theorem fold_ratio_bounds {f f' : (Fin d → ℝ) → ℝ} {c C s h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hlo' : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f' η) (hhi' : ∀ η, f' η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hh : 0 < h) (hh1 : h ≤ 1) (ω : Fin d → ℝ) :
    0 < foldSum h f' ω ∧ c / foldOneConst C s d ≤ foldSum h f ω / foldSum h f' ω ∧
      foldSum h f ω / foldSum h f' ω ≤ foldOneConst C s d / c := by
  obtain ⟨l1, u1⟩ := fold_one hc hlo hhi hs hh hh1 ω
  obtain ⟨l2, u2⟩ := fold_one hc hlo' hhi' hs hh hh1 ω
  have hm := mEnv_pos h s ω
  have hp' : 0 < foldSum h f' ω := lt_of_lt_of_le (mul_pos hc hm) l2
  have hp : 0 < foldSum h f ω := lt_of_lt_of_le (mul_pos hc hm) l1
  have hK : 0 < foldOneConst C s d := by
    by_contra hK; push Not at hK
    have : foldOneConst C s d * mEnv h s ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK hm.le
    linarith
  refine ⟨hp', ?_, ?_⟩
  · rw [div_le_div_iff₀ hK hp']
    nlinarith [mul_le_mul_of_nonneg_left u2 hc.le, mul_le_mul_of_nonneg_left l1 hK.le]
  · rw [div_le_div_iff₀ hp' hc]
    nlinarith [mul_le_mul_of_nonneg_left u1 hc.le, mul_le_mul_of_nonneg_left l2 hK.le]

/-- **Normalised folded symbol** (`lem:pc-symb`(a), value part): if `|g| ≤ A w_γ f` with `f, f'` as in
`fold_ratio_bounds`, then `|g_h/f'_h| ≤ A(C₁/c) m_γ`. -/
theorem fold_value_div_le {g f f' : (Fin d → ℝ) → ℝ} {A γ c C s h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hlo' : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f' η) (hhi' : ∀ η, f' η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hγ : 0 ≤ γ) (hh : 0 < h) (hh1 : h ≤ 1) (hA : 0 ≤ A)
    (hgf : ∀ η, |g η| ≤ A * wEnv γ η * f η) (ω : Fin d → ℝ) :
    |foldSum h g ω / foldSum h f' ω| ≤ A * (foldOneConst C s d / c) * mEnv h γ ω := by
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  obtain ⟨hp', -, hr⟩ := fold_ratio_bounds hc hlo hhi hlo' hhi' hs hh hh1 ω
  have hv := fold_two_value_all hs hγ hh hA hC hf0 hhi hgf (h := h) ω
  rw [abs_div, abs_of_pos hp', div_le_iff₀ hp']
  have hm := mEnv_nonneg h γ ω
  have : foldSum h f ω ≤ foldOneConst C s d / c * foldSum h f' ω := (div_le_iff₀ hp').1 hr
  calc |foldSum h g ω| ≤ A * mEnv h γ ω * foldSum h f ω := hv
    _ ≤ A * mEnv h γ ω * (foldOneConst C s d / c * foldSum h f' ω) := by gcongr
    _ = _ := by ring

end GaussianLean
