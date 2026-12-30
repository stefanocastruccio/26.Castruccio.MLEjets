import GaussianLean.Traces.GramFolding
import GaussianLean.Lattice.FoldingGeneral

/-!
# A pointwise lower bound for folded score symbols on the cell

For `c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}`, `s > d`, `0 < h ≤ 1`, and `0 ≤ g ≤ C'(1+|η|_∞)^{-s}`:

* `le_foldSum_self`: `g(ω) ≤ g_h(ω)` (the `q = 0` term of the folded series);
* `foldSum_div_ge_cell`: on the cell `|ω|_∞ ≤ π/h`, `g(ω)/(C₁ w_s(ω)) ≤ g_h(ω)/f_h(ω)`, `C₁ = foldOneConst C s d`.

This gives lower bounds on the Whittle information `∫_{C_h} s_h²` from the unfolded `g/f`, e.g. at the boundary order.

All class 1 (no `sorry`, no `axiom`).
-/

namespace GaussianLean

open Real

variable {d : ℕ}

/-- The folded series dominates its `q = 0` term: `g(ω) ≤ g_h(ω)` for `0 ≤ g ≤ C(1+|η|_∞)^{-s}`, `s > d`. -/
theorem le_foldSum_self {g : (Fin d → ℝ) → ℝ} {C s h : ℝ} (hh : 0 < h) (hs : (d : ℝ) < s)
    (hg0 : ∀ η, 0 ≤ g η) (hgC : ∀ η, g η ≤ C * (1 + ‖η‖) ^ (-s)) (ω : Fin d → ℝ) :
    g ω ≤ foldSum h g ω := by
  have hsum := summable_fold_of_le hh hs hg0 hgC ω
  have := hsum.le_tsum 0 (fun q _ => hg0 _)
  simpa [foldSum, intVec_zero] using this

/-- **Lower bound for a folded ratio on the cell**: `g(ω)/(C₁ w_s(ω)) ≤ g_h(ω)/f_h(ω)` for `|ω|_∞ ≤ π/h`, under the
two-sided bounds of `fold_one` on `f` and `0 ≤ g ≤ C'(1+|η|_∞)^{-s}`; `C₁ = foldOneConst C s d`. -/
theorem foldSum_div_ge_cell {f g : (Fin d → ℝ) → ℝ} {c C C' s h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hh : 0 < h) (hh1 : h ≤ 1)
    (hg0 : ∀ η, 0 ≤ g η) (hgC : ∀ η, g η ≤ C' * (1 + ‖η‖) ^ (-s)) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ π / h) :
    g ω / (foldOneConst C s d * wEnv s ω) ≤ foldSum h g ω / foldSum h f ω := by
  obtain ⟨h1, h2⟩ := fold_one hc hlo hhi hs hh hh1 ω
  rw [mEnv_eq_wEnv hh hω] at h1 h2
  have hw : 0 < wEnv s ω := rpow_pos_of_pos (by positivity) _
  have hF : 0 < foldSum h f ω := lt_of_lt_of_le (mul_pos hc hw) h1
  exact div_le_div₀ ((hg0 ω).trans (le_foldSum_self hh hs hg0 hgC ω)) (le_foldSum_self hh hs hg0 hgC ω) hF h2

end GaussianLean
