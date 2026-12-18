import Mathlib

/-!
# Almost sure convergence from summable tails (Borel–Cantelli), and stretched-exponential sums

* `summable_exp_neg_mul_rpow`: `Σ_n exp(-c n^p) < ∞` for `c, p > 0`;
* `ae_tendsto_zero_of_tail_le`: if for every `ε > 0` the tails `P(|X_n| ≥ ε)` are bounded by a summable sequence,
  then `X_n → 0` almost surely (Borel–Cantelli, `MeasureTheory.ae_eventually_notMem`).

Used for `prop:gdconc` (McDiarmid tail `2exp(-cn^{1-4γ/d})` summable when `γ < d/4`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AsymptoticStats

/-- `Σ_n exp(-c n^p) < ∞` for `c, p > 0`. -/
theorem summable_exp_neg_mul_rpow {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    Summable fun n : ℕ => Real.exp (-(c * (n : ℝ) ^ p)) := by
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) ^ p) ^ (2 / p) * Real.exp (-c * (n : ℝ) ^ p)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / p) c hc).comp
      ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in atTop, Real.exp (-(c * (n : ℝ) ^ p)) ≤ 1 / (n : ℝ) ^ 2 := by
    filter_upwards [hlim.eventually (ge_mem_nhds one_pos), eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have e : ((n : ℝ) ^ p) ^ (2 / p) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_mul hn0.le, mul_div_cancel₀ _ hp.ne', show (2 : ℝ) = (2 : ℕ) by norm_num,
        Real.rpow_natCast]
    rw [e, neg_mul] at hn
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hn
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => 1 / (n : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.2 one_lt_two) ?_
  filter_upwards [Nat.cofinite_eq_atTop ▸ hev] with n hn
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hn

/-- **Borel–Cantelli**: if for every `ε > 0` there is a summable `g ≥ 0` with `P(|X_n| ≥ ε) ≤ g_n`, then
`X_n → 0` almost surely. -/
theorem ae_tendsto_zero_of_tail_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧ Summable g ∧
      ∀ n, P {ω | ε ≤ |X n ω|} ≤ ENNReal.ofReal (g n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ {ω | 1 / ((k : ℝ) + 1) ≤ |X n ω|} := by
    intro k
    obtain ⟨g, hg0, hgs, hgb⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    refine ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun n => hgb n)))
    rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hgs]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_all_iff.2 hk] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hkε⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := (hω k).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  simp only [Set.mem_ofPred_eq, not_le] at this
  rw [Real.dist_eq, sub_zero]; linarith

end AsymptoticStats
