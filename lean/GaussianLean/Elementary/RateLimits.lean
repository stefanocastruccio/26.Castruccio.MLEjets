import Mathlib

/-!
# Deterministic limits along filters: power and exponential rates

Moved from `MLEJets.CorFar` (general part). For `L → ∞` along a filter:
* `budget_of_ratios`: `T₁ ≤ κ/4` eventually and `T₂/κ, T₃/κ → 0` give `T₁ + T₂ + T₃ ≤ κ/2` eventually;
* `tendsto_zero_of_le_rpow`, `tendsto_zero_of_abs_le_rpow`: `|r| ≤ C L^{-b}`, `b > 0`, gives `r → 0`;
* `tendsto_exp_mul_rpow_atTop`: `c e^{eL} L^{-a} → ∞` (`c, e > 0`);
* `tendsto_log_ratio`, `tendsto_lin_ratio`: `0 ≤ r ≤ (A + B log L)/(c e^{eL} L^{-a})` (resp. `A + B L`) gives `r → 0`.
-/

namespace GaussianLean

open Real Filter Topology

/-! ## Generic budget -/

/-- The budget from the three ratios. -/
theorem budget_of_ratios {ι : Type*} {l : Filter ι} {T₁ T₂ T₃ κ : ι → ℝ} (hκ : ∀ᶠ k in l, 0 < κ k)
    (h1 : ∀ᶠ k in l, T₁ k ≤ κ k / 4) (h2 : Tendsto (fun k => T₂ k / κ k) l (𝓝 0))
    (h3 : Tendsto (fun k => T₃ k / κ k) l (𝓝 0)) : ∀ᶠ k in l, T₁ k + T₂ k + T₃ k ≤ κ k / 2 := by
  have e2 := h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8))
  have e3 := h3.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8))
  filter_upwards [hκ, h1, e2, e3] with k hk a1 a2 a3
  rw [div_lt_iff₀ hk] at a2 a3
  linarith

/-- `r → 0` when `0 ≤ r ≤ C L^{-b}`, `b > 0`, `L → ∞`. -/
theorem tendsto_zero_of_le_rpow {ι : Type*} {l : Filter ι} {L r : ι → ℝ} (hL : Tendsto L l atTop) {b C : ℝ}
    (hb : 0 < b) (h0 : ∀ᶠ k in l, 0 ≤ r k) (hr : ∀ᶠ k in l, r k ≤ C * L k ^ (-b)) : Tendsto r l (𝓝 0) := by
  have : Tendsto (fun k => C * L k ^ (-b)) l (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hb).comp hL).const_mul C
  exact squeeze_zero' h0 hr this

/-- `|r| → 0` version. -/
theorem tendsto_zero_of_abs_le_rpow {ι : Type*} {l : Filter ι} {L r : ι → ℝ} (hL : Tendsto L l atTop) {b C : ℝ}
    (hb : 0 < b) (hr : ∀ᶠ k in l, |r k| ≤ C * L k ^ (-b)) : Tendsto r l (𝓝 0) := by
  have : Tendsto (fun k => C * L k ^ (-b)) l (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hb).comp hL).const_mul C
  exact squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hr) this

/-- `c e^{eL} L^{-a} → ∞` for `c, e > 0`. -/
theorem tendsto_exp_mul_rpow_atTop {ι : Type*} {l : Filter ι} {L : ι → ℝ} (hL : Tendsto L l atTop) {c e a : ℝ}
    (hc : 0 < c) (he : 0 < e) : Tendsto (fun k => c * exp (e * L k) * L k ^ (-a)) l atTop := by
  have h0 : Tendsto (fun x : ℝ => x ^ a * exp (-e * x)) atTop (𝓝 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a e he
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < x ^ a * exp (-e * x) := by
    filter_upwards [eventually_gt_atTop 0] with x hx; positivity
  have h1 : Tendsto (fun x : ℝ => (x ^ a * exp (-e * x))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨h0, hpos⟩)
  have h2 : Tendsto (fun x : ℝ => c * (x ^ a * exp (-e * x))⁻¹) atTop atTop := h1.const_mul_atTop hc
  refine (h2.comp hL).congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with k hk
  simp only [Function.comp]
  rw [mul_inv, ← exp_neg, rpow_neg hk.le]; ring_nf

/-- `log 𝒩 = o(κ)`: if `0 ≤ r ≤ (A + B log L)/(c e^{eL} L^{-a})` with `A, B ≥ 0`, `c, e > 0`, then `r → 0`. -/
theorem tendsto_log_ratio {ι : Type*} {l : Filter ι} {L r : ι → ℝ} (hL : Tendsto L l atTop) {A B c e a : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (he : 0 < e) (h0 : ∀ᶠ k in l, 0 ≤ r k)
    (hr : ∀ᶠ k in l, r k ≤ (A + B * Real.log (L k)) / (c * exp (e * L k) * L k ^ (-a))) : Tendsto r l (𝓝 0) := by
  have hlim : Tendsto (fun k => (A + B) / c * (L k ^ (a + 1) * exp (-e * L k))) l (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + 1) e he).comp hL).const_mul ((A + B) / c)
  refine squeeze_zero' h0 ?_ hlim
  filter_upwards [hr, hL.eventually_ge_atTop 1] with k hk hL1
  refine hk.trans ?_
  have hLp : 0 < L k := by linarith
  have hlog : Real.log (L k) ≤ L k := (Real.log_le_sub_one_of_pos hLp).trans (by linarith)
  have hden : 0 < c * exp (e * L k) * L k ^ (-a) := by positivity
  rw [div_le_iff₀ hden]
  have e1 : (A + B) / c * (L k ^ (a + 1) * exp (-e * L k)) * (c * exp (e * L k) * L k ^ (-a)) = (A + B) * L k := by
    have h1 : exp (-e * L k) * exp (e * L k) = 1 := by rw [← exp_add]; simp
    have h2 : L k ^ (a + 1) * L k ^ (-a) = L k := by rw [← rpow_add hLp]; simp
    rw [show (A + B) / c * (L k ^ (a + 1) * exp (-e * L k)) * (c * exp (e * L k) * L k ^ (-a)) =
        (A + B) * (L k ^ (a + 1) * L k ^ (-a)) * (exp (-e * L k) * exp (e * L k)) * (c / c) by ring,
      h1, h2, div_self hc.ne']
    ring
  rw [e1]
  nlinarith [Real.log_nonneg hL1]

/-- Variant of `tendsto_log_ratio` with a linear numerator: `0 ≤ r ≤ (A + B L)/(c e^{eL} L^{-a})` gives `r → 0`. -/
theorem tendsto_lin_ratio {ι : Type*} {l : Filter ι} {L r : ι → ℝ} (hL : Tendsto L l atTop) {A B c e a : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (he : 0 < e) (h0 : ∀ᶠ k in l, 0 ≤ r k)
    (hr : ∀ᶠ k in l, r k ≤ (A + B * L k) / (c * exp (e * L k) * L k ^ (-a))) : Tendsto r l (𝓝 0) := by
  have hlim : Tendsto (fun k => (A + B) / c * (L k ^ (a + 1) * exp (-e * L k))) l (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + 1) e he).comp hL).const_mul ((A + B) / c)
  refine squeeze_zero' h0 ?_ hlim
  filter_upwards [hr, hL.eventually_ge_atTop 1] with k hk hL1
  refine hk.trans ?_
  have hLp : 0 < L k := by linarith
  have hden : 0 < c * exp (e * L k) * L k ^ (-a) := by positivity
  rw [div_le_iff₀ hden]
  have h1 : exp (-e * L k) * exp (e * L k) = 1 := by rw [← exp_add]; simp
  have h2 : L k ^ (a + 1) * L k ^ (-a) = L k := by rw [← rpow_add hLp]; simp
  rw [show (A + B) / c * (L k ^ (a + 1) * exp (-e * L k)) * (c * exp (e * L k) * L k ^ (-a)) =
      (A + B) * (L k ^ (a + 1) * L k ^ (-a)) * (exp (-e * L k) * exp (e * L k)) * (c / c) by ring,
    h1, h2, div_self hc.ne']
  nlinarith


end GaussianLean
