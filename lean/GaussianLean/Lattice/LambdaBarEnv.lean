import GaussianLean.Lattice.FoldingGeneral

/-!
# The logarithmic envelope `Λ̄_h` on the lattice cell

Elementary properties of `Λ̄_h(ω) = 1 + |log{h(1 + dist(ω, Λ_h^*))}|` (`LambdaBar h (dualLattice h)`) used to make it an
envelope system (`sec:unknown`, `lem:symS`, `lem:intS`):

* `continuous_LambdaBar`: continuity (`h > 0`, any set);
* `LambdaBar_add_le_one_add`: `Λ̄_h(ω+ξ) ≤ (1+|ξ|) Λ̄_h(ω)` (from `symS_envelope` and `log(1+x) ≤ x`);
* `LambdaBar_le_log`: `Λ̄_h ≤ 1 + log(1+π) + log(1/h)` on all of `ℝ^d` (`0 < h ≤ 1`);
* `LambdaBar_le_shell`: `Λ̄_h(ω) ≤ 1 + log(1+π)` when `π/(2h) ≤ |ω|_∞ ≤ π/h` (`0 < h ≤ 1`).
-/

namespace GaussianLean

open Real Filter Topology

variable {d : ℕ}

/-- `Λ̄_h` is continuous for `h > 0`. -/
lemma continuous_LambdaBar {E : Type*} [NormedAddCommGroup E] {h : ℝ} (hh : 0 < h) (S : Set E) :
    Continuous (LambdaBar h S) := by
  unfold LambdaBar
  refine continuous_const.add (Continuous.abs (Continuous.log ?_ fun ω => ?_))
  · exact continuous_const.mul (continuous_const.add (Metric.continuous_infDist_pt _))
  · have := Metric.infDist_nonneg (x := ω) (s := S); positivity

/-- **`Λ̄_h(ω+ξ) ≤ (1+|ξ|) Λ̄_h(ω)`**: growth exponent `1` (the last claim of `lem:symS` with `log(1+x) ≤ x`). -/
lemma LambdaBar_add_le_one_add {E : Type*} [NormedAddCommGroup E] {h : ℝ} (hh : 0 < h) (S : Set E) (ω ξ : E) :
    LambdaBar h S (ω + ξ) ≤ (1 + ‖ξ‖) * LambdaBar h S ω := by
  have h1 := (symS_envelope hh S ω ξ).1
  have hl : Real.log (1 + ‖ξ‖) ≤ ‖ξ‖ := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + ‖ξ‖); linarith
  have h0 := one_le_LambdaBar h S ω
  nlinarith

/-- `Λ̄_h` is `Λ_h^*`-periodic. -/
lemma LambdaBar_periodic {h : ℝ} (hh : 0 < h) (ω : Fin d → ℝ) (q : Fin d → ℤ) :
    LambdaBar h (dualLattice h) (ω + (2 * π / h) • intVec q) = LambdaBar h (dualLattice h) ω := by
  unfold LambdaBar; rw [infDist_dualLattice_periodic hh]

/-- **Global bound** (`0 < h ≤ 1`): `Λ̄_h ≤ 1 + log(1+π) + log(1/h)` everywhere. -/
lemma LambdaBar_le_log {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ω : Fin d → ℝ) :
    LambdaBar h (dualLattice h) ω ≤ 1 + Real.log (1 + π) + Real.log (1 / h) := by
  obtain ⟨p, hp⟩ := exists_rep_cell hh ω
  have e : ω = (ω - (2 * π / h) • intVec p) + (2 * π / h) • intVec p := by abel
  rw [e, LambdaBar_periodic hh, LambdaBar_eq_lamH hh hp]
  exact lamH_le_cell hh hh1 hp

/-- **Bound near the cell boundary** (`0 < h ≤ 1`): if `π/(2h) ≤ |ω|_∞ ≤ π/h` then `Λ̄_h(ω) ≤ 1 + log(1+π)`. -/
lemma LambdaBar_le_shell {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {ω : Fin d → ℝ} (hlo : π / (2 * h) ≤ ‖ω‖)
    (hhi : ‖ω‖ ≤ π / h) : LambdaBar h (dualLattice h) ω ≤ 1 + Real.log (1 + π) := by
  rw [LambdaBar_eq_lamH hh hhi]
  unfold lamH
  have hp := pi_gt_three
  have h1 : π / 2 ≤ h * ‖ω‖ := by
    have := mul_le_mul_of_nonneg_left hlo hh.le
    rwa [show h * (π / (2 * h)) = π / 2 by field_simp] at this
  have h2 : h * ‖ω‖ ≤ π := by
    have := mul_le_mul_of_nonneg_left hhi hh.le
    rwa [show h * (π / h) = π by field_simp] at this
  have hx1 : 1 ≤ h * (1 + ‖ω‖) := by nlinarith
  have hx2 : h * (1 + ‖ω‖) ≤ 1 + π := by nlinarith
  rw [abs_of_nonneg (Real.log_nonneg hx1)]
  have := Real.log_le_log (by linarith) hx2
  linarith

/-- `x^a (c + log(1/x)) → 0` as `x → 0+` (`a > 0`). -/
lemma tendsto_rpow_mul_const_add_log_inv {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun x : ℝ => x ^ a * (c + Real.log (1 / x))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ a) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    rw [Real.zero_rpow ha.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_log_mul_rpow_nhdsGT_zero ha
  have := (h1.const_mul c).sub h2
  simp only [mul_zero, sub_zero] at this
  refine this.congr fun x => ?_
  rw [one_div, Real.log_inv]; ring

end GaussianLean
