import Mathlib
import GaussianLean.Lattice.ShellRiemannSums
import GaussianLean.Lattice.CriticalPowerSums

/-!
# Polar integrals over the unit ball and the power growth of `∑_{𝒦_N} |k|^{-s}`
(paper: `results.tex`, Theorem `thm:clt`, the formula `D_{N,jj} ∼ ½‖ẽ_j‖²(L/2π)^d N^{d-2γ_j}/(d-2γ_j)`;
Theorem `thm:unknownbeta`, the description of `G_e` in `L²(S^{d-1} × (0,1), dσ ρ^{d-1}dρ)`)

* `setIntegral_closedBall_radial`: `∫_{|u| ≤ 1} g(|u|) du = d|B₁| ∫₀¹ ρ^{d-1} g(ρ) dρ` (no integrability needed:
  both sides are Bochner integrals, from Mathlib's `integral_fun_norm_addHaar`);
* `setIntegral_closedBall_rpow`: `∫_{|u| ≤ 1} |u|^{-s} = d|B₁|/(d-s)` for `s < d`;
* `tendsto_sum_fullSet_rpow`, `tendsto_sum_freqSet_rpow`: `R^{-(d-s)} ∑_{K₀ ≤ |k| ≤ R} |k|^{-s} → (L/2π)^d |S^{d-1}|/(d-s)`
  (`½` of it over the half lattice `𝒦 = freqSet`), `0 ≤ s < d`, `|S^{d-1}| = d|B₁|`.
-/

open MeasureTheory Filter Finset Metric Set
open scoped Real Topology

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- **Polar coordinates on the unit ball** for a radial integrand. -/
theorem setIntegral_closedBall_radial (hd : 0 < d) (g : ℝ → ℝ) :
    ∫ u in closedBall (0 : Freq d) 1, g ‖u‖ =
      d * volume.real (ball (0 : Freq d) 1) * ∫ x in (0 : ℝ)..1, x ^ (d - 1) * g x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : (fun u : Freq d => (closedBall (0 : Freq d) 1).indicator (fun u => g ‖u‖) u) =
      fun u => (Iic (1 : ℝ)).indicator g ‖u‖ := by
    funext u
    by_cases hu : ‖u‖ ≤ 1
    · rw [indicator_of_mem (by simpa using hu), indicator_of_mem (by simpa using hu)]
    · rw [indicator_of_notMem (by simpa using hu), indicator_of_notMem (by simpa using hu)]
  rw [← integral_indicator measurableSet_closedBall, h1, integral_fun_norm_addHaar volume,
    finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  congr 2
  have h2 : (fun y : ℝ => y ^ (d - 1) • (Iic (1 : ℝ)).indicator g y) =
      (Iic (1 : ℝ)).indicator fun y => y ^ (d - 1) * g y := by
    funext y
    by_cases hy : y ≤ 1
    · rw [indicator_of_mem (by simpa using hy), indicator_of_mem (by simpa using hy), smul_eq_mul]
    · rw [indicator_of_notMem (by simpa using hy), indicator_of_notMem (by simpa using hy), smul_zero]
  rw [h2, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, intervalIntegral.integral_of_le zero_le_one]

/-- `∫_{|u| ≤ 1} |u|^{-s} = d|B₁|/(d-s)` for `s < d`. -/
theorem setIntegral_closedBall_rpow (hd : 0 < d) {s : ℝ} (hs : s < d) :
    ∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-s) = d * volume.real (ball (0 : Freq d) 1) / (d - s) := by
  rw [setIntegral_closedBall_radial hd (fun x => x ^ (-s))]
  have e : ∫ x in (0 : ℝ)..1, x ^ (d - 1) * x ^ (-s) = ∫ x in (0 : ℝ)..1, x ^ ((d : ℝ) - s - 1) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx0 : 0 < x := hx.1
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0, Nat.cast_sub (by omega)]
    ring_nf
  have hds : 0 < (d : ℝ) - s := by linarith
  rw [e, integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow, Real.zero_rpow hds.ne']
  field_simp; ring

/-- **`R^{-(d-s)} ∑_{K₀ ≤ |k| ≤ R} |k|^{-s} → (L/2π)^d d|B₁|/(d-s)`** along any `R_N → ∞`. -/
theorem tendsto_sum_fullSet_rpow (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀) {R : ℕ → ℝ}
    (hRp : ∀ N, 0 < R N) (hRt : Tendsto R atTop atTop) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < d) :
    Tendsto (fun N => (R N)⁻¹ ^ ((d : ℝ) - s) * ∑ m ∈ fullSet d L K₀ (R N), ‖freqPt L m‖ ^ (-s)) atTop
      (𝓝 ((L / (2 * π)) ^ d * (d * volume.real (ball (0 : Freq d) 1)) / (d - s))) := by
  have hR := riemann_ball (d := d) hd hL hK hRp hRt hs0 hs (F := fun u => ‖u‖ ^ (-s)) (A := 1) zero_le_one
    ((continuous_norm.continuousOn).rpow_const fun u hu => Or.inl (norm_ne_zero_iff.2 hu.2))
    (fun u _ => by rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
  rw [setIntegral_closedBall_rpow hd hs, ← mul_div_assoc] at hR
  refine hR.congr fun N => ?_
  have hN := inv_pos.2 (hRp N)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [norm_smul, Real.norm_of_nonneg hN.le, Real.mul_rpow hN.le (norm_nonneg _), ← mul_assoc,
    ← Real.rpow_add hN, ← sub_eq_add_neg]

/-- **The half lattice**: `R^{-(d-s)} ∑_{k ∈ 𝒦, K₀ ≤ |k| ≤ R} |k|^{-s} → ½(L/2π)^d |S^{d-1}|/(d-s)`. -/
theorem tendsto_sum_freqSet_rpow (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀) {R : ℕ → ℝ}
    (hRp : ∀ N, 0 < R N) (hRt : Tendsto R atTop atTop) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < d) :
    Tendsto (fun N => (R N)⁻¹ ^ ((d : ℝ) - s) * ∑ m ∈ freqSet d L K₀ (R N), ‖freqPt L m‖ ^ (-s)) atTop
      (𝓝 ((L / (2 * π)) ^ d * (d * volume.real (ball (0 : Freq d) 1)) / (d - s) / 2)) := by
  refine ((tendsto_sum_fullSet_rpow hd hL hK hRp hRt hs0 hs).div_const 2).congr fun N => ?_
  rw [sum_freqSet_half hL hK (fun m => by rw [freqPt_neg, norm_neg])]
  ring

end GaussianLean
