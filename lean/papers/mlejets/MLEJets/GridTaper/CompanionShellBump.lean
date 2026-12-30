import MLEJets.GridTaper.CompanionLogShellJ
/-!
# Scale-invariant shell sums with a continuous bump (toward the sharp boundary constant)
(companion paper: `appendix.tex`, Section `app:grid`, "Riemann sums", case `γ_j = d/2`)

* `tendsto_shell_bump`: for `φ` continuous, bounded, vanishing on `{|u| ≤ ρ}` (`ρ > 0`),
  `∑_{K₀ ≤ |k| ≤ R} |k|^{-d} φ(k/R) → (L/2π)^d ∫_{|u| ≤ 1} |u|^{-d} φ(u) du` as `R → ∞`.
  -/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

noncomputable section

namespace Microergodic

variable {d : ℕ} {L K₀ : ℝ}

theorem tendsto_shell_bump (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀) {R : ℕ → ℝ} (hRp : ∀ N, 0 < R N)
    (hRt : Tendsto R atTop atTop) {φ : Freq d → ℝ} (hφc : Continuous φ) {A ρ : ℝ} (hA : 0 ≤ A)
    (hρ : 0 < ρ) (hφb : ∀ u, |φ u| ≤ A) (hφ0 : ∀ u : Freq d, ‖u‖ ≤ ρ → φ u = 0) :
    Tendsto (fun N => ∑ m ∈ fullSet d L K₀ (R N), ‖freqPt L m‖ ^ (-(d : ℝ)) * φ ((R N)⁻¹ • freqPt L m))
      atTop (𝓝 ((L / (2 * π)) ^ d * ∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-(d : ℝ)) * φ u)) := by
  set F : Freq d → ℝ := fun u => ‖u‖ ^ (-(d : ℝ)) * φ u
  have hFc : ContinuousOn F (closedBall 0 2 \ {0}) :=
    ((continuous_norm.continuousOn).rpow_const fun u (hu : u ∈ closedBall (0 : Freq d) 2 \ {0}) => Or.inl (norm_ne_zero_iff.2 hu.2)).mul
      hφc.continuousOn
  have hFb : ∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |F u| ≤ (ρ ^ (-(d : ℝ)) * A) * ‖u‖ ^ (-(0 : ℝ)) := by
    intro u hu
    simp only [neg_zero, Real.rpow_zero, mul_one, F]
    by_cases hu' : ‖u‖ ≤ ρ
    · rw [hφ0 u hu', mul_zero, abs_zero]; positivity
    · push Not at hu'
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      refine mul_le_mul ?_ (hφb u) (abs_nonneg _) (by positivity)
      exact Real.rpow_le_rpow_of_nonpos hρ hu'.le (by simp)
  have hT := riemann_ball (d := d) hd hL hK hRp hRt (s := 0) le_rfl (by exact_mod_cast hd)
    (by positivity) hFc hFb
  refine hT.congr fun N => ?_
  have hN := inv_pos.2 (hRp N)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [F]
  rw [norm_smul, Real.norm_of_nonneg hN.le, Real.mul_rpow hN.le (norm_nonneg _)]
  have e : (R N)⁻¹ ^ (d : ℝ) * (R N)⁻¹ ^ (-(d : ℝ)) = 1 := by
    rw [← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero]
  calc (R N)⁻¹ ^ (d : ℝ) * ((R N)⁻¹ ^ (-(d : ℝ)) * ‖freqPt L m‖ ^ (-(d : ℝ)) * φ ((R N)⁻¹ • freqPt L m))
      = ((R N)⁻¹ ^ (d : ℝ) * (R N)⁻¹ ^ (-(d : ℝ))) * (‖freqPt L m‖ ^ (-(d : ℝ)) *
          φ ((R N)⁻¹ • freqPt L m)) := by ring
    _ = _ := by rw [e, one_mul]

/-- The sharp dyadic shell sum `∑_{k ∈ 𝒦, R/2 < |k| ≤ R} |k|^{-d} w(k̂)`. -/
def shellSum (d : ℕ) (L K₀ R : ℝ) (w : Freq d → ℝ) : ℝ :=
  ∑ m ∈ (fullSet d L K₀ R).filter (fun m => R / 2 < ‖freqPt L m‖),
    ‖freqPt L m‖ ^ (-(d : ℝ)) * w (‖freqPt L m‖⁻¹ • freqPt L m)

/-- **Upper sandwich**: if a bump `φ ≥ 0` dominates `w(û)` on the shell `{1/2 < |u| ≤ 1}`, then the sharp
shell sum is eventually below `(L/2π)^d ∫_{|u|≤1} |u|^{-d} φ + ε`. -/
theorem shellSum_upper (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀) {R : ℕ → ℝ} (hRp : ∀ N, 0 < R N)
    (hRt : Tendsto R atTop atTop) {w φ : Freq d → ℝ} (hφc : Continuous φ) {A ρ : ℝ} (hA : 0 ≤ A)
    (hρ : 0 < ρ) (hφb : ∀ u, |φ u| ≤ A) (hφ0 : ∀ u : Freq d, ‖u‖ ≤ ρ → φ u = 0) (hφn : ∀ u, 0 ≤ φ u)
    (hφw : ∀ u : Freq d, 1 / 2 < ‖u‖ → ‖u‖ ≤ 1 → w (‖u‖⁻¹ • u) ≤ φ u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, shellSum d L K₀ (R N) w <
      (L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-(d : ℝ)) * φ u) + ε := by
  have hT := tendsto_shell_bump hd hL hK hRp hRt hφc hA hρ hφb hφ0
  filter_upwards [hT.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with N hN
  refine lt_of_le_of_lt ?_ hN
  unfold shellSum
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun m hm => ?_
  have hRN := hRp N
  have hk := (mem_fullSet hL).1 hm
  have hm0 : 0 < ‖freqPt L m‖ := lt_of_lt_of_le hK hk.1
  have hp := Real.rpow_nonneg hm0.le (-(d : ℝ))
  split_ifs with h
  · refine mul_le_mul_of_nonneg_left ?_ hp
    have hn : ‖(R N)⁻¹ • freqPt L m‖ = ‖freqPt L m‖ / R N := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hRN).le, inv_mul_eq_div]
    have := hφw ((R N)⁻¹ • freqPt L m) (by rw [hn, lt_div_iff₀ hRN]; linarith)
      (by rw [hn, div_le_one hRN]; exact hk.2)
    rwa [normalize_smul (inv_pos.2 hRN)] at this
  · exact mul_nonneg hp (hφn _)

/-- **Lower sandwich**: if a bump `ψ` is `≤ w(û)` on the shell `{1/2 < |u| ≤ 1}` and `≤ 0` on `{|u| ≤ 1/2}`,
then the sharp shell sum is eventually above `(L/2π)^d ∫_{|u|≤1} |u|^{-d} ψ - ε`. -/
theorem shellSum_lower (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀) {R : ℕ → ℝ} (hRp : ∀ N, 0 < R N)
    (hRt : Tendsto R atTop atTop) {w ψ : Freq d → ℝ} (hψc : Continuous ψ) {A ρ : ℝ} (hA : 0 ≤ A)
    (hρ : 0 < ρ) (hψb : ∀ u, |ψ u| ≤ A) (hψ0 : ∀ u : Freq d, ‖u‖ ≤ ρ → ψ u = 0)
    (hψn : ∀ u : Freq d, ‖u‖ ≤ 1 / 2 → ψ u ≤ 0)
    (hψw : ∀ u : Freq d, 1 / 2 < ‖u‖ → ‖u‖ ≤ 1 → ψ u ≤ w (‖u‖⁻¹ • u)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, (L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-(d : ℝ)) * ψ u) - ε <
      shellSum d L K₀ (R N) w := by
  have hT := tendsto_shell_bump hd hL hK hRp hRt hψc hA hρ hψb hψ0
  filter_upwards [hT.eventually (lt_mem_nhds (sub_lt_self _ hε))] with N hN
  refine lt_of_lt_of_le hN ?_
  unfold shellSum
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun m hm => ?_
  have hRN := hRp N
  have hk := (mem_fullSet hL).1 hm
  have hm0 : 0 < ‖freqPt L m‖ := lt_of_lt_of_le hK hk.1
  have hp := Real.rpow_nonneg hm0.le (-(d : ℝ))
  have hn : ‖(R N)⁻¹ • freqPt L m‖ = ‖freqPt L m‖ / R N := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hRN).le, inv_mul_eq_div]
  split_ifs with h
  · refine mul_le_mul_of_nonneg_left ?_ hp
    have := hψw ((R N)⁻¹ • freqPt L m) (by rw [hn, lt_div_iff₀ hRN]; linarith)
      (by rw [hn, div_le_one hRN]; exact hk.2)
    rwa [normalize_smul (inv_pos.2 hRN)] at this
  · push Not at h
    exact mul_nonpos_of_nonneg_of_nonpos hp
      (hψn _ (by rw [hn, div_le_iff₀ hRN]; linarith))

end Microergodic
