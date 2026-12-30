import Mathlib
import MLEJets.Bridge.QuadContPath_53b
import MLEJets.GridTaper.CompanionShellOuter

/-!
# Continuous path, boundary coordinate `γ_j = d/2`: the sharp log constant of `D_{N,jj}`

Companion paper, Lemma `lem:G` (boundary case) and `quad-eq:DN`: `D_{N,jj} ∼ C_j log N` with
`C_j = (L/2π)^d ∫_{B₁} |u|^{-d} 1_{|u| > 1/2} ẽ_j(û)² du / (2 log 2)` (by polar coordinates `= ½(L/2π)^d‖ẽ_j‖²`).
Port of the grid argument (`GridTaper/CompanionBoundarySharpGram.lean`) to the continuous-path regressors; the
lattice parts (`tendsto_halfSum_div_log`, `tendsto_errSum_div_log`) are generic, and the regressor input is the
expansion `a_j(k) = ẽ_j(k̂)|k|^{-γ_j}(1 + o(1))` (`eta_regressor_52s`). No aliasing, so no `h|k| ≤ τ` restriction.

* **`contD_boundary_div_log_53b`**: `D_{N,jj}/log(N+1) → C_j`;
* **`contD_boundary_equiv_53b`**: along `N = h^{-a}`, `D_{N,jj} ∼ ½ e_j (L/2π)^d log N` with
  `e_j = ∫_{B₁}|u|^{-d}1_{|u|>1/2}ẽ_j(û)²du / log 2` (the hypothesis `hD1` of `cor_quad_a`);
* **`contD_zero_equiv_53b`**: along `N = h^{-a}`, `D_{N,00} ∼ ½ (d B₁)(L/2π)^d N^d/d`, `B₁ = ∫_{B₁}F₀²` (`= |B₁|`;
  the hypothesis `hD0` of `cor_quad_a`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Metric Asymptotics
open scoped Topology

namespace MLEJets.ContPathBridgeR53b

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR52y

variable {d J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ}
  {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ}

/-- The boundary log constant `C_j`. -/
noncomputable def bdConst_53b (d : ℕ) (L : ℝ) (e : Fin (J + 1) → Freq d → ℝ) (j : Fin (J + 1)) : ℝ :=
  ((L / (2 * π)) ^ d * ∫ u in closedBall (0 : Freq d) 1,
    ‖u‖ ^ (-(d : ℝ)) * ((if 1 / 2 < ‖u‖ then 1 else 0) * (e j (‖u‖⁻¹ • u) / e 0 (‖u‖⁻¹ • u)) ^ 2)) /
    (2 * Real.log 2)

/-- **Sharp boundary rate, continuous path**: `D_{N,jj}/log(N+1) → C_j` when `γ_j = d/2`. -/
theorem contD_boundary_div_log_53b (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (he_even : ∀ j y, e j (-y) = e j y)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    (j : Fin (J + 1)) (hj : γ j = d / 2) :
    Tendsto (fun N : ℕ => gramDiag (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) j / Real.log ((N : ℝ) + 1))
      atTop (𝓝 (bdConst_53b d L e j)) := by
  classical
  have ha : 0 < 2 * π / L := by positivity
  set w : Freq d → ℝ := fun y => (e j y / e 0 y) ^ 2 with hw_def
  have hwc : ContinuousOn w (sphere 0 1) :=
    ((HV.e_cont j).div (HV.e_cont 0) fun y hy => (HV.e0_pos y hy).ne').pow 2
  have hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y := fun y _ => sq_nonneg _
  have hwe : ∀ y, w (-y) = w y := fun y => by simp only [w, he_even]
  have hR : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hmain := (Microergodic.tendsto_halfSum_div_log hd hL hK hwc hw0 hwe).comp hR
  set h : ℕ → ℝ := fun N => ((N : ℝ) + 1)⁻¹ with hh_def
  have hh : Tendsto h atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp hR
  have h1h : ∀ N, 1 / h N = (N : ℝ) + 1 := fun N => by simp [h]
  obtain ⟨C, hC⟩ := contReg_C1_52y HD hχ hcs hχ0 (2 * π / L)
  obtain ⟨Me0, hMe0⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn
    ((HV.e_cont j).div (HV.e_cont 0) fun y hy => (HV.e0_pos y hy).ne')
  set Me := max Me0 0
  have hMe : 0 ≤ Me := le_max_right _ _
  set a := contReg_52s b χ (2 * π / L)
  have hpos : ∀ R : ℝ, ∀ k ∈ freqSet d L K₀ R, 0 < ‖freqPt L k‖ := fun R k hk =>
    lt_of_lt_of_le hK ((mem_freqSet hL).1 hk).2.1
  have hdir : ∀ x : Freq d, 0 < ‖x‖ → ‖x‖⁻¹ • x ∈ sphere (0 : Freq d) 1 := fun x hx => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne']
  have hE : ∀ x : Freq d, 0 < ‖x‖ → |e j (‖x‖⁻¹ • x) / e 0 (‖x‖⁻¹ • x)| ≤ Me := fun x hx => by
    have := hMe0 _ (hdir x hx)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hp : ∀ x : Freq d, ‖x‖ ^ (-(d : ℝ)) = (‖x‖ ^ (-γ j)) ^ 2 := fun x => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hj]; congr 1; push_cast; ring
  have hCa : ∀ R : ℝ, ∀ k ∈ freqSet d L K₀ R, |a k j| ≤ |C| * ‖freqPt L k‖ ^ (-γ j) := fun R k hk =>
    (hC k j (hpos R k hk)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (rpow_nonneg (norm_nonneg _) _))
  have hform : ∀ k : Fin d → ℤ, a k j ^ 2 - ‖freqPt L k‖ ^ (-(d : ℝ)) * w (‖freqPt L k‖⁻¹ • freqPt L k) =
      a k j ^ 2 - (‖freqPt L k‖ ^ (-γ j) *
        (e j (‖freqPt L k‖⁻¹ • freqPt L k) / e 0 (‖freqPt L k‖⁻¹ • freqPt L k))) ^ 2 := fun k => by
    rw [hp, mul_pow]
  have key := Microergodic.tendsto_errSum_div_log hd hL hK hh (c := 1) one_pos
    (r := fun _ k => a k j ^ 2 - ‖freqPt L k‖ ^ (-(d : ℝ)) * w (‖freqPt L k‖⁻¹ • freqPt L k))
    (A := |C| ^ 2 + Me ^ 2) (by positivity)
    (fun N k hk => by
      rw [hform, hp]
      exact Microergodic.sq_sub_sq_crude_le (rpow_nonneg (norm_nonneg _) _) (hCa _ k hk)
        (hE _ (hpos _ k hk)))
    (by
      intro δ hδ
      obtain ⟨η, hη0, hη⟩ := eta_regressor_52s HV hχ hcs hχ0 ha j
      set Q := |C| + Me + 1
      have hQ : 0 < Q := by positivity
      set δ1 := δ / Q
      have hδ1 : 0 < δ1 := by positivity
      have hfin : {k | ¬ η k ∈ ball (0 : ℝ) δ1}.Finite := Filter.eventually_cofinite.1
        (hη0.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ1))
      refine ⟨1, one_pos, hfin.toFinset, fun N k hk hkF _ => ?_⟩
      have hx := hpos _ k hk
      have hηk : |η k| < δ1 := by
        have := hkF
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not, mem_ball, Real.dist_eq,
          sub_zero] at this
        exact this
      set x := freqPt L k
      set E := e j (‖x‖⁻¹ • x) / e 0 (‖x‖⁻¹ • x)
      have hx0 : latticePt d (2 * π / L) k ≠ 0 := norm_pos_iff.1 hx
      have hak : |a k j - ‖x‖ ^ (-γ j) * E| ≤ |η k| * ‖x‖ ^ (-γ j) := by
        have := hη k hx0
        rw [show ‖x‖ ^ (-γ j) * E = profC_52s e γ j x by simp only [profC_52s, E]; ring]
        exact this
      have hpt := Microergodic.sq_sub_sq_err_le (rpow_nonneg (norm_nonneg x) (-γ j)) hak (hCa _ k hk)
        (hE x hx)
      rw [hform, hp]
      refine hpt.trans ?_
      rw [sub_self, abs_zero, add_zero]
      have hp2 : 0 ≤ (‖x‖ ^ (-γ j)) ^ 2 := sq_nonneg _
      have hs : |η k| * (|C| + Me) ≤ δ := by
        calc |η k| * (|C| + Me) ≤ δ1 * Q := by
              apply mul_le_mul hηk.le (by simp only [Q]; linarith) (by positivity) hδ1.le
          _ = δ := by simp only [δ1]; field_simp
      exact mul_le_mul_of_nonneg_right hs hp2)
  have hsum := key.add hmain
  rw [zero_add] at hsum
  refine hsum.congr fun N => ?_
  simp only [Function.comp_apply, h1h]
  rw [← add_div]
  congr 1
  simp only [gramDiag, KN_52s, Finset.sum_sub_distrib]
  ring

/-- **`hD1` of `cor_quad_a`, continuous path**: along `N = h^{-a}`, `D_{N,jj} ∼ ½ e_j (L/2π)^d log N` when
`γ_j = d/2`, with `e_j = C_j · 2 log 2/((L/2π)^d)`, i.e. `e_j = ∫_{B₁}|u|^{-d}1_{|u|>1/2}ẽ_j(û)²du / log 2`. -/
theorem contD_boundary_equiv_53b (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (he_even : ∀ j y, e j (-y) = e j y)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (j : Fin (J + 1)) (hj : γ j = d / 2) {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ}
    (hh : Tendsto h l (𝓝[>] 0)) :
    (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) j) ~[l]
      fun i => bdConst_53b d L e j * Real.log (h i ^ (-a)) := by
  -- the constant is positive: `D_{N,jj} ≥ c log(N+1)`
  obtain ⟨c, hc, hlow⟩ := diag_rate_boundary_52y HV he_even hχ hcs hχ0 hd hL hK j hj (hne j)
  have hlim := contD_boundary_div_log_53b HD HV he_even hχ hcs hχ0 hd hL hK j hj
  have hCpos : 0 < bdConst_53b d L e j := by
    have hge : c ≤ bdConst_53b d L e j := by
      refine ge_of_tendsto hlim ?_
      have hℓ : ∀ᶠ N : ℕ in atTop, 0 < Real.log ((N : ℝ) + 1) :=
        (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0
      filter_upwards [hlow, hℓ] with N hN hℓN
      rw [le_div_iff₀ hℓN]
      exact hN
    linarith
  have hNt : Tendsto (fun i => h i ^ (-a)) l atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : -a < 0)).comp hh
  have hs := hlim.comp (cutoff_tendsto_53b ha0 hh)
  -- `log(cutoff + 1)/log N → 1`
  have hlr : Tendsto (fun i => Real.log ((cutoff_53b a (h i) : ℝ) + 1) / Real.log (h i ^ (-a))) l (𝓝 1) := by
    have hr := cutoff_ratio_tendsto_53b ha0 hh
    have hlogr : Tendsto (fun i => Real.log (((cutoff_53b a (h i) : ℝ) + 1) / h i ^ (-a))) l (𝓝 0) := by
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
      rw [Real.log_one] at this
      exact this
    have h0 := (hlogr.div_atTop (Real.tendsto_log_atTop.comp hNt)).const_add 1
    rw [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [cutoff_bounds_53b ha0 hh, (Real.tendsto_log_atTop.comp hNt).eventually_gt_atTop 0]
      with i hb hℓ
    have hM : 0 < (cutoff_53b a (h i) : ℝ) + 1 := by linarith [hb.2.2.2]
    have hN : 0 < h i ^ (-a) := by linarith [hb.2.2.1]
    simp only [Function.comp_apply] at hℓ ⊢
    rw [Real.log_div hM.ne' hN.ne', sub_div, div_self hℓ.ne']
    ring
  have hprod := ((hs.mul hlr).div_const (bdConst_53b d L e j))
  rw [mul_one, div_self hCpos.ne'] at hprod
  refine isEquivalent_of_tendsto_one (hprod.congr' ?_)
  filter_upwards [(Real.tendsto_log_atTop.comp hNt).eventually_gt_atTop 0,
    (cutoff_tendsto_53b ha0 hh).eventually_ge_atTop 1] with i hℓ hc1
  have hM1 : 1 < (cutoff_53b a (h i) : ℝ) + 1 := by
    have : (1 : ℝ) ≤ cutoff_53b a (h i) := by exact_mod_cast hc1
    linarith
  have hlM : 0 < Real.log ((cutoff_53b a (h i) : ℝ) + 1) := Real.log_pos hM1
  simp only [Function.comp_apply, Pi.div_apply, contD_53b] at hℓ ⊢
  field_simp

/-- `C_j > 0` (from the lower rate `D_{N,jj} ≥ c log(N+1)`). -/
lemma bdConst_pos_53b (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (he_even : ∀ j y, e j (-y) = e j y)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) (j : Fin (J + 1)) (hj : γ j = d / 2) :
    0 < bdConst_53b d L e j := by
  obtain ⟨c, hc, hlow⟩ := diag_rate_boundary_52y HV he_even hχ hcs hχ0 hd hL hK (K₀ := K₀) j hj (hne j)
  have hlim := contD_boundary_div_log_53b HD HV he_even hχ hcs hχ0 hd hL hK (K₀ := K₀) j hj
  have hge : c ≤ bdConst_53b d L e j := by
    refine ge_of_tendsto hlim ?_
    have hℓ : ∀ᶠ N : ℕ in atTop, 0 < Real.log ((N : ℝ) + 1) :=
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0
    filter_upwards [hlow, hℓ] with N hN hℓN
    rw [le_div_iff₀ hℓN]
    exact hN
  linarith

/-- **`hD0` of `cor_quad_a`, continuous path**: along `N = h^{-a}`,
`D_{N,00} ∼ ½ (d B₁)(L/2π)^d N^d/d` with `B₁ = ∫_{B₁}F₀²` (the volume of the unit ball: `F₀ = 1` off the origin). -/
theorem contD_zero_equiv_53b (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0)) :
    (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) 0) ~[l] fun i =>
      1 / 2 * ((d : ℝ) * ∫ u in closedBall (0 : Freq d) 1, profC_52s e γ 0 u * profC_52s e γ 0 u) *
        (L / (2 * π)) ^ d * (h i ^ (-a)) ^ ((d : ℝ) - 2 * 0) / ((d : ℝ) - 2 * 0) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : 2 * γ 0 < d := by rw [HV.gamma_zero]; linarith
  refine (contD_equiv_53b HV he_even hne hχ hcs hχ0 hd hL hK ha0 hh 0 h0).congr_right
    (Eventually.of_forall fun i => ?_)
  simp only [HV.gamma_zero, mul_zero, sub_zero]
  field_simp

end MLEJets.ContPathBridgeR53b
