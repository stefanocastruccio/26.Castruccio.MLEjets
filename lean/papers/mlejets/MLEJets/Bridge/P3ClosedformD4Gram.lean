import MLEJets.Bridge.P3MaternRangeD4Band
import MLEJets.GridTaper.TaperEff
import MLEJets.GridTaper.CompanionBoundaryUpper

/-!
# `cor:closedform`(a), Matérn range, `d = 4`: `hvar` reduced to the leading log term of `D_{N,JJ}`

`supp/part3.tex`, proof of `M-cor:closedform`(a): the spectral moment estimator is the companion's estimator, whose
`J`-th coordinate has variance `μ₀²κ_χ/D_{N,JJ}` (companion Theorem 5(a), `Microergodic.thm_grid_a_J_full`: the
limit covariance is `μ₀²κ_χ G_c⁻¹`, and `G_c` has `δ_{JJ}` in row and column `J` when `γ_J = d/2`), with
`κ_χ = L^d/(|D|eff)` (`MLEJets.TaperEff.kappaChi_eq_effTap`).

* `hvar_of_gram_lead`: if the boundary Gram diagonal has the leading log term
  `D_{N,JJ}/log(1/h) → μ₀²L⁴β²/(16π²)` (`β = p = ν + 2`), then `hvar` of `closedform_a_d4_explicit` holds for
  `var_N = μ₀²κ_χ/D_{N,JJ}`.
* `closedform_a_d4_gram`: `cor:closedform`(a) (`bound/variance → eff`) with `var_N = μ₀²κ_χ/D_{N,JJ}` and only that
  leading-log input.
* `gram_lead_iff_hvar`: conversely `hvar` forces that leading log term, so the reduction loses nothing.

The order `D_{N,JJ} ≍ log(1/h)` is proved (`Microergodic.GridModelPaper.diag_boundary_two_sided`); the exact
constant (a Riemann sum of the log-divergent integrand over dyadic shells) is what remains.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge.MaternRange

open Real Set MeasureTheory Filter Topology

namespace RangeParams

/-- `log(1/h) → ∞`. -/
lemma log_inv_h_tendsto (P : RangeParams 4) (hh0 : Tendsto P.h atTop (𝓝 0)) :
    Tendsto (fun n => Real.log (1 / P.h n)) atTop atTop := by
  have h1 : Tendsto (fun n => 1 / P.h n) atTop atTop := by
    have hpos : ∀ᶠ n in atTop, P.h n ∈ Ioi 0 := Eventually.of_forall P.hh
    have := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, hpos⟩)
    exact this.congr fun n => by simp [one_div]
  exact Real.tendsto_log_atTop.comp h1

/-- `Jband_h / {|D̄|β² log(1/h)/(16π²)} → 1`. -/
lemma Jband_div_lead (P : RangeParams 4) {V c : ℝ} (hV : 0 < V) (hc0 : 0 < c) (hc1 : c < 1)
    (hh0 : Tendsto P.h atTop (𝓝 0)) :
    Tendsto (fun n => P.Jband (V / (2 * π) ^ 4) c n /
      (V * P.pw ^ 2 * Real.log (1 / P.h n) / (16 * π ^ 2))) atTop (𝓝 1) := by
  have hcD : 0 < V / (2 * π) ^ 4 := by positivity
  set cD := V / (2 * π) ^ 4
  have hJ := P.J11_tendsto_atTop hcD hh0
  have hq := (P.Jband_div_J_tendsto hcD hc0 hc1 hh0).mul (J11_sharp_paper P hV hh0)
  simp only [mul_one] at hq
  refine hq.congr' ?_
  filter_upwards [hJ.eventually_gt_atTop 0] with n hn
  rw [div_mul_div_comm, mul_comm (P.Jband cD c n), mul_div_mul_left _ _ hn.ne']

/-- **`hvar` from the leading log term of the companion's Gram diagonal**: with `var_N = μ₀²κ_χ/D_N`,
`κ_χ = L⁴/(|D̄|eff)`, and `D_N/log(1/h) → μ₀²L⁴β²/(16π²)`, the spectral moment estimator's variance is
`{eff·Jband_h}⁻¹{1+o(1)}`. -/
theorem hvar_of_gram_lead (P : RangeParams 4) {V c m L κ eff : ℝ} (hV : 0 < V) (hc0 : 0 < c) (hc1 : c < 1)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (heff : 0 < eff) (hm : 0 < m) (hL : 0 < L)
    (hκ : κ = L ^ 4 / (V * eff)) {Dg : ℕ → ℝ}
    (hlead : Tendsto (fun n => Dg n / Real.log (1 / P.h n)) atTop
      (𝓝 (m * L ^ 4 * P.pw ^ 2 / (16 * π ^ 2)))) :
    Tendsto (fun n => m * κ / Dg n * (eff * P.Jband (V / (2 * π) ^ 4) c n)) atTop (𝓝 1) := by
  have hp := P.pw_pos
  have hpi := pi_pos
  set A := m * L ^ 4 * P.pw ^ 2 / (16 * π ^ 2)
  have hA : 0 < A := by positivity
  have hq := Jband_div_lead P hV hc0 hc1 hh0
  have hr : Tendsto (fun n => A / (Dg n / Real.log (1 / P.h n))) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := A)).div hlead hA.ne'
    rw [div_self hA.ne'] at this
    exact this
  have := hq.mul hr
  rw [mul_one] at this
  refine this.congr' ?_
  have hℓ := P.log_inv_h_tendsto hh0
  filter_upwards [hℓ.eventually_gt_atTop 0, hlead.eventually (lt_mem_nhds (half_lt_self hA))] with n hn hD
  have hDg : 0 < Dg n := by
    have := (div_pos_iff.1 (lt_trans (half_pos hA) hD)); rcases this with h | h
    · exact h.1
    · linarith [h.2]
  rw [hκ]
  simp only [A]
  field_simp

/-- **`cor:closedform`(a), Matérn range, `d = 4`, through the companion's variance**: with `var_N = μ₀²κ_χ/D_N`
(Theorem 5(a)), `κ_χ = L⁴/(|D̄|eff)`, and the leading log term `D_N/log(1/h) → μ₀²L⁴β²/(16π²)`, the bound over the
variance tends to `eff`: the taper is the only loss. -/
theorem closedform_a_d4_gram (P : RangeParams 4) {V c m L κ eff : ℝ} (hV : 0 < V) (hc0 : 0 < c) (hc1 : c < 1)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (heff : 0 < eff) (hm : 0 < m) (hL : 0 < L)
    (hκ : κ = L ^ 4 / (V * eff)) {Dg : ℕ → ℝ}
    (hlead : Tendsto (fun n => Dg n / Real.log (1 / P.h n)) atTop
      (𝓝 (m * L ^ 4 * P.pw ^ 2 / (16 * π ^ 2)))) :
    Tendsto (fun n => (P.model.withJNorm (V / (2 * π) ^ 4)).Δ n 1 ^ 2 *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 / (m * κ / Dg n)) atTop (𝓝 eff) :=
  P.closedform_a_d4_band (by positivity) hc0 hc1 hh0 heff
    (hvar_of_gram_lead P hV hc0 hc1 hh0 heff hm hL hκ hlead)

/-- **The reduction is exact**: `hvar` (with `var_N = μ₀²κ_χ/D_N`) holds iff `D_N/log(1/h) → μ₀²L⁴β²/(16π²)`. -/
theorem gram_lead_iff_hvar (P : RangeParams 4) {V c m L κ eff : ℝ} (hV : 0 < V) (hc0 : 0 < c) (hc1 : c < 1)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (heff : 0 < eff) (hm : 0 < m) (hL : 0 < L)
    (hκ : κ = L ^ 4 / (V * eff)) {Dg : ℕ → ℝ} :
    Tendsto (fun n => m * κ / Dg n * (eff * P.Jband (V / (2 * π) ^ 4) c n)) atTop (𝓝 1) ↔
      Tendsto (fun n => Dg n / Real.log (1 / P.h n)) atTop (𝓝 (m * L ^ 4 * P.pw ^ 2 / (16 * π ^ 2))) := by
  refine ⟨fun hvar => ?_, hvar_of_gram_lead P hV hc0 hc1 hh0 heff hm hL hκ⟩
  have hp := P.pw_pos
  have hpi := pi_pos
  set A := m * L ^ 4 * P.pw ^ 2 / (16 * π ^ 2)
  have hA : 0 < A := by positivity
  have hq := Jband_div_lead P hV hc0 hc1 hh0
  have := (hq.div hvar one_ne_zero).const_mul A
  rw [div_one, mul_one] at this
  refine this.congr' ?_
  filter_upwards [hq.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hvar.eventually (isOpen_ne.mem_nhds one_ne_zero), (P.log_inv_h_tendsto hh0).eventually_gt_atTop 0]
    with n hqn hvn hℓn
  have hS : 0 < V * P.pw ^ 2 * Real.log (1 / P.h n) / (16 * π ^ 2) := by positivity
  have hJ : 0 < P.Jband (V / (2 * π) ^ 4) c n := by
    have := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hqn
    exact (div_pos_iff_of_pos_right hS).1 this
  have hDg : Dg n ≠ 0 := by
    intro h0; apply hvn; rw [h0, div_zero, zero_mul]
  have hℓ : Real.log (1 / P.h n) ≠ 0 := hℓn.ne'
  rw [hκ]
  simp only [A, Pi.div_apply]
  field_simp
  rw [show V / (π ^ 4 * 2 ^ 4) = V / (2 * π) ^ 4 by ring]
  exact div_self hJ.ne'

end RangeParams

end MLEJets.Bridge.MaternRange
