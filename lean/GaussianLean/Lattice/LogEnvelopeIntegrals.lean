import Mathlib
import GaussianLean.Lattice.LogIntegrals

/-!
# Integrals of the logarithmic envelope `Λ_h` over cells (`lem:intS`, first two claims)

In any finite-dimensional real normed space `E` of dimension `d ≥ 1` with an additive Haar measure `μ`, let
`Λ_h(ω) = 1 + |log{h(1+‖ω‖)}|` and let the cells `S_h` be sandwiched between balls,
`B(0, r₀/h) ⊆ S_h ⊆ B(0, R₀/h)` (the cube `C_h = [-π/h, π/h]^d`: `r₀ = π`, `R₀ = π` for the sup norm, `R₀ = √d π` for the
Euclidean norm). Then
* `intS_one`: `c h^{-d} ≤ ∫_{S_h} Λ_h² ≤ C h^{-d}` for `0 < h ≤ 1` (`∫_{C_h} Λ̄_h² ≍ h^{-d}`; on `C_h`, `Λ̄_h = Λ_h`);
* `intS_two`: `h^d ∫_{S_h} Λ_h² (1+‖ω‖)^{-2} → 0` as `h → 0⁺` (`h^d ∫_{C_h} Λ̄_h² m_1² → 0`).
Tools: `setIntegral_closedBall_scale` (scaling of ball integrals), `setIntegral_norm_rpow_neg_half` (the integral of
`‖ω‖^{-1/2}` over `B(0,ρ)` is `ρ^{d-1/2}` times its value on the unit ball).
-/

open MeasureTheory Metric Filter Set Real
open scoped Topology

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Scaling a ball integral**: `∫_{B(0, a r)} G = a^d ∫_{B(0,r)} G(a v) dv` (`a > 0`, `d = dim E`). -/
theorem setIntegral_closedBall_scale {a : ℝ} (ha : 0 < a) (r : ℝ) (G : E → ℝ) :
    ∫ x in closedBall (0 : E) (a * r), G x ∂μ = a ^ Module.finrank ℝ E * ∫ v in closedBall (0 : E) r, G (a • v) ∂μ := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  have hc := Measure.integral_comp_smul μ ((closedBall (0 : E) (a * r)).indicator G) a
  have hfun : (fun v : E => (closedBall (0 : E) (a * r)).indicator G (a • v)) =
      (closedBall (0 : E) r).indicator fun v => G (a • v) := by
    funext v
    by_cases hv : ‖v‖ ≤ r
    · have h1 : a • v ∈ closedBall (0 : E) (a * r) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ha.le]; exact mul_le_mul_of_nonneg_left hv ha.le
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem (mem_closedBall_zero_iff.2 hv)]
    · have h1 : a • v ∉ closedBall (0 : E) (a * r) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ha.le]; push Not at hv ⊢
        exact mul_lt_mul_of_pos_left hv ha
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
  rw [hfun] at hc
  have hpos : (0 : ℝ) < a ^ Module.finrank ℝ E := pow_pos ha _
  rw [hc, abs_of_pos (inv_pos.2 hpos), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- `‖ω‖^{-1/2}` is integrable on balls (`d ≥ 1`). -/
lemma integrableOn_norm_rpow_neg_half (hd : 1 ≤ Module.finrank ℝ E) (r : ℝ) :
    IntegrableOn (fun x : E => ‖x‖ ^ (-(1 / 2 : ℝ))) (closedBall (0 : E) r) μ := by
  have hd' : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
  have h := integrableOn_ball_of_norm_le_rpow (μ := μ) (f := fun x : E => ‖x‖ ^ (-(1 / 2 : ℝ))) (C := 1)
    (α := 1 / 2) (r := r + 1) hd (by linarith)
    (Eventually.of_forall fun x => by
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  exact h.mono_set (closedBall_subset_ball (by linarith))

/-- `∫_{B(0,ρ)} ‖ω‖^{-1/2} = ρ^{d-1/2} ∫_{B(0,1)} ‖v‖^{-1/2}` (`ρ > 0`). -/
theorem setIntegral_norm_rpow_neg_half {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x in closedBall (0 : E) ρ, ‖x‖ ^ (-(1 / 2 : ℝ)) ∂μ =
      ρ ^ ((Module.finrank ℝ E : ℝ) - 1 / 2) * ∫ v in closedBall (0 : E) 1, ‖v‖ ^ (-(1 / 2 : ℝ)) ∂μ := by
  have h := setIntegral_closedBall_scale μ hρ 1 (fun x : E => ‖x‖ ^ (-(1 / 2 : ℝ)))
  rw [mul_one] at h
  rw [h]
  have e : ∀ v : E, ‖ρ • v‖ ^ (-(1 / 2 : ℝ)) = ρ ^ (-(1 / 2 : ℝ)) * ‖v‖ ^ (-(1 / 2 : ℝ)) := by
    intro v; rw [norm_smul, Real.norm_of_nonneg hρ.le, Real.mul_rpow hρ.le (norm_nonneg _)]
  simp_rw [e]
  rw [integral_const_mul, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hρ]
  ring_nf

/-- The envelope `Λ_h(ω) = 1 + |log{h(1+‖ω‖)}|` on a general normed space. -/
noncomputable def lamE (h : ℝ) (ω : E) : ℝ := 1 + |Real.log (h * (1 + ‖ω‖))|

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma one_le_lamE (h : ℝ) (ω : E) : 1 ≤ lamE h ω := by
  unfold lamE; linarith [abs_nonneg (Real.log (h * (1 + ‖ω‖)))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On `B(0, R/h)`, `0 < h ≤ 1`: `Λ_h ≤ 1 + log(1+R) + log(1/h)`. -/
lemma lamE_le_ball {h R : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hR : 0 ≤ R) {ω : E} (hω : ‖ω‖ ≤ R / h) :
    lamE h ω ≤ 1 + Real.log (1 + R) + Real.log (1 / h) := by
  unfold lamE
  have hx0 : 0 < h * (1 + ‖ω‖) := by positivity
  have hxlo : h ≤ h * (1 + ‖ω‖) := by nlinarith [norm_nonneg ω]
  have hxhi : h * (1 + ‖ω‖) ≤ 1 + R := by
    have : h * ‖ω‖ ≤ R := by rw [le_div_iff₀ hh] at hω; linarith
    nlinarith
  have l1 : Real.log (h * (1 + ‖ω‖)) ≤ Real.log (1 + R) := Real.log_le_log hx0 hxhi
  have l2 : Real.log h ≤ Real.log (h * (1 + ‖ω‖)) := Real.log_le_log hh hxlo
  have l3 : Real.log (1 / h) = -Real.log h := by rw [one_div, Real.log_inv]
  have l4 : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have l5 : 0 ≤ Real.log (1 / h) := by rw [l3]; linarith [Real.log_nonpos hh.le hh1]
  have : |Real.log (h * (1 + ‖ω‖))| ≤ Real.log (1 + R) + Real.log (1 / h) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise bound after scaling: for `0 < ‖w‖ ≤ R`, `0 < h ≤ 1`,
`Λ_h(w/h)² = (1 + |log(h+‖w‖)|)² ≤ 2(1 + 2log(1+R))² + 32 ‖w‖^{-1/2}`. -/
lemma lamE_scaled_sq_le {h R : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {w : E} (hw0 : w ≠ 0) (hwR : ‖w‖ ≤ R) :
    lamE h (h⁻¹ • w) ^ 2 ≤ 2 * (1 + 2 * Real.log (1 + R)) ^ 2 + 32 * ‖w‖ ^ (-(1 / 2 : ℝ)) := by
  unfold lamE
  set x := ‖w‖
  have hx : 0 < x := norm_pos_iff.2 hw0
  have hR : 0 ≤ R := hx.le.trans hwR
  have e : h * (1 + ‖h⁻¹ • w‖) = h + x := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]; field_simp; rfl
  rw [e]
  have l4 : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have hlogx : |Real.log x| ≤ Real.log (1 + R) + 4 * x ^ (-(1 / 4 : ℝ)) := by
    have hq : 0 ≤ x ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hx.le _
    rcases le_total 1 x with h1 | h1
    · rw [abs_of_nonneg (Real.log_nonneg h1)]
      have := Real.log_le_log hx (by linarith : x ≤ 1 + R); linarith
    · rw [abs_of_nonpos (Real.log_nonpos hx.le h1)]
      have hb := Real.log_le_rpow_div (x := x⁻¹) (inv_nonneg.2 hx.le) (by norm_num : (0:ℝ) < 1 / 4)
      rw [Real.log_inv, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le] at hb
      linarith
  have hlog : |Real.log (h + x)| ≤ Real.log (1 + R) + |Real.log x| := by
    have a1 : Real.log (h + x) ≤ Real.log (1 + R) := Real.log_le_log (by positivity) (by linarith)
    have a2 : Real.log x ≤ Real.log (h + x) := Real.log_le_log hx (by linarith)
    exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log x)], by linarith [abs_nonneg (Real.log x)]⟩
  have hq4 : (x ^ (-(1 / 4 : ℝ))) ^ 2 = x ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hb : 1 + |Real.log (h + x)| ≤ (1 + 2 * Real.log (1 + R)) + 4 * x ^ (-(1 / 4 : ℝ)) := by linarith
  have h0 : 0 ≤ 1 + |Real.log (h + x)| := by positivity
  calc (1 + |Real.log (h + x)|) ^ 2 ≤ ((1 + 2 * Real.log (1 + R)) + 4 * x ^ (-(1 / 4 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ h0 hb 2
    _ ≤ 2 * (1 + 2 * Real.log (1 + R)) ^ 2 + 2 * (4 * x ^ (-(1 / 4 : ℝ))) ^ 2 := by
        nlinarith [sq_nonneg ((1 + 2 * Real.log (1 + R)) - 4 * x ^ (-(1 / 4 : ℝ)))]
    _ = 2 * (1 + 2 * Real.log (1 + R)) ^ 2 + 32 * x ^ (-(1 / 2 : ℝ)) := by rw [mul_pow, hq4]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_lamE_sq {h : ℝ} (hh : 0 < h) : Continuous fun ω : E => lamE h ω ^ 2 := by
  unfold lamE
  have : ∀ ω : E, h * (1 + ‖ω‖) ≠ 0 := fun ω => by positivity
  fun_prop (disch := exact this _)


/-- The constant of `intS_one`: `∫_{B(0,R)} {2(1+2log(1+R))² + 32‖w‖^{-1/2}} dw`. -/
noncomputable def intSConst (R : ℝ) : ℝ :=
  ∫ w in closedBall (0 : E) R, (2 * (1 + 2 * Real.log (1 + R)) ^ 2 + 32 * ‖w‖ ^ (-(1 / 2 : ℝ))) ∂μ

lemma integrableOn_lamE_sq {h : ℝ} (hh : 0 < h) (r : ℝ) :
    IntegrableOn (fun ω : E => lamE h ω ^ 2) (closedBall (0 : E) r) μ :=
  (continuous_lamE_sq hh).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)

/-- **`lem:intS`, first claim** (`∫_{C_h} Λ̄_h² ≍ h^{-d}`). If `B(0, r₀/h) ⊆ S_h ⊆ B(0, R₀/h)` (`0 < r₀`), then for
`0 < h ≤ 1`: `μ(B(0,1)) r₀^d h^{-d} ≤ ∫_{S_h} Λ_h² ≤ intSConst μ R₀ · h^{-d}`. -/
theorem intS_one (hd : 1 ≤ Module.finrank ℝ E) {r₀ R₀ h : ℝ} (hr₀ : 0 < r₀) (hh : 0 < h) (hh1 : h ≤ 1)
    {S : Set E} (hS : MeasurableSet S) (hin : closedBall (0 : E) (r₀ / h) ⊆ S)
    (hout : S ⊆ closedBall (0 : E) (R₀ / h)) :
    μ.real (closedBall (0 : E) 1) * r₀ ^ Module.finrank ℝ E * (h ^ Module.finrank ℝ E)⁻¹ ≤
        ∫ ω in S, lamE h ω ^ 2 ∂μ ∧
      ∫ ω in S, lamE h ω ^ 2 ∂μ ≤ intSConst μ R₀ * (h ^ Module.finrank ℝ E)⁻¹ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := Module.finrank ℝ E
  have hint := integrableOn_lamE_sq μ hh (R₀ / h)
  have hintS := hint.mono_set hout
  have hnn : ∀ ω : E, 0 ≤ lamE h ω ^ 2 := fun ω => sq_nonneg _
  constructor
  · -- lower bound
    have h1 : ∫ ω in closedBall (0 : E) (r₀ / h), (1 : ℝ) ∂μ ≤ ∫ ω in closedBall (0 : E) (r₀ / h), lamE h ω ^ 2 ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (measure_closedBall_lt_top).ne) (hintS.mono_set hin)
        measurableSet_closedBall fun ω _ => ?_
      have := one_le_lamE h ω; nlinarith
    have h2 : ∫ ω in closedBall (0 : E) (r₀ / h), lamE h ω ^ 2 ∂μ ≤ ∫ ω in S, lamE h ω ^ 2 ∂μ :=
      setIntegral_mono_set hintS (Eventually.of_forall fun ω => hnn ω) (Eventually.of_forall hin)
    have h3 : ∫ ω in closedBall (0 : E) (r₀ / h), (1 : ℝ) ∂μ =
        μ.real (closedBall (0 : E) 1) * r₀ ^ d * (h ^ d)⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.addHaar_closedBall' μ _ (by positivity),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), div_pow, Measure.real]
      ring
    linarith
  · -- upper bound
    have h1 : ∫ ω in S, lamE h ω ^ 2 ∂μ ≤ ∫ ω in closedBall (0 : E) (R₀ / h), lamE h ω ^ 2 ∂μ :=
      setIntegral_mono_set hint (Eventually.of_forall fun ω => hnn ω) (Eventually.of_forall hout)
    have e : R₀ / h = h⁻¹ * R₀ := by ring
    rw [e, setIntegral_closedBall_scale μ (inv_pos.2 hh) R₀] at h1
    have hb : ∫ v in closedBall (0 : E) R₀, lamE h (h⁻¹ • v) ^ 2 ∂μ ≤ intSConst μ R₀ := by
      unfold intSConst
      refine setIntegral_mono_ae_restrict ?_ ?_ ?_
      · exact ((continuous_lamE_sq hh).comp (continuous_const_smul h⁻¹)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R₀)
      · exact (integrableOn_const (measure_closedBall_lt_top).ne).add
          ((integrableOn_norm_rpow_neg_half μ hd R₀).const_mul 32)
      · filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae (Measure.ae_ne μ 0)]
          with w hw hw0
        exact lamE_scaled_sq_le hh hh1 hw0 (mem_closedBall_zero_iff.1 hw)
    rw [inv_pow] at h1
    have : 0 ≤ (h ^ d)⁻¹ := by positivity
    calc _ ≤ (h ^ d)⁻¹ * ∫ v in closedBall (0 : E) R₀, lamE h (h⁻¹ • v) ^ 2 ∂μ := h1
      _ ≤ (h ^ d)⁻¹ * intSConst μ R₀ := by gcongr
      _ = intSConst μ R₀ * (h ^ d)⁻¹ := by ring


/-- `((1+x)²)⁻¹ ≤ x^{-1/2}` for `x > 0`. -/
lemma inv_one_add_sq_le_rpow_neg_half {x : ℝ} (hx : 0 < x) : ((1 + x) ^ 2)⁻¹ ≤ x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hx.le]
  have h1 : x ^ (1 / 2 : ℝ) ≤ (1 + x) ^ 2 := by
    rcases le_total x 1 with h | h
    · have := Real.rpow_le_one hx.le h (by norm_num : (0:ℝ) ≤ 1 / 2); nlinarith
    · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 / 2 : ℝ) ≤ 1)
      rw [Real.rpow_one] at this; nlinarith
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _) h1

/-- `h^{1/2}(a - log h)² → 0` as `h → 0⁺`. -/
lemma tendsto_sqrt_mul_sq_sub_log (a : ℝ) :
    Tendsto (fun h : ℝ => h ^ (1 / 2 : ℝ) * (a - Real.log h) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have t0 : Tendsto (fun h : ℝ => h ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t1 := tendsto_rpow_mul_log (a := 1 / 2) (by norm_num)
  have t2 := tendsto_rpow_mul_log_sq (a := 1 / 2) (by norm_num)
  have := ((t0.const_mul (a ^ 2)).sub (t1.const_mul (2 * a))).add t2
  simp only [mul_zero, sub_zero, add_zero] at this
  refine this.congr fun h => ?_
  ring

/-- **`lem:intS`, second claim** (`h^d ∫_{C_h} Λ̄_h² m_1² → 0`). If `S_h ⊆ B(0, R₀/h)` (`R₀ > 0`, all measurable),
then `h^d ∫_{S_h} Λ_h² (1+‖ω‖)^{-2} → 0` as `h → 0⁺`. -/
theorem intS_two (hd : 1 ≤ Module.finrank ℝ E) {R₀ : ℝ} (hR₀ : 0 < R₀) (S : ℝ → Set E)
    (hS : ∀ h, MeasurableSet (S h)) (hout : ∀ h, 0 < h → S h ⊆ closedBall (0 : E) (R₀ / h)) :
    Tendsto (fun h : ℝ => h ^ Module.finrank ℝ E * ∫ ω in S h, lamE h ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹ ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := Module.finrank ℝ E
  set I1 := ∫ v in closedBall (0 : E) 1, ‖v‖ ^ (-(1 / 2 : ℝ)) ∂μ
  set a := 1 + Real.log (1 + R₀)
  have hlim := (tendsto_sqrt_mul_sq_sub_log a).const_mul (R₀ ^ ((d : ℝ) - 1 / 2) * I1)
  rw [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have : (0:ℝ) < h := hh
    exact mul_nonneg (by positivity) (setIntegral_nonneg (hS h) fun ω _ => by positivity)
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with h hh hh1
    have hh0 : (0:ℝ) < h := hh
    have hh1' : h ≤ 1 := hh1.2.le
    set L := a - Real.log h
    have hL : ∀ ω ∈ closedBall (0 : E) (R₀ / h), lamE h ω ≤ L := by
      intro ω hω
      have := lamE_le_ball hh0 hh1' hR₀.le (mem_closedBall_zero_iff.1 hω)
      rw [one_div, Real.log_inv] at this
      simp only [L, a]; linarith
    have hfg : ∀ ω ∈ closedBall (0 : E) (R₀ / h), ω ≠ 0 →
        lamE h ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹ ≤ L ^ 2 * ‖ω‖ ^ (-(1 / 2 : ℝ)) := by
      intro ω hω hω0
      have h1 := one_le_lamE h ω
      have h2 := hL ω hω
      have h3 := inv_one_add_sq_le_rpow_neg_half (norm_pos_iff.2 hω0)
      have : 0 ≤ ((1 + ‖ω‖) ^ 2)⁻¹ := by positivity
      gcongr
    have hint : IntegrableOn (fun ω : E => lamE h ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) (closedBall (0 : E) (R₀ / h)) μ := by
      refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 _) ?_
      refine ((continuous_lamE_sq hh0).mul ?_).continuousOn
      have hne : ∀ ω : E, (1 + ‖ω‖) ^ 2 ≠ 0 := fun ω => by positivity
      fun_prop (disch := exact hne _)
    have hstep1 : ∫ ω in S h, lamE h ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹ ∂μ ≤
        ∫ ω in closedBall (0 : E) (R₀ / h), lamE h ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹ ∂μ :=
      setIntegral_mono_set hint (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall (hout h hh0))
    have hstep2 : ∫ ω in closedBall (0 : E) (R₀ / h), lamE h ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹ ∂μ ≤
        ∫ ω in closedBall (0 : E) (R₀ / h), L ^ 2 * ‖ω‖ ^ (-(1 / 2 : ℝ)) ∂μ := by
      refine setIntegral_mono_ae_restrict hint ((integrableOn_norm_rpow_neg_half μ hd _).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae (Measure.ae_ne μ 0)]
        with w hw hw0
      exact hfg w hw hw0
    rw [integral_const_mul, setIntegral_norm_rpow_neg_half μ (by positivity)] at hstep2
    have hpow : h ^ d * (R₀ / h) ^ ((d : ℝ) - 1 / 2) = R₀ ^ ((d : ℝ) - 1 / 2) * h ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow hR₀.le hh0.le, ← Real.rpow_natCast h d]
      field_simp
      rw [← Real.rpow_add hh0]; ring_nf
    have hd0 : 0 ≤ h ^ d := by positivity
    calc h ^ d * ∫ ω in S h, lamE h ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹ ∂μ
        ≤ h ^ d * (L ^ 2 * ((R₀ / h) ^ ((d : ℝ) - 1 / 2) * I1)) := by gcongr; exact hstep1.trans hstep2
      _ = R₀ ^ ((d : ℝ) - 1 / 2) * I1 * (h ^ (1 / 2 : ℝ) * L ^ 2) := by
          rw [show h ^ d * (L ^ 2 * ((R₀ / h) ^ ((d : ℝ) - 1 / 2) * I1)) =
            (h ^ d * (R₀ / h) ^ ((d : ℝ) - 1 / 2)) * (L ^ 2 * I1) by ring, hpow]; ring

end GaussianLean
