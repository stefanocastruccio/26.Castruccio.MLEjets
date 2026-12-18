import GaussianLean.Lattice.RadialOrders

/-!
# Rate of the increment variance `δ_Y(r)` of a stationary field (`lem:quadleak`(II) of the MLE-jets paper)

For a spectral density `f` with `0 ≤ f ≤ C(1+|ω|)^{-p}`, `p > d` (`p = 2β`), the increment bound
`δ(r) = ∫ min(4, r²|ω|²) f(ω) dω` satisfies, for `0 < r ≤ 1`,
`δ(r) ≤ K r^{min(p-d, 2)} {1 + log(1/r)}^{1{p-d=2}}`
("splitting at `|ω| = 1/r`"). The three cases:
* `p - d < 2` (`deltaRate_lt`): scaling `ω = u/r`, `∫ min(4,|u|²)|u|^{-p} du < ∞`;
* `p - d > 2` (`deltaRate_gt`): `min(4, r²|ω|²) ≤ r²|ω|²`, `∫|ω|²(1+|ω|)^{-p} < ∞`;
* `p - d = 2` (`deltaRate_eq`): split at `|ω| = 1/r`, the critical ball integral `∫_{|ω|<R}(1+|ω|)^{-d} ≤ K(1+log R)`
  and the tail `∫_{|ω|>R/2}(1+|ω|)^{-d-2} ≤ C R^{-2}`.
`deltaRate` collects them.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Metric Set Real
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The scale-free profile `g(u) = min(4,|u|²)|u|^{-p}`. -/
def deltaProfile (p : ℝ) (u : E) : ℝ := min 4 (‖u‖ ^ 2) * ‖u‖ ^ (-p)

lemma deltaProfile_nonneg (p : ℝ) (u : E) : 0 ≤ deltaProfile p u :=
  mul_nonneg (le_min (by norm_num) (by positivity)) (by positivity)

lemma measurable_deltaProfile (p : ℝ) : Measurable (deltaProfile (E := E) p) := by
  unfold deltaProfile
  exact (measurable_const.min (measurable_norm.pow_const 2)).mul (measurable_norm.pow_const _)

/-- `g = min(4,|u|²)|u|^{-p}` is integrable when `d < p < d + 2`. -/
lemma integrable_deltaProfile {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p)
    (hp2 : p < Module.finrank ℝ E + 2) : Integrable (deltaProfile (E := E) p) μ := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hmeas := (measurable_deltaProfile (E := E) p).aestronglyMeasurable (μ := μ)
  have hball : IntegrableOn (deltaProfile (E := E) p) (ball 0 1) μ := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := p - 2) hd (by linarith) ?_ hmeas
    refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_of_nonneg (deltaProfile_nonneg p u), one_mul]
    unfold deltaProfile
    rcases eq_or_ne u 0 with rfl | hu
    · have h0 : min (4:ℝ) (‖(0:E)‖ ^ 2) = 0 := by simp
      rw [h0, zero_mul]; exact Real.rpow_nonneg (norm_nonneg _) _
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    calc min 4 (‖u‖ ^ 2) * ‖u‖ ^ (-p) ≤ ‖u‖ ^ 2 * ‖u‖ ^ (-p) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ‖u‖ ^ (-(p - 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hn]; congr 1; push_cast; ring
  have hcompl : IntegrableOn (deltaProfile (E := E) p) (ball 0 1)ᶜ μ := by
    have hI : Integrable (fun u : E => 4 * 2 ^ p * (1 + ‖u‖) ^ (-p)) μ :=
      (integrable_one_add_norm hp).const_mul _
    refine (hI.integrableOn).mono' hmeas.restrict ?_
    refine (ae_restrict_iff' measurableSet_ball.compl).2 (Filter.Eventually.of_forall fun u hu => ?_)
    have h1 : 1 ≤ ‖u‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hu
    have hn : 0 < ‖u‖ := by linarith
    rw [Real.norm_of_nonneg (deltaProfile_nonneg p u)]
    unfold deltaProfile
    have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
    have h2 : (1 + ‖u‖) ^ (-p) * 2 ^ p ≥ ‖u‖ ^ (-p) := by
      have : (1 + ‖u‖) ≤ 2 * ‖u‖ := by linarith
      have hle : (2 * ‖u‖) ^ (-p) ≤ (1 + ‖u‖) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) this (by linarith)
      rw [Real.mul_rpow (by norm_num) hn.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hle
      have h2p : 0 < (2 : ℝ) ^ p := by positivity
      calc ‖u‖ ^ (-p) = ((2 : ℝ) ^ p)⁻¹ * ‖u‖ ^ (-p) * 2 ^ p := by field_simp
        _ ≤ (1 + ‖u‖) ^ (-p) * 2 ^ p := mul_le_mul_of_nonneg_right hle h2p.le
    calc min 4 (‖u‖ ^ 2) * ‖u‖ ^ (-p) ≤ 4 * ‖u‖ ^ (-p) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ 4 * ((1 + ‖u‖) ^ (-p) * 2 ^ p) := by gcongr
      _ = 4 * 2 ^ p * (1 + ‖u‖) ^ (-p) := by ring
  have := hball.union hcompl
  rwa [union_compl_self, integrableOn_univ] at this

/-- **Scaling**: `∫ min(4, r²|ω|²)|ω|^{-p} dω = r^{p-d} ∫ g`, `r > 0`. -/
lemma integral_delta_scaled {p r : ℝ} (hr : 0 < r) :
    ∫ ω, min 4 (‖ω‖ ^ 2 * r ^ 2) * ‖ω‖ ^ (-p) ∂μ =
      r ^ (p - Module.finrank ℝ E) * ∫ u, deltaProfile (E := E) p u ∂μ := by
  have hpt : ∀ ω : E, min 4 (‖ω‖ ^ 2 * r ^ 2) * ‖ω‖ ^ (-p) = r ^ p * deltaProfile p (r • ω) := by
    intro ω
    unfold deltaProfile
    rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _),
      Real.rpow_neg hr.le]
    have : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr p).ne'
    rw [mul_pow]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg μ (deltaProfile (E := E) p) r (hR := hr.le),
    smul_eq_mul, ← mul_assoc, Real.rpow_sub hr, Real.rpow_natCast, div_eq_mul_inv]

/-- Pointwise: `(1+|ω|)^{-p} ≤ |ω|^{-p}` times the weight (`ω = 0` gives `0` on both sides). -/
lemma delta_pointwise_lt {p C r : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) {f : E → ℝ≥0}
    (hfb : ∀ ω, (f ω : ℝ) ≤ C * (1 + ‖ω‖) ^ (-p)) (ω : E) :
    (f ω : ℝ) * min 4 (‖ω‖ ^ 2 * r ^ 2) ≤ C * (min 4 (‖ω‖ ^ 2 * r ^ 2) * ‖ω‖ ^ (-p)) := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  have hn : 0 < ‖ω‖ := norm_pos_iff.2 hω
  have hm : 0 ≤ min 4 (‖ω‖ ^ 2 * r ^ 2) := le_min (by norm_num) (by positivity)
  have : (1 + ‖ω‖) ^ (-p) ≤ ‖ω‖ ^ (-p) := Real.rpow_le_rpow_of_nonpos hn (by linarith) (by linarith)
  calc (f ω : ℝ) * min 4 (‖ω‖ ^ 2 * r ^ 2) ≤ C * (1 + ‖ω‖) ^ (-p) * min 4 (‖ω‖ ^ 2 * r ^ 2) :=
        mul_le_mul_of_nonneg_right (hfb ω) hm
    _ ≤ C * ‖ω‖ ^ (-p) * min 4 (‖ω‖ ^ 2 * r ^ 2) := by gcongr
    _ = _ := by ring

/-- The weighted integrand is integrable: it is at most `4C(1+|ω|)^{-p}`, `p > d`. -/
lemma integrable_delta_weighted {p C r : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p) {f : E → ℝ≥0}
    (hf : Measurable f) (hfb : ∀ ω, (f ω : ℝ) ≤ C * (1 + ‖ω‖) ^ (-p)) :
    Integrable (fun ω : E => (f ω : ℝ) * min 4 (‖ω‖ ^ 2 * r ^ 2)) μ := by
  refine ((integrable_one_add_norm hp).const_mul (4 * C)).mono'
    ((hf.coe_nnreal_real.mul (measurable_const.min ((measurable_norm.pow_const 2).mul
      measurable_const))).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
  have hm0 : 0 ≤ min 4 (‖ω‖ ^ 2 * r ^ 2) := le_min (by norm_num) (by positivity)
  rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) hm0)]
  calc (f ω : ℝ) * min 4 (‖ω‖ ^ 2 * r ^ 2) ≤ (f ω : ℝ) * 4 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (NNReal.coe_nonneg _)
    _ ≤ C * (1 + ‖ω‖) ^ (-p) * 4 := mul_le_mul_of_nonneg_right (hfb ω) (by norm_num)
    _ = _ := by ring

/-- **Case `p - d < 2`**: `δ(r) ≤ (C∫g) r^{p-d}` for every `r > 0`. -/
theorem deltaRate_lt {p C : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p) (hp2 : p < Module.finrank ℝ E + 2)
    (hC : 0 ≤ C) {f : E → ℝ≥0} (hf : Measurable f) (hfb : ∀ ω, (f ω : ℝ) ≤ C * (1 + ‖ω‖) ^ (-p))
    {r : ℝ} (hr : 0 < r) :
    ∫ ω, (f ω : ℝ) * min 4 (‖ω‖ ^ 2 * r ^ 2) ∂μ ≤
      (C * ∫ u, deltaProfile (E := E) p u ∂μ) * r ^ (p - Module.finrank ℝ E) := by
  have hp0 : 0 ≤ p := le_trans (Nat.cast_nonneg _) hp.le
  have hI : Integrable (fun ω : E => min 4 (‖ω‖ ^ 2 * r ^ 2) * ‖ω‖ ^ (-p)) μ := by
    have hpt : (fun ω : E => min 4 (‖ω‖ ^ 2 * r ^ 2) * ‖ω‖ ^ (-p)) =
        fun ω => r ^ p * deltaProfile p (r • ω) := by
      funext ω
      unfold deltaProfile
      rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _),
        Real.rpow_neg hr.le, mul_pow]
      have : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr p).ne'
      field_simp
    rw [hpt]
    exact ((integrable_deltaProfile μ hp hp2).comp_smul hr.ne').const_mul _
  calc ∫ ω, (f ω : ℝ) * min 4 (‖ω‖ ^ 2 * r ^ 2) ∂μ
      ≤ ∫ ω, C * (min 4 (‖ω‖ ^ 2 * r ^ 2) * ‖ω‖ ^ (-p)) ∂μ :=
        integral_mono (integrable_delta_weighted μ hp hf hfb) (hI.const_mul C)
          (delta_pointwise_lt hp0 hC hfb)
    _ = _ := by rw [integral_const_mul, integral_delta_scaled μ hr]; ring

/-- **Case `p - d > 2`**: `δ(r) ≤ (C∫(1+|ω|)^{-(p-2)}) r²`. -/
theorem deltaRate_gt {p C : ℝ} (hp2 : (Module.finrank ℝ E : ℝ) + 2 < p)
    (hC : 0 ≤ C) {f : E → ℝ≥0} (hf : Measurable f) (hfb : ∀ ω, (f ω : ℝ) ≤ C * (1 + ‖ω‖) ^ (-p))
    (r : ℝ) :
    ∫ ω, (f ω : ℝ) * min 4 (‖ω‖ ^ 2 * r ^ 2) ∂μ ≤
      (C * ∫ u : E, (1 + ‖u‖) ^ (-(p - 2)) ∂μ) * r ^ (2 : ℝ) := by
  have hp : (Module.finrank ℝ E : ℝ) < p := by linarith
  have hI : Integrable (fun u : E => (1 + ‖u‖) ^ (-(p - 2))) μ := integrable_one_add_norm (by linarith)
  calc ∫ ω, (f ω : ℝ) * min 4 (‖ω‖ ^ 2 * r ^ 2) ∂μ
      ≤ ∫ ω, C * r ^ (2 : ℝ) * (1 + ‖ω‖) ^ (-(p - 2)) ∂μ := by
        refine integral_mono (integrable_delta_weighted μ hp hf hfb) (hI.const_mul _) fun ω => ?_
        have h1 : 0 < 1 + ‖ω‖ := by positivity
        have hsq : ‖ω‖ ^ 2 ≤ (1 + ‖ω‖) ^ 2 := by nlinarith [norm_nonneg ω]
        have hid : (1 + ‖ω‖) ^ 2 * (1 + ‖ω‖) ^ (-p) = (1 + ‖ω‖) ^ (-(p - 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add h1]; congr 1; push_cast; ring
        calc (f ω : ℝ) * min 4 (‖ω‖ ^ 2 * r ^ 2) ≤ C * (1 + ‖ω‖) ^ (-p) * (‖ω‖ ^ 2 * r ^ 2) :=
              mul_le_mul (hfb ω) (min_le_right _ _) (le_min (by norm_num) (by positivity))
                (by positivity)
          _ ≤ C * (1 + ‖ω‖) ^ (-p) * ((1 + ‖ω‖) ^ 2 * r ^ 2) := by gcongr
          _ = C * r ^ 2 * ((1 + ‖ω‖) ^ 2 * (1 + ‖ω‖) ^ (-p)) := by ring
          _ = C * r ^ (2 : ℝ) * (1 + ‖ω‖) ^ (-(p - 2)) := by rw [hid, Real.rpow_two]
    _ = _ := by rw [integral_const_mul]; ring

/-- **Case `p - d = 2`** (critical): for `0 < r ≤ 1`,
`δ(r) ≤ C(K_b + 8d|B₁|) r²{1 + log(1/r)}`, `K_b = max(|B₁|, d|B₁|)`. -/
theorem deltaRate_eq {p C : ℝ} (hpe : p = Module.finrank ℝ E + 2)
    (hC : 0 ≤ C) {f : E → ℝ≥0} (hf : Measurable f) (hfb : ∀ ω, (f ω : ℝ) ≤ C * (1 + ‖ω‖) ^ (-p))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∫ ω, (f ω : ℝ) * min 4 (‖ω‖ ^ 2 * r ^ 2) ∂μ ≤
      C * (max (μ.real (ball (0 : E) 1)) (Module.finrank ℝ E * μ.real (ball (0 : E) 1)) +
        8 * Module.finrank ℝ E * μ.real (ball (0 : E) 1)) * r ^ (2 : ℝ) * (1 + Real.log (1 / r)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ) with hd
  set V := μ.real (ball (0 : E) 1)
  set Kb := max V (d * V)
  have hV : 0 ≤ V := measureReal_nonneg
  have hKb : 0 ≤ Kb := le_max_of_le_left hV
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hp : d < p := by linarith
  set R : ℝ := 1 / r with hRdef
  have hR1 : 1 ≤ R := by rw [hRdef, le_div_iff₀ hr]; linarith
  have hR0 : 0 < R := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR1
  set φ : E → ℝ := fun ω => (f ω : ℝ) * min 4 (‖ω‖ ^ 2 * r ^ 2) with hφ
  have hint : Integrable φ μ := integrable_delta_weighted μ hp hf hfb
  have hφ0 : ∀ ω, 0 ≤ φ ω := fun ω => mul_nonneg (NNReal.coe_nonneg _) (le_min (by norm_num) (by positivity))
  rw [← integral_add_compl (measurableSet_ball (x := (0 : E)) (ε := R)) hint]
  -- inner part
  have hcontd : Continuous fun x : E => (1 + ‖x‖) ^ (-d) :=
    (continuous_const.add continuous_norm).rpow_const fun x =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖).ne'
  have hcontp : Continuous fun x : E => (1 + ‖x‖) ^ (-p) :=
    (continuous_const.add continuous_norm).rpow_const fun x =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖).ne'
  have hin : ∫ ω in ball (0 : E) R, φ ω ∂μ ≤ C * r ^ 2 * (Kb * (1 + Real.log R)) := by
    have hIb : IntegrableOn (fun x : E => (1 + ‖x‖) ^ (-d)) (ball (0 : E) R) μ :=
      (hcontd.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set
        ball_subset_closedBall
    calc ∫ ω in ball (0 : E) R, φ ω ∂μ ≤ ∫ ω in ball (0 : E) R, C * r ^ 2 * (1 + ‖ω‖) ^ (-d) ∂μ := by
          refine setIntegral_mono hint.integrableOn (hIb.const_mul _) fun ω => ?_
          have h1 : 0 < 1 + ‖ω‖ := by positivity
          have hsq : ‖ω‖ ^ 2 ≤ (1 + ‖ω‖) ^ 2 := by nlinarith [norm_nonneg ω]
          have hid : (1 + ‖ω‖) ^ 2 * (1 + ‖ω‖) ^ (-p) = (1 + ‖ω‖) ^ (-d) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add h1, hpe]; congr 1; push_cast; ring
          calc φ ω ≤ C * (1 + ‖ω‖) ^ (-p) * (‖ω‖ ^ 2 * r ^ 2) :=
                mul_le_mul (hfb ω) (min_le_right _ _) (le_min (by norm_num) (by positivity))
                  (by positivity)
            _ ≤ C * (1 + ‖ω‖) ^ (-p) * ((1 + ‖ω‖) ^ 2 * r ^ 2) := by gcongr
            _ = C * r ^ 2 * ((1 + ‖ω‖) ^ 2 * (1 + ‖ω‖) ^ (-p)) := by ring
            _ = _ := by rw [hid]
      _ = C * r ^ 2 * ∫ ω in ball (0 : E) R, (1 + ‖ω‖) ^ (-d) ∂μ := integral_const_mul _ _
      _ ≤ C * r ^ 2 * (Kb * (1 + Real.log R)) := by
          gcongr
          rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => by positivity)
            hcontd.aestronglyMeasurable]
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_ball_inv_dim_le μ hR1)
  -- tail part
  have htail : ∫ ω in (ball (0 : E) R)ᶜ, φ ω ∂μ ≤ 4 * C * (d * V * ((R / 2) ^ (d - p) / (p - d))) := by
    have hIp : Integrable (fun x : E => (1 + ‖x‖) ^ (-p)) μ := integrable_one_add_norm hp
    calc ∫ ω in (ball (0 : E) R)ᶜ, φ ω ∂μ ≤ ∫ ω in (ball (0 : E) R)ᶜ, 4 * C * (1 + ‖ω‖) ^ (-p) ∂μ := by
          refine setIntegral_mono hint.integrableOn (hIp.integrableOn.const_mul _) fun ω => ?_
          calc φ ω ≤ (f ω : ℝ) * 4 := mul_le_mul_of_nonneg_left (min_le_left _ _) (NNReal.coe_nonneg _)
            _ ≤ C * (1 + ‖ω‖) ^ (-p) * 4 := mul_le_mul_of_nonneg_right (hfb ω) (by norm_num)
            _ = _ := by ring
      _ = 4 * C * ∫ ω in (ball (0 : E) R)ᶜ, (1 + ‖ω‖) ^ (-p) ∂μ := integral_const_mul _ _
      _ ≤ 4 * C * (d * V * ((R / 2) ^ (d - p) / (p - d))) := by
          gcongr
          rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => by positivity)
            hcontp.aestronglyMeasurable]
          refine ENNReal.toReal_le_of_le_ofReal (by
            have : 0 < p - d := by linarith
            positivity) (le_trans (lintegral_mono_set ?_) (lintegral_tail_rpow_le μ hp (by positivity)))
          intro x hx
          have : R ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hx
          show R / 2 < ‖x‖
          linarith
  -- combine
  have hRr : (R / 2) ^ (d - p) / (p - d) = 2 * r ^ (2 : ℝ) := by
    have hdp : d - p = -2 := by rw [hpe]; ring
    have hpd : p - d = 2 := by rw [hpe]; ring
    rw [hdp, hpd, Real.rpow_neg (by positivity), Real.rpow_two, Real.rpow_two, hRdef]
    field_simp
  rw [hRr] at htail
  have hr2 : r ^ (2 : ℝ) = r ^ 2 := Real.rpow_two r
  rw [hr2] at htail ⊢
  have hr2p : 0 ≤ r ^ 2 := by positivity
  have h8 : 0 ≤ C * (8 * d * V) * r ^ 2 := by positivity
  calc _ ≤ C * r ^ 2 * (Kb * (1 + Real.log R)) + 4 * C * (d * V * (2 * r ^ 2)) := add_le_add hin htail
    _ = C * Kb * r ^ 2 * (1 + Real.log R) + C * (8 * d * V) * r ^ 2 * 1 := by ring
    _ ≤ C * Kb * r ^ 2 * (1 + Real.log R) + C * (8 * d * V) * r ^ 2 * (1 + Real.log R) := by
        gcongr; linarith
    _ = _ := by ring

/-- **The rate of `δ`** (all three cases): for `f ≤ C(1+|ω|)^{-p}`, `p > d`, there is `K` with
`δ(r) = ∫ min(4, r²|ω|²) f ≤ K r^{min(p-d,2)}{1 + log(1/r)}^{1{p-d=2}}` for `0 < r ≤ 1`. -/
theorem deltaRate {p C : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p) (hC : 0 ≤ C) {f : E → ℝ≥0}
    (hf : Measurable f) (hfb : ∀ ω, (f ω : ℝ) ≤ C * (1 + ‖ω‖) ^ (-p)) :
    ∃ K : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∫ ω, min 4 (‖ω‖ ^ 2 * r ^ 2) ∂(μ.withDensity fun ω => (f ω : ℝ≥0∞)) ≤
        K * r ^ (min (p - Module.finrank ℝ E) 2) *
          (if p - Module.finrank ℝ E = 2 then 1 + Real.log (1 / r) else 1) := by
  have hw : ∀ r : ℝ, ∫ ω, min 4 (‖ω‖ ^ 2 * r ^ 2) ∂(μ.withDensity fun ω => (f ω : ℝ≥0∞)) =
      ∫ ω, (f ω : ℝ) * min 4 (‖ω‖ ^ 2 * r ^ 2) ∂μ := fun r => by
    rw [integral_withDensity_eq_integral_smul hf]; rfl
  rcases lt_trichotomy (p - Module.finrank ℝ E) 2 with hlt | heq | hgt
  · refine ⟨C * ∫ u, deltaProfile (E := E) p u ∂μ, fun r hr _ => ?_⟩
    rw [hw, min_eq_left hlt.le, ite_eq_right_of_eq_false _ _ (eq_false hlt.ne), mul_one]
    exact deltaRate_lt μ hp (by linarith) hC hf hfb hr
  · refine ⟨C * (max (μ.real (ball (0 : E) 1)) (Module.finrank ℝ E * μ.real (ball (0 : E) 1)) +
        8 * Module.finrank ℝ E * μ.real (ball (0 : E) 1)), fun r hr hr1 => ?_⟩
    rw [hw, heq, min_self, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact deltaRate_eq μ (by linarith) hC hf hfb hr hr1
  · refine ⟨C * ∫ u : E, (1 + ‖u‖) ^ (-(p - 2)) ∂μ, fun r _ _ => ?_⟩
    rw [hw, min_eq_right hgt.le, ite_eq_right_of_eq_false _ _ (eq_false hgt.ne'), mul_one]
    exact deltaRate_gt μ (by linarith) hC hf hfb r

end GaussianLean
