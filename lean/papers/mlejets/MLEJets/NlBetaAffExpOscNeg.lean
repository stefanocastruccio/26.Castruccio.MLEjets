import MLEJets.NlBetaAffExpOsc
import MLEJets.Constr2NoiseLogPow

/-!
# The oscillation of the field symbol `e^{s} − 1` for `v₁ ≤ 0` (`prop:nlkl`, (ID1))

Paper: `supp/part2.tex`, proof of `prop:nlkl`. For `s = v₀ + v₁(2L − log(a+|ω|²))` with `v₁ ≤ 0`, `e^{s}` grows like
`|ω|^{2|v₁|}`. With `R = (a+|ω|²)/(a+|k|²) ≤ c_aρ²` (`ρ = (1+|ω|)/(1+|k|)`, `c_a = 2(a+1)(1+1/a)`),
`e^{s(ω)−s(k)} = R^{|v₁|} ≤ c_a max(1, ρ^α)` for `2|v₁| ≤ α`, `|v₁| ≤ 1`, so

  `|g(ω) − g(k)| ≤ 2(e^{s(k)}|v₁|C_a c_a) Φ^α_k(ω)^{1/2}`,  `Φ^α_k = logWpow α k`,

which is exactly the `g₂` clause of `constr2_mixed_concrete_pow` with `B = e^{s(k)}|v₁|C_a c_a`.

* `ratio_sq_le`: `(a+|ω|²)/(a+|k|²) ≤ c_a ((1+|ω|)/(1+|k|))²`.
* **`link_expm1_logOsc_neg`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Set MLEJets.QuClose MLEJets.QuCloseC GaussianLean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The constant `c_a = 2(a+1)(1+1/a)`. -/
def ratioCa (a : ℝ) : ℝ := 2 * (a + 1) * (1 + 1 / a)

lemma one_le_ratioCa {a : ℝ} (ha : 0 < a) : 1 ≤ ratioCa a := by
  unfold ratioCa
  have : 0 < 1 / a := by positivity
  nlinarith

/-- `(a+|ω|²)(1+|k|)² ≤ c_a(1+|ω|)²(a+|k|²)`. -/
lemma ratio_sq_le {a : ℝ} (ha : 0 < a) (k ω : E) :
    (a + ‖ω‖ ^ 2) / (a + ‖k‖ ^ 2) ≤ ratioCa a * ((1 + ‖ω‖) / (1 + ‖k‖)) ^ 2 := by
  have hk : 0 < a + ‖k‖ ^ 2 := by positivity
  have hk1 : 0 < 1 + ‖k‖ := by positivity
  have hw := norm_nonneg ω
  have hkn := norm_nonneg k
  rw [div_pow, div_le_iff₀ hk, show ratioCa a * ((1 + ‖ω‖) ^ 2 / (1 + ‖k‖) ^ 2) * (a + ‖k‖ ^ 2) =
    ratioCa a * (1 + ‖ω‖) ^ 2 * (a + ‖k‖ ^ 2) / (1 + ‖k‖) ^ 2 by ring, le_div_iff₀ (by positivity)]
  have h1 : a + ‖ω‖ ^ 2 ≤ (a + 1) * (1 + ‖ω‖) ^ 2 := by nlinarith
  have h2 : (1 + ‖k‖) ^ 2 ≤ 2 * (1 + 1 / a) * (a + ‖k‖ ^ 2) := by
    have e : (1 + 1 / a) * (a + ‖k‖ ^ 2) = a + ‖k‖ ^ 2 + 1 + ‖k‖ ^ 2 / a := by field_simp; ring
    have : 0 ≤ ‖k‖ ^ 2 / a := by positivity
    rw [show 2 * (1 + 1 / a) * (a + ‖k‖ ^ 2) = 2 * ((1 + 1 / a) * (a + ‖k‖ ^ 2)) by ring, e]
    nlinarith [sq_nonneg (‖k‖ - 1)]
  calc (a + ‖ω‖ ^ 2) * (1 + ‖k‖) ^ 2 ≤ ((a + 1) * (1 + ‖ω‖) ^ 2) * (2 * (1 + 1 / a) * (a + ‖k‖ ^ 2)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by unfold ratioCa; ring

/-- **The oscillation of `e^{s} − 1` for `v₁ ≤ 0`** in the weight `Φ^α_k`: for `2|v₁| ≤ α`, `|v₁| ≤ 1`,
`|g(ω) − g(k)| ≤ 2(e^{s(k)}|v₁|C_a c_a)Φ^α_k(ω)^{1/2}`. -/
theorem link_expm1_logOsc_neg {a : ℝ} (ha : 0 < a) {v0 v1 Ln α : ℝ} (hv1 : v1 ≤ 0) (hv1α : 2 * (-v1) ≤ α)
    (hv11 : -v1 ≤ 1) (k ω : E) :
    |(Real.exp (v0 + v1 * (2 * Ln - Real.log (a + ‖ω‖ ^ 2))) - 1) -
        (Real.exp (v0 + v1 * (2 * Ln - Real.log (a + ‖k‖ ^ 2))) - 1)| ≤
      2 * (Real.exp (v0 + v1 * (2 * Ln - Real.log (a + ‖k‖ ^ 2))) * (-v1) * maternCa a * ratioCa a) *
        Real.sqrt (logWpow α k ω) := by
  set x := v0 + v1 * (2 * Ln - Real.log (a + ‖ω‖ ^ 2))
  set y := v0 + v1 * (2 * Ln - Real.log (a + ‖k‖ ^ 2))
  set t := -v1 with ht
  have ht0 : 0 ≤ t := by simp only [t]; linarith
  have hα : 0 ≤ α := by linarith
  set ρ := (1 + ‖ω‖) / (1 + ‖k‖) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hca := one_le_ratioCa ha
  have hCa : 0 ≤ maternCa a := by
    have := abs_nonneg (maternLa (d := d) a (1 + ‖k‖) k)
    have := maternLa_abs_le (d := d) ha (by positivity : (0 : ℝ) < 1 + ‖k‖) k
    have := one_le_lamE (1 + ‖k‖)⁻¹ k
    nlinarith
  have hpa : ∀ z : E, 0 < a + ‖z‖ ^ 2 := fun z => by positivity
  -- `x − y = t log R`, `R ≤ c_aρ²`
  have hxy : x - y = t * (Real.log (a + ‖ω‖ ^ 2) - Real.log (a + ‖k‖ ^ 2)) := by
    simp only [x, y, t]; ring
  have hlogR : Real.log (a + ‖ω‖ ^ 2) - Real.log (a + ‖k‖ ^ 2) ≤ Real.log (ratioCa a) + 2 * Real.log ρ := by
    have hR := ratio_sq_le (d := d) ha k ω
    calc Real.log (a + ‖ω‖ ^ 2) - Real.log (a + ‖k‖ ^ 2) = Real.log ((a + ‖ω‖ ^ 2) / (a + ‖k‖ ^ 2)) :=
          (Real.log_div (hpa ω).ne' (hpa k).ne').symm
      _ ≤ Real.log (ratioCa a * ρ ^ 2) := Real.log_le_log (div_pos (hpa ω) (hpa k)) hR
      _ = Real.log (ratioCa a) + 2 * Real.log ρ := by
          rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
  -- `e^{x−y} ≤ c_a √(1+ρ^{2α})`
  have hsq1 : 1 ≤ Real.sqrt (1 + ρ ^ (2 * α)) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; have : 0 ≤ ρ ^ (2 * α) := by positivity
    linarith
  have hexp : Real.exp (x - y) ≤ ratioCa a * Real.sqrt (1 + ρ ^ (2 * α)) := by
    have hlc : 0 ≤ Real.log (ratioCa a) := Real.log_nonneg hca
    have h1 : x - y ≤ Real.log (ratioCa a) + t * (2 * Real.log ρ) := by
      rw [hxy]
      have := mul_le_mul_of_nonneg_left hlogR ht0
      have h2 : t * Real.log (ratioCa a) ≤ Real.log (ratioCa a) := by nlinarith
      nlinarith
    have h2 : Real.exp (t * (2 * Real.log ρ)) ≤ Real.sqrt (1 + ρ ^ (2 * α)) := by
      rcases le_total (Real.log ρ) 0 with hl | hl
      · refine le_trans ?_ hsq1
        rw [Real.exp_le_one_iff]; nlinarith
      · have h3 : Real.exp (t * (2 * Real.log ρ)) ≤ Real.exp (α * Real.log ρ) :=
          Real.exp_le_exp.2 (by nlinarith)
        refine h3.trans ?_
        have e : Real.exp (α * Real.log ρ) = ρ ^ α := by
          rw [Real.rpow_def_of_pos hρ0, mul_comm]
        rw [e, Real.le_sqrt (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hρ0.le]
        norm_num
        rw [mul_comm]; linarith [Real.rpow_nonneg hρ0.le (α * 2)]
    calc Real.exp (x - y) ≤ Real.exp (Real.log (ratioCa a) + t * (2 * Real.log ρ)) := Real.exp_le_exp.2 h1
      _ = ratioCa a * Real.exp (t * (2 * Real.log ρ)) := by
          rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hmax : Real.exp (max x y) ≤ Real.exp y * (ratioCa a * Real.sqrt (1 + ρ ^ (2 * α))) := by
    have hy := Real.exp_pos y
    have hone : 1 ≤ ratioCa a * Real.sqrt (1 + ρ ^ (2 * α)) := by nlinarith
    rcases le_total x y with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]
      have : Real.exp x = Real.exp y * Real.exp (x - y) := by rw [← Real.exp_add]; ring_nf
      rw [this]; exact mul_le_mul_of_nonneg_left hexp hy.le
  have hd : |x - y| ≤ t * (2 * maternCa a * Real.sqrt (logW k ω)) := by
    rw [hxy, abs_mul, abs_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left (log_sq_osc ha k ω) ht0
  rw [sub_sub_sub_cancel_right]
  have hsplit : Real.sqrt (logWpow α k ω) = Real.sqrt (logW k ω) * Real.sqrt (1 + ρ ^ (2 * α)) := by
    unfold logWpow
    exact Real.sqrt_mul (zero_le_one.trans (MLEJets.TvClose.one_le_logW k ω)) _
  rw [hsplit]
  calc |Real.exp x - Real.exp y| ≤ Real.exp (max x y) * |x - y| := abs_exp_sub_exp_le x y
    _ ≤ (Real.exp y * (ratioCa a * Real.sqrt (1 + ρ ^ (2 * α)))) *
          (t * (2 * maternCa a * Real.sqrt (logW k ω))) :=
        mul_le_mul hmax hd (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma logW_le_logWpow (α : ℝ) (k ω : E) : logW k ω ≤ logWpow α k ω := by
  unfold logWpow
  have h1 := MLEJets.TvClose.one_le_logW k ω
  have h2 : 0 ≤ ((1 + ‖ω‖) / (1 + ‖k‖)) ^ (2 * α) := by positivity
  nlinarith

/-- **The field symbol `e^{s} − 1` in the weight `Φ^α_k`, both signs of `v₁`**: for `2|v₁| ≤ α`, `|v₁| ≤ 1`,
`|g(ω) − g(k)| ≤ 2B_kΦ^α_k(ω)^{1/2}` with `B_k = max(e^{S}, e^{s(k)})|v₁|C_a c_a`, `S = v₀ + v₁(2L − log a)`
(`link_expm1_logOsc` for `v₁ ≥ 0`, `link_expm1_logOsc_neg` for `v₁ ≤ 0`). This is the `g₂` clause of
`constr2_mixed_concrete_pow` for every point of the near region. -/
theorem link_expm1_logWpow {a : ℝ} (ha : 0 < a) {v0 v1 Ln α : ℝ} (hv1α : 2 * |v1| ≤ α) (hv11 : |v1| ≤ 1)
    (k ω : E) :
    |(Real.exp (v0 + v1 * (2 * Ln - Real.log (a + ‖ω‖ ^ 2))) - 1) -
        (Real.exp (v0 + v1 * (2 * Ln - Real.log (a + ‖k‖ ^ 2))) - 1)| ≤
      2 * (max (Real.exp (v0 + v1 * (2 * Ln - Real.log a)))
          (Real.exp (v0 + v1 * (2 * Ln - Real.log (a + ‖k‖ ^ 2)))) * |v1| * maternCa a * ratioCa a) *
        Real.sqrt (logWpow α k ω) := by
  have hCa : 0 ≤ maternCa a := by
    have := abs_nonneg (maternLa (d := d) a (1 + ‖k‖) k)
    have := maternLa_abs_le (d := d) ha (by positivity : (0 : ℝ) < 1 + ‖k‖) k
    have := one_le_lamE (1 + ‖k‖)⁻¹ k
    nlinarith
  have hca := one_le_ratioCa ha
  have hs : Real.sqrt (logW k ω) ≤ Real.sqrt (logWpow α k ω) := Real.sqrt_le_sqrt (logW_le_logWpow α k ω)
  have hs0 : 0 ≤ Real.sqrt (logW k ω) := Real.sqrt_nonneg _
  have hv := abs_nonneg v1
  rcases le_total 0 v1 with h | h
  · refine (link_expm1_logOsc (d := d) ha (v0 := v0) (Ln := Ln) h k ω).trans ?_
    rw [abs_of_nonneg h] at *
    have hm : Real.exp (v0 + v1 * (2 * Ln - Real.log a)) ≤ max (Real.exp (v0 + v1 * (2 * Ln - Real.log a)))
        (Real.exp (v0 + v1 * (2 * Ln - Real.log (a + ‖k‖ ^ 2)))) := le_max_left _ _
    have he := Real.exp_pos (v0 + v1 * (2 * Ln - Real.log a))
    calc 2 * (Real.exp (v0 + v1 * (2 * Ln - Real.log a)) * v1 * maternCa a) * Real.sqrt (logW k ω)
        ≤ 2 * (Real.exp (v0 + v1 * (2 * Ln - Real.log a)) * v1 * maternCa a * ratioCa a) *
            Real.sqrt (logW k ω) := by
          have : 0 ≤ Real.exp (v0 + v1 * (2 * Ln - Real.log a)) * v1 * maternCa a := by positivity
          have := mul_le_mul_of_nonneg_left hca this
          nlinarith
      _ ≤ _ := by gcongr
  · have hneg : -v1 = |v1| := (abs_of_nonpos h).symm
    refine (link_expm1_logOsc_neg (d := d) ha (v0 := v0) (Ln := Ln) (α := α) h (by linarith)
      (by linarith) k ω).trans ?_
    rw [hneg]
    gcongr
    exact le_max_right _ _

end MLEJets.NlBeta
