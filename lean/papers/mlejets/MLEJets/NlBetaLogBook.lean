import MLEJets.KLIntPaper
import MLEJets.LowerShells
import GaussianLean.Lattice.LogEnvelopeIntegrals

/-!
# `prop:nlbeta`(a): the `E_diag` bookkeeping for the logarithmic envelope

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a), *Lower bound*:

> "[…] give, with `B(v) = (v'^2_τ + v_β²)K'^d + Σ_a v_a²b_a(K')²`, `E_diag ≤ (Cτ_R² + o(1))B(v) + CR²|v|²` […]"

For the logarithmic envelope `m ≤ AΛ_K`, `Λ_K(ω) = lamE K⁻¹ ω = 1 + |log{(1+|ω|)/K}|`, and the gradient envelope
`o ≤ AΛ_K(1+|ω|)^{-1}`, the two integrals of `E_diag` over `ρ/2 ≤ |ω| ≤ 2K` are bounded by
`∫_{|ω|≤2K}Λ_K² ≤ C K^d` (`lem:intS`) and `∫_{|ω|≤2K}Λ_K²(1+|ω|)^{-2} = o(K^d)`:

* `intLam_ball_le`: `∫_{|ω|≤2K} Λ_K² ≤ C_S K^d` (`intS_one` with `h = 1/K`).
* `intLam_wsq_le`: `∫_{|ω|≤2K} Λ_K²(1+|ω|)^{-2} ≤ (1 + log 3 + log K)²|B_1|K^{d/2} + C_S K^{d-1}` (split at `√K`).
* **`intLam_wsq_ratio`**: hence `K^{-d}∫_{|ω|≤2K} Λ_K²(1+|ω|)^{-2} → 0`.
* `intLam_w1_le`, **`intLam_w1_ratio`**: the same with `(1+|ω|)^{-1}`.
* **`elat_log_le`**: `E_lat ≤ C_c(c² + A²){2∫_{|ω|≤2K}Λ_K²(1+|ω|)^{-1} + ℓ_K²|N|}`, `ℓ_K = 1 + log 3 + log K`,
  `|N| ≤ 2V_d(2r+1)(2+K+r)^{d-1}` (`latN_wpow_le`); **`elat_log_ratio`**: the bracket is `o(K^d)`.
* **`pb_lower_absorb`**: the absorption step of `lem:tv-sum`(d) with `η = ½`: if `X ≥ c₀B`, `E_lat ≤ o_L B` and
  `E_diag ≤ C_b{R²o_D + (τ_R² + ε'²)C_S}B`, then for `R` large (fixed) and `o_L, o_D, ε'` small,
  `κ{½(X − E_lat) − 2E_diag} ≥ κc₀B/8`.
* **`ediag_log_le`**: `E_diag ≤ C_bA²{R²∫_{|ω|≤2K}Λ_K²(1+|ω|)^{-2} + (τ² + ε'²)C_SK^d}`, i.e.
  `E_diag ≤ C_bA²K^d{(τ_R² + ε'²)C_S + R²o(1)}` (with `A² ≍ v_β² + …`, `B(v) ≍ A²K^d`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `∫_{|ω|≤2K} Λ_K² ≤ C_S K^d` (`lem:intS`). -/
theorem intLam_ball_le (hd : 1 ≤ d) {K : ℝ} (hK : 1 ≤ K) :
    ∫ ω in closedBall (0 : E) (2 * K), lamE K⁻¹ ω ^ 2 ≤ intSConst (volume : Measure E) 2 * K ^ d := by
  have hK0 : 0 < K := by linarith
  have hS : closedBall (0 : E) (2 / K⁻¹) = closedBall (0 : E) (2 * K) := by rw [div_inv_eq_mul]
  have h := (intS_one (μ := (volume : Measure E)) (by simpa using hd) (r₀ := 2) (R₀ := 2) two_pos (inv_pos.2 hK0)
    (inv_le_one_of_one_le₀ hK) (S := closedBall (0 : E) (2 * K)) measurableSet_closedBall hS.le hS.ge).2
  simpa [finrank_euclideanSpace_fin, inv_pow, inv_inv] using h

lemma lamE_inv_le {K : ℝ} (hK : 1 ≤ K) {ω : E} (hω : ‖ω‖ ≤ 2 * K) :
    lamE K⁻¹ ω ≤ 1 + Real.log 3 + Real.log K := by
  have hK0 : 0 < K := by linarith
  have := lamE_le_ball (h := K⁻¹) (R := 2) (inv_pos.2 hK0) (inv_le_one_of_one_le₀ hK) zero_le_two
    (ω := ω) (by rw [div_inv_eq_mul]; exact hω)
  rw [one_div, inv_inv] at this
  norm_num at this ⊢
  linarith

/-- `∫_{|ω|≤2K} Λ_K²(1+|ω|)^{-2} ≤ (1 + log 3 + log K)²|B_{√K}| + K⁻¹C_SK^d`. -/
theorem intLam_wsq_le (hd : 1 ≤ d) {K : ℝ} (hK : 1 ≤ K) :
    ∫ ω in closedBall (0 : E) (2 * K), lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹ ≤
      (1 + Real.log 3 + Real.log K) ^ 2 * (volume : Measure E).real (closedBall (0 : E) (Real.sqrt K)) +
        K⁻¹ * (intSConst (volume : Measure E) 2 * K ^ d) := by
  have hK0 : 0 < K := by linarith
  set c := (1 + Real.log 3 + Real.log K) ^ 2
  set T : Set E := closedBall (0 : E) (Real.sqrt K)
  set S : Set E := closedBall (0 : E) (2 * K)
  have hlamc : Continuous fun ω : E => lamE K⁻¹ ω ^ 2 := continuous_lamE_sq (inv_pos.2 hK0)
  have hint1 : IntegrableOn (fun ω : E => T.indicator (fun _ => c) ω) S :=
    (integrableOn_const (by exact measure_closedBall_lt_top.ne)).indicator measurableSet_closedBall |>.mono_set
      subset_rfl
  have hint2 : IntegrableOn (fun ω : E => K⁻¹ * lamE K⁻¹ ω ^ 2) S :=
    (integrableOn_lamE_sq (volume : Measure E) (inv_pos.2 hK0) (2 * K)).const_mul _
  have hintF : IntegrableOn (fun ω : E => lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) S := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 _) ?_
    refine (hlamc.mul (Continuous.inv₀ (by fun_prop) fun ω => by positivity)).continuousOn
  have hpt : ∀ ω ∈ S, lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹ ≤ T.indicator (fun _ => c) ω + K⁻¹ * lamE K⁻¹ ω ^ 2 := by
    intro ω hω
    have hω' : ‖ω‖ ≤ 2 * K := mem_closedBall_zero_iff.1 hω
    have hl1 := one_le_lamE K⁻¹ ω
    have hp : 0 < (1 + ‖ω‖) ^ 2 := by positivity
    by_cases hT : ω ∈ T
    · rw [indicator_of_mem hT]
      have hle := lamE_inv_le hK hω'
      have h1 : ((1 + ‖ω‖) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg ω])
      have h2 : lamE K⁻¹ ω ^ 2 ≤ c := pow_le_pow_left₀ (by linarith) hle 2
      have : lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹ ≤ c := by
        calc _ ≤ lamE K⁻¹ ω ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ ≤ c := by linarith
      have : 0 ≤ K⁻¹ * lamE K⁻¹ ω ^ 2 := by positivity
      linarith
    · rw [indicator_of_notMem hT, zero_add]
      have hgt : Real.sqrt K < ‖ω‖ := by
        simpa [T, mem_closedBall_zero_iff, not_le] using hT
      have hK' : K ≤ (1 + ‖ω‖) ^ 2 := by
        have := Real.sq_sqrt hK0.le
        nlinarith [Real.sqrt_nonneg K, norm_nonneg ω]
      rw [mul_comm (K⁻¹)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hK0 hK') (sq_nonneg _)
  calc ∫ ω in S, lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹
      ≤ ∫ ω in S, (T.indicator (fun _ => c) ω + K⁻¹ * lamE K⁻¹ ω ^ 2) :=
        setIntegral_mono_on hintF (hint1.add hint2) measurableSet_closedBall hpt
    _ = (∫ ω in S, T.indicator (fun _ => c) ω) + K⁻¹ * ∫ ω in S, lamE K⁻¹ ω ^ 2 := by
        rw [integral_add hint1 hint2, integral_const_mul]
    _ ≤ c * (volume : Measure E).real T + K⁻¹ * (intSConst (volume : Measure E) 2 * K ^ d) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (intLam_ball_le hd hK) (by positivity))
        rw [setIntegral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact measureReal_mono inter_subset_right measure_closedBall_lt_top.ne
    _ = _ := rfl

/-- **`K^{-d}∫_{|ω|≤2K}Λ_K²(1+|ω|)^{-2} → 0`.** -/
theorem intLam_wsq_ratio (hd : 1 ≤ d) :
    Tendsto (fun K : ℝ => (∫ ω in closedBall (0 : E) (2 * K), lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) / K ^ d)
      atTop (𝓝 0) := by
  set V := (volume : Measure E).real (ball (0 : E) 1)
  set CS := intSConst (volume : Measure E) 2
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- the upper bound `(1 + log 3 + log K)² V K^{-d/2} + C_S K⁻¹`
  have hlog : Tendsto (fun K : ℝ => (1 + Real.log 3 + Real.log K) ^ 2 * K ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
    have h0 : Tendsto (fun K : ℝ => K ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
    have h2 : Tendsto (fun K : ℝ => (1 + Real.log 3) ^ 2 * K ^ (-(1 / 2 : ℝ)) +
        2 * (1 + Real.log 3) * (K ^ (-(1 / 4 : ℝ)) * (Real.log K * K ^ (-(1 / 4 : ℝ)))) +
        Real.log K ^ (2 : ℝ) / K ^ (1 / 4 : ℝ) * K ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      have hl1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
      have e : ∀ᶠ K : ℝ in atTop, Real.log K / K ^ (1 / 4 : ℝ) = Real.log K * K ^ (-(1 / 4 : ℝ)) := by
        filter_upwards [eventually_gt_atTop 0] with K hK
        rw [Real.rpow_neg hK.le, div_eq_mul_inv]
      have hl1' := hl1.congr' e
      have := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul ((1 + Real.log 3) ^ 2)).add
        ((h0.mul hl1').const_mul (2 * (1 + Real.log 3)))).add (h1.mul h0)
      simpa using this
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with K hK
    have hK0 : 0 < K := by linarith
    have hl0 : 0 ≤ Real.log K := Real.log_nonneg hK.le
    have e1 : K ^ (-(1 / 2 : ℝ)) = K ^ (-(1 / 4 : ℝ)) * K ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hK0]; norm_num
    have e2 : Real.log K ^ (2 : ℝ) = Real.log K ^ 2 := by rw [← Real.rpow_natCast]; norm_num
    have e3 : Real.log K ^ (2 : ℝ) / K ^ (1 / 4 : ℝ) = Real.log K ^ (2 : ℝ) * K ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hK0.le, div_eq_mul_inv]
    rw [e3, e2, e1]; ring
  have hb : Tendsto (fun K : ℝ => (1 + Real.log 3 + Real.log K) ^ 2 * K ^ (-(1 / 2 : ℝ)) * V + CS * K⁻¹)
      atTop (𝓝 0) := by
    have := (hlog.mul_const V).add (tendsto_inv_atTop_zero.const_mul CS)
    simpa using this
  refine squeeze_zero' ?_ ?_ hb
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : 0 < K := by linarith
    exact div_nonneg (setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : 0 < K := by linarith
    have hKd : 0 < K ^ d := by positivity
    rw [div_le_iff₀ hKd]
    refine (intLam_wsq_le hd hK).trans ?_
    have hvol : (volume : Measure E).real (closedBall (0 : E) (Real.sqrt K)) = Real.sqrt K ^ d * V := by
      rw [Measure.real, Measure.addHaar_closedBall _ _ (Real.sqrt_nonneg K), finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      rfl
    rw [hvol]
    have hs : Real.sqrt K ^ d ≤ K ^ (-(1 / 2 : ℝ)) * K ^ d := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le,
        ← Real.rpow_add hK0]
      exact Real.rpow_le_rpow_of_exponent_le hK (by nlinarith)
    have hV : 0 ≤ V := measureReal_nonneg
    have hc : 0 ≤ (1 + Real.log 3 + Real.log K) ^ 2 := sq_nonneg _
    have e : K⁻¹ * (CS * K ^ d) = CS * K⁻¹ * K ^ d := by ring
    rw [e, add_mul]
    refine add_le_add ?_ le_rfl
    calc (1 + Real.log 3 + Real.log K) ^ 2 * (Real.sqrt K ^ d * V)
        ≤ (1 + Real.log 3 + Real.log K) ^ 2 * (K ^ (-(1 / 2 : ℝ)) * K ^ d * V) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hV) hc
      _ = _ := by ring

/-! ### `E_lat` -/

/-- `∫_{|ω|≤2K} Λ_K²(1+|ω|)^{-1} ≤ (1 + log 3 + log K)²|B_{√K}| + K^{-1/2}C_SK^d`. -/
theorem intLam_w1_le (hd : 1 ≤ d) {K : ℝ} (hK : 1 ≤ K) :
    ∫ ω in closedBall (0 : E) (2 * K), lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹ ≤
      (1 + Real.log 3 + Real.log K) ^ 2 * (volume : Measure E).real (closedBall (0 : E) (Real.sqrt K)) +
        (Real.sqrt K)⁻¹ * (intSConst (volume : Measure E) 2 * K ^ d) := by
  have hK0 : 0 < K := by linarith
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hK0
  set c := (1 + Real.log 3 + Real.log K) ^ 2
  set T : Set E := closedBall (0 : E) (Real.sqrt K)
  set S : Set E := closedBall (0 : E) (2 * K)
  have hlamc : Continuous fun ω : E => lamE K⁻¹ ω ^ 2 := continuous_lamE_sq (inv_pos.2 hK0)
  have hint1 : IntegrableOn (fun ω : E => T.indicator (fun _ => c) ω) S :=
    (integrableOn_const (by exact measure_closedBall_lt_top.ne)).indicator measurableSet_closedBall |>.mono_set
      subset_rfl
  have hint2 : IntegrableOn (fun ω : E => (Real.sqrt K)⁻¹ * lamE K⁻¹ ω ^ 2) S :=
    (integrableOn_lamE_sq (volume : Measure E) (inv_pos.2 hK0) (2 * K)).const_mul _
  have hintF : IntegrableOn (fun ω : E => lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) S := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 _) ?_
    refine (hlamc.mul (Continuous.inv₀ (by fun_prop) fun ω => by positivity)).continuousOn
  have hpt : ∀ ω ∈ S, lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹ ≤
      T.indicator (fun _ => c) ω + (Real.sqrt K)⁻¹ * lamE K⁻¹ ω ^ 2 := by
    intro ω hω
    have hω' : ‖ω‖ ≤ 2 * K := mem_closedBall_zero_iff.1 hω
    have hl1 := one_le_lamE K⁻¹ ω
    by_cases hT : ω ∈ T
    · rw [indicator_of_mem hT]
      have hle := lamE_inv_le hK hω'
      have h1 : (1 + ‖ω‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg ω])
      have h2 : lamE K⁻¹ ω ^ 2 ≤ c := pow_le_pow_left₀ (by linarith) hle 2
      have : lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹ ≤ c := by
        calc _ ≤ lamE K⁻¹ ω ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ ≤ c := by linarith
      have : 0 ≤ (Real.sqrt K)⁻¹ * lamE K⁻¹ ω ^ 2 := by positivity
      linarith
    · rw [indicator_of_notMem hT, zero_add]
      have hgt : Real.sqrt K < ‖ω‖ := by
        simpa [T, mem_closedBall_zero_iff, not_le] using hT
      have hK' : Real.sqrt K ≤ 1 + ‖ω‖ := by linarith
      rw [mul_comm ((Real.sqrt K)⁻¹)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hsK hK') (sq_nonneg _)
  calc ∫ ω in S, lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹
      ≤ ∫ ω in S, (T.indicator (fun _ => c) ω + (Real.sqrt K)⁻¹ * lamE K⁻¹ ω ^ 2) :=
        setIntegral_mono_on hintF (hint1.add hint2) measurableSet_closedBall hpt
    _ = (∫ ω in S, T.indicator (fun _ => c) ω) + (Real.sqrt K)⁻¹ * ∫ ω in S, lamE K⁻¹ ω ^ 2 := by
        rw [integral_add hint1 hint2, integral_const_mul]
    _ ≤ c * (volume : Measure E).real T + (Real.sqrt K)⁻¹ * (intSConst (volume : Measure E) 2 * K ^ d) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left (intLam_ball_le hd hK) (by positivity))
        rw [setIntegral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact measureReal_mono inter_subset_right measure_closedBall_lt_top.ne
    _ = _ := rfl

lemma tendsto_logsq_rpow_neg_half :
    Tendsto (fun K : ℝ => (1 + Real.log 3 + Real.log K) ^ 2 * K ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have h0 : Tendsto (fun K : ℝ => K ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
  have hl1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have e : ∀ᶠ K : ℝ in atTop, Real.log K / K ^ (1 / 4 : ℝ) = Real.log K * K ^ (-(1 / 4 : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with K hK
    rw [Real.rpow_neg hK.le, div_eq_mul_inv]
  have hl1' := hl1.congr' e
  have h2 : Tendsto (fun K : ℝ => (1 + Real.log 3) ^ 2 * K ^ (-(1 / 2 : ℝ)) +
      2 * (1 + Real.log 3) * (K ^ (-(1 / 4 : ℝ)) * (Real.log K * K ^ (-(1 / 4 : ℝ)))) +
      Real.log K ^ (2 : ℝ) / K ^ (1 / 4 : ℝ) * K ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul ((1 + Real.log 3) ^ 2)).add
      ((h0.mul hl1').const_mul (2 * (1 + Real.log 3)))).add (h1.mul h0)
    simpa using this
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with K hK
  have hK0 : 0 < K := by linarith
  have e1 : K ^ (-(1 / 2 : ℝ)) = K ^ (-(1 / 4 : ℝ)) * K ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hK0]; norm_num
  have e2 : Real.log K ^ (2 : ℝ) = Real.log K ^ 2 := by rw [← Real.rpow_natCast]; norm_num
  have e3 : Real.log K ^ (2 : ℝ) / K ^ (1 / 4 : ℝ) = Real.log K ^ (2 : ℝ) * K ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hK0.le, div_eq_mul_inv]
  rw [e3, e2, e1]; ring

/-- **`K^{-d}∫_{|ω|≤2K}Λ_K²(1+|ω|)^{-1} → 0`.** -/
theorem intLam_w1_ratio (hd : 1 ≤ d) :
    Tendsto (fun K : ℝ => (∫ ω in closedBall (0 : E) (2 * K), lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) / K ^ d)
      atTop (𝓝 0) := by
  set V := (volume : Measure E).real (ball (0 : E) 1)
  set CS := intSConst (volume : Measure E) 2
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : Tendsto (fun K : ℝ => (1 + Real.log 3 + Real.log K) ^ 2 * K ^ (-(1 / 2 : ℝ)) * V +
      CS * K ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_logsq_rpow_neg_half.mul_const V).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul CS)
    simpa using this
  refine squeeze_zero' ?_ ?_ hb
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : 0 < K := by linarith
    exact div_nonneg (setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : 0 < K := by linarith
    have hKd : 0 < K ^ d := by positivity
    rw [div_le_iff₀ hKd]
    refine (intLam_w1_le hd hK).trans ?_
    have hvol : (volume : Measure E).real (closedBall (0 : E) (Real.sqrt K)) = Real.sqrt K ^ d * V := by
      rw [Measure.real, Measure.addHaar_closedBall _ _ (Real.sqrt_nonneg K), finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      rfl
    rw [hvol]
    have hs : Real.sqrt K ^ d ≤ K ^ (-(1 / 2 : ℝ)) * K ^ d := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le,
        ← Real.rpow_add hK0]
      exact Real.rpow_le_rpow_of_exponent_le hK (by nlinarith)
    have hV : 0 ≤ V := measureReal_nonneg
    have hc : 0 ≤ (1 + Real.log 3 + Real.log K) ^ 2 := sq_nonneg _
    have e : (Real.sqrt K)⁻¹ * (CS * K ^ d) = CS * K ^ (-(1 / 2 : ℝ)) * K ^ d := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hK0.le]; ring
    rw [e, add_mul]
    refine add_le_add ?_ le_rfl
    calc (1 + Real.log 3 + Real.log K) ^ 2 * (Real.sqrt K ^ d * V)
        ≤ (1 + Real.log 3 + Real.log K) ^ 2 * (K ^ (-(1 / 2 : ℝ)) * K ^ d * V) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hV) hc
      _ = _ := by ring

/-- **`E_lat` for the logarithmic envelope**: if `0 ≤ m ≤ AΛ_K` and `0 ≤ o ≤ AΛ_K(1+|ω|)^{-1}` on `|ω| ≤ 2K`
(`0 ≤ r < ρ ≤ K`, `r ≤ K`, `K ≥ 1`), then
`E_lat ≤ C_c(c² + A²){2∫_{|ω|≤2K}Λ_K²(1+|ω|)^{-1} + ℓ_K²·2V_d(2r+1)(2+K+r)^{d-1}}`, `ℓ_K = 1 + log 3 + log K`. -/
theorem elat_log_le (hd : 1 ≤ d) {Cc r ρ K A c : ℝ} (hCc : 0 ≤ Cc) (hr : 0 ≤ r) (hrρ : r < ρ) (hρK : ρ ≤ K)
    (hrK : r ≤ K) (hK : 1 ≤ K) {m o : E → ℝ} (hm : Measurable m) (ho : Measurable o)
    (hm0 : ∀ ω, 0 ≤ m ω) (ho0 : ∀ ω, 0 ≤ o ω)
    (hmA : ∀ ω : E, ‖ω‖ ≤ 2 * K → m ω ≤ A * lamE K⁻¹ ω)
    (hoA : ∀ ω : E, ‖ω‖ ≤ 2 * K → o ω ≤ A * lamE K⁻¹ ω * (1 + ‖ω‖)⁻¹) :
    ElatC d Cc r ρ K c m o ≤ Cc * (c ^ 2 + A ^ 2) *
      (2 * (∫ ω in closedBall (0 : E) (2 * K), lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) +
        (1 + Real.log 3 + Real.log K) ^ 2 *
          (2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + K + r) ^ max ((d : ℝ) - 1 - 0) 0)))) := by
  have hK0 : 0 < K := by linarith
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr hrρ
  set ℓ := 1 + Real.log 3 + Real.log K
  have hℓ1 : 1 ≤ ℓ := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    have := Real.log_nonneg hK
    simp only [ℓ]; linarith
  set An : Set E := closedAnnulus (ρ / 2) (2 * K)
  set S : Set E := closedBall (0 : E) (2 * K)
  set N : Set E := latN d ρ K r
  have hAS : An ⊆ S := fun ω hω => mem_closedBall_zero_iff.2 hω.2
  have hNS : ∀ ω ∈ N, ‖ω‖ ≤ 2 * K := fun ω hω => by
    rcases hω with h | h
    · have := (abs_le.1 h).2; linarith
    · have := (abs_le.1 h).2; linarith
  have hNm : MeasurableSet N := (Part1Lower.latN_isCompact ρ K r).isClosed.measurableSet
  have hlamc : Continuous fun ω : E => lamE K⁻¹ ω ^ 2 := continuous_lamE_sq (inv_pos.2 hK0)
  have hiF : IntegrableOn (fun ω : E => lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) S := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 _) ?_
    exact (hlamc.mul (Continuous.inv₀ (by fun_prop) fun ω => by positivity)).continuousOn
  have hcA : 0 ≤ c ^ 2 + A ^ 2 := by positivity
  -- the first integral
  have hpt1 : ∀ ω ∈ An, o ω * (|c| + m ω) ≤ (c ^ 2 + A ^ 2) * (2 * (lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹)) := by
    intro ω hω
    have hω' : ‖ω‖ ≤ 2 * K := hω.2
    have hl1 := one_le_lamE K⁻¹ ω
    have hw0 : 0 < (1 + ‖ω‖)⁻¹ := by positivity
    have hw1 : (1 + ‖ω‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg ω])
    have ho' := hoA ω hω'
    have hm' := hmA ω hω'
    have hA0 : 0 ≤ A * lamE K⁻¹ ω := (hm0 ω).trans hm'
    have hA : 0 ≤ A := nonneg_of_mul_nonneg_left hA0 (by linarith)
    set Λ := lamE K⁻¹ ω
    set w := (1 + ‖ω‖)⁻¹
    have e1 : o ω * (|c| + m ω) ≤ A * Λ * w * (|c| + A * Λ) :=
      mul_le_mul ho' (by linarith) (add_nonneg (abs_nonneg _) (hm0 ω)) (mul_nonneg hA0 hw0.le)
    have hcΛ : |c| ≤ |c| * Λ := le_mul_of_one_le_right (abs_nonneg _) hl1
    have e2 : A * Λ * w * (|c| + A * Λ) ≤ w * Λ ^ 2 * (A * |c| + A ^ 2) := by
      have : A * Λ * w * (|c| + A * Λ) = w * Λ * (A * |c|) + w * Λ ^ 2 * A ^ 2 := by ring
      rw [this]
      have h3 : w * Λ * (A * |c|) ≤ w * Λ ^ 2 * (A * |c|) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hw0.le
        nlinarith
      nlinarith
    have e3 : A * |c| ≤ c ^ 2 + A ^ 2 := by nlinarith [sq_abs c, sq_nonneg (A - |c|)]
    have e4 : A * |c| + A ^ 2 ≤ 2 * (c ^ 2 + A ^ 2) := by nlinarith [sq_nonneg c]
    calc o ω * (|c| + m ω) ≤ w * Λ ^ 2 * (A * |c| + A ^ 2) := e1.trans e2
      _ ≤ w * Λ ^ 2 * (2 * (c ^ 2 + A ^ 2)) := mul_le_mul_of_nonneg_left e4 (by positivity)
      _ = _ := by ring
  have hiG1 : IntegrableOn (fun ω => (c ^ 2 + A ^ 2) * (2 * (lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹))) S :=
    (hiF.const_mul 2).const_mul _
  have hiE1 : IntegrableOn (fun ω => o ω * (|c| + m ω)) An := by
    refine (hiG1.mono_set hAS).mono' (ho.mul (measurable_const.add hm)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' (closedAnnulus_measurableSet _ _)).2 (Eventually.of_forall fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ho0 ω) (by positivity [hm0 ω]))]
    exact hpt1 ω hω
  have I1 : ∫ ω in An, o ω * (|c| + m ω) ≤
      (c ^ 2 + A ^ 2) * (2 * ∫ ω in S, lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) := by
    calc ∫ ω in An, o ω * (|c| + m ω)
        ≤ ∫ ω in An, (c ^ 2 + A ^ 2) * (2 * (lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹)) :=
          setIntegral_mono_on hiE1 (hiG1.mono_set hAS) (closedAnnulus_measurableSet _ _) hpt1
      _ ≤ ∫ ω in S, (c ^ 2 + A ^ 2) * (2 * (lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹)) :=
          setIntegral_mono_set hiG1 (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall hAS)
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  -- the shells
  have hpt2 : ∀ ω ∈ N, c ^ 2 + m ω ^ 2 ≤ (c ^ 2 + A ^ 2) * ℓ ^ 2 := by
    intro ω hω
    have hω' := hNS ω hω
    have hm' := hmA ω hω'
    have hle := lamE_inv_le hK hω'
    have hl1 := one_le_lamE K⁻¹ ω
    have hA0 : 0 ≤ A * lamE K⁻¹ ω := (hm0 ω).trans hm'
    have hA : 0 ≤ A := nonneg_of_mul_nonneg_left hA0 (by linarith)
    have h1 : m ω ≤ A * ℓ := hm'.trans (mul_le_mul_of_nonneg_left hle hA)
    have h2 : m ω ^ 2 ≤ A ^ 2 * ℓ ^ 2 := by
      have := pow_le_pow_left₀ (hm0 ω) h1 2; rw [mul_pow] at this; exact this
    have h3 : c ^ 2 ≤ c ^ 2 * ℓ ^ 2 := le_mul_of_one_le_right (sq_nonneg c) (by nlinarith)
    nlinarith
  have hNfin : volume N < ⊤ := (Part1Lower.latN_isCompact ρ K r).measure_lt_top
  have hiG2 : IntegrableOn (fun _ : E => (c ^ 2 + A ^ 2) * ℓ ^ 2) N := integrableOn_const hNfin.ne
  have hiE2 : IntegrableOn (fun ω => c ^ 2 + m ω ^ 2) N := by
    refine hiG2.mono' (measurable_const.add (hm.pow_const 2)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' hNm).2 (Eventually.of_forall fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt2 ω hω
  have hvol : (volume : Measure E).real N ≤
      2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + K + r) ^ max ((d : ℝ) - 1 - 0) 0)) := by
    have h := Part1Lower.latN_wpow_le (d := d) (by omega) 0 hr hrρ hρK
    simp only [neg_zero, Real.rpow_zero, setIntegral_const, smul_eq_mul, mul_one] at h
    exact h
  have I2 : ∫ ω in N, (c ^ 2 + m ω ^ 2) ≤
      (c ^ 2 + A ^ 2) * (ℓ ^ 2 * (2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + K + r) ^ max ((d : ℝ) - 1 - 0) 0)))) := by
    calc ∫ ω in N, (c ^ 2 + m ω ^ 2) ≤ ∫ ω in N, (c ^ 2 + A ^ 2) * ℓ ^ 2 :=
          setIntegral_mono_on hiE2 hiG2 hNm hpt2
      _ = (c ^ 2 + A ^ 2) * ℓ ^ 2 * (volume : Measure E).real N := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol (sq_nonneg _)) hcA
  unfold ElatC
  calc Cc * (∫ ω in An, o ω * (|c| + m ω)) + Cc * ∫ ω in N, (c ^ 2 + m ω ^ 2)
      ≤ Cc * ((c ^ 2 + A ^ 2) * (2 * ∫ ω in S, lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹)) +
        Cc * ((c ^ 2 + A ^ 2) *
          (ℓ ^ 2 * (2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + K + r) ^ max ((d : ℝ) - 1 - 0) 0))))) :=
        add_le_add (mul_le_mul_of_nonneg_left I1 hCc) (mul_le_mul_of_nonneg_left I2 hCc)
    _ = _ := by ring

/-- **The `E_lat` bracket is `o(K^d)`** (fixed shell width `r`). -/
theorem elat_log_ratio (hd : 1 ≤ d) (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun K : ℝ => (2 * (∫ ω in closedBall (0 : E) (2 * K), lamE K⁻¹ ω ^ 2 * (1 + ‖ω‖)⁻¹) +
        (1 + Real.log 3 + Real.log K) ^ 2 *
          (2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + K + r) ^ max ((d : ℝ) - 1 - 0) 0)))) / K ^ d)
      atTop (𝓝 0) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set Cv := 2 * (Part1Lower.Vd d * (2 * r + 1))
  have h1 := (intLam_w1_ratio (d := d) hd).const_mul 2
  -- `(2+K+r)^{d-1} ≤ (3+r)^{d-1}K^{d-1}` for `K ≥ 1`, and `ℓ_K²K^{-1} → 0`
  have hlog : Tendsto (fun K : ℝ => (1 + Real.log 3 + Real.log K) ^ 2 * K⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero' ((eventually_ge_atTop 1).mono fun K hK => ?_) ?_ tendsto_logsq_rpow_neg_half
    · have : 0 < K := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop 1] with K hK
      have hK0 : 0 < K := by linarith
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hK (by norm_num)
  have h2 := (hlog.const_mul (Cv * (3 + r) ^ ((d : ℝ) - 1)))
  rw [mul_zero] at h1 h2
  refine squeeze_zero' ?_ ?_ (by simpa using h1.add h2)
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : 0 < K := by linarith
    refine div_nonneg (add_nonneg (mul_nonneg zero_le_two
      (setIntegral_nonneg measurableSet_closedBall fun ω _ => by positivity)) ?_) (by positivity)
    have := Part1Lower.Vd_nonneg d
    positivity
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have hK0 : 0 < K := by linarith
    have hKd : 0 < K ^ d := by positivity
    have hmax : max ((d : ℝ) - 1 - 0) 0 = (d : ℝ) - 1 := by rw [sub_zero, max_eq_left (by linarith)]
    rw [hmax, add_div]
    refine add_le_add (le_of_eq (by ring)) ?_
    have hpow : (2 + K + r) ^ ((d : ℝ) - 1) ≤ (3 + r) ^ ((d : ℝ) - 1) * K ^ ((d : ℝ) - 1) := by
      rw [← Real.mul_rpow (by positivity) hK0.le]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
    have hKd' : K ^ ((d : ℝ) - 1) = K ^ d * K⁻¹ := by
      rw [Real.rpow_sub hK0, Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv]
    rw [div_le_iff₀ hKd]
    have hV := Part1Lower.Vd_nonneg d
    calc (1 + Real.log 3 + Real.log K) ^ 2 * (2 * (Part1Lower.Vd d * ((2 * r + 1) * (2 + K + r) ^ ((d : ℝ) - 1))))
        = (1 + Real.log 3 + Real.log K) ^ 2 * (Cv * (2 + K + r) ^ ((d : ℝ) - 1)) := by simp only [Cv]; ring
      _ ≤ (1 + Real.log 3 + Real.log K) ^ 2 * (Cv * ((3 + r) ^ ((d : ℝ) - 1) * K ^ ((d : ℝ) - 1))) := by
          gcongr
      _ = _ := by rw [hKd']; ring

/-- **`E_diag` for the logarithmic envelope**: if `0 ≤ m ≤ AΛ_K` and `0 ≤ o ≤ AΛ_K(1+|ω|)^{-1}` on
`ρ/2 ≤ |ω| ≤ 2K` (`ρ ≥ 0`, `K ≥ 1`, `m, o` measurable), then
`E_diag ≤ C_bA²{R²∫_{|ω|≤2K}Λ_K²(1+|ω|)^{-2} + (τ² + ε'²)C_SK^d}`. -/
theorem ediag_log_le (hd : 1 ≤ d) {Cb R τ ε' ρ K A : ℝ} (hCb : 0 ≤ Cb) (hρ : 0 ≤ ρ) (hK : 1 ≤ K)
    {m o : E → ℝ} (hm : Measurable m) (ho : Measurable o)
    (hm0 : ∀ ω, 0 ≤ m ω) (ho0 : ∀ ω, 0 ≤ o ω)
    (hmA : ∀ ω ∈ (closedAnnulus (ρ / 2) (2 * K) : Set E), m ω ≤ A * lamE K⁻¹ ω)
    (hoA : ∀ ω ∈ (closedAnnulus (ρ / 2) (2 * K) : Set E), o ω ≤ A * lamE K⁻¹ ω * (1 + ‖ω‖)⁻¹) :
    EdiagC d Cb R τ ε' ρ K m o ≤
      Cb * A ^ 2 * (R ^ 2 * ∫ ω in closedBall (0 : E) (2 * K), lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) +
        Cb * A ^ 2 * ((τ ^ 2 + ε' ^ 2) * (intSConst (volume : Measure E) 2 * K ^ d)) := by
  have hK0 : 0 < K := by linarith
  set An : Set E := closedAnnulus (ρ / 2) (2 * K)
  set S : Set E := closedBall (0 : E) (2 * K)
  have hAS : An ⊆ S := fun ω hω => mem_closedBall_zero_iff.2 hω.2
  have hlamc : Continuous fun ω : E => lamE K⁻¹ ω ^ 2 := continuous_lamE_sq (inv_pos.2 hK0)
  have hiF : IntegrableOn (fun ω : E => lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) S := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall 0 _) ?_
    exact (hlamc.mul (Continuous.inv₀ (by fun_prop) fun ω => by positivity)).continuousOn
  have hiL : IntegrableOn (fun ω : E => lamE K⁻¹ ω ^ 2) S :=
    integrableOn_lamE_sq (volume : Measure E) (inv_pos.2 hK0) (2 * K)
  set G : E → ℝ := fun ω => A ^ 2 * (R ^ 2 * (lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹)) +
    A ^ 2 * ((τ ^ 2 + ε' ^ 2) * lamE K⁻¹ ω ^ 2)
  have hiG : IntegrableOn G S := ((hiF.const_mul (R ^ 2)).const_mul _).add ((hiL.const_mul _).const_mul _)
  have hpt : ∀ ω ∈ An, R ^ 2 * o ω ^ 2 + (τ ^ 2 + ε' ^ 2) * m ω ^ 2 ≤ G ω := by
    intro ω hω
    have h1 : o ω ^ 2 ≤ A ^ 2 * (lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) := by
      have := pow_le_pow_left₀ (ho0 ω) (hoA ω hω) 2
      calc o ω ^ 2 ≤ (A * lamE K⁻¹ ω * (1 + ‖ω‖)⁻¹) ^ 2 := this
        _ = _ := by rw [mul_pow, mul_pow, inv_pow]; ring
    have h2 : m ω ^ 2 ≤ A ^ 2 * lamE K⁻¹ ω ^ 2 := by
      have := pow_le_pow_left₀ (hm0 ω) (hmA ω hω) 2
      calc m ω ^ 2 ≤ (A * lamE K⁻¹ ω) ^ 2 := this
        _ = _ := by ring
    have e1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
    have e2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ τ ^ 2 + ε' ^ 2)
    simp only [G]
    nlinarith
  -- integrability of the `E_diag` integrand on the annulus (dominated by `G`)
  have hiE : IntegrableOn (fun ω => R ^ 2 * o ω ^ 2 + (τ ^ 2 + ε' ^ 2) * m ω ^ 2) An := by
    refine (hiG.mono_set hAS).mono' ?_ ?_
    · exact ((((ho.pow_const 2).const_mul _).add ((hm.pow_const 2).const_mul _))).aestronglyMeasurable
    · refine (ae_restrict_iff' (closedAnnulus_measurableSet _ _)).2 (Eventually.of_forall fun ω hω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt ω hω
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => by simp only [G]; positivity
  unfold EdiagC
  calc Cb * ∫ ω in An, (R ^ 2 * o ω ^ 2 + (τ ^ 2 + ε' ^ 2) * m ω ^ 2)
      ≤ Cb * ∫ ω in An, G ω :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hiE (hiG.mono_set hAS)
          (closedAnnulus_measurableSet _ _) hpt) hCb
    _ ≤ Cb * ∫ ω in S, G ω :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hiG (Eventually.of_forall hG0)
          (Eventually.of_forall hAS)) hCb
    _ = Cb * A ^ 2 * (R ^ 2 * ∫ ω in S, lamE K⁻¹ ω ^ 2 * ((1 + ‖ω‖) ^ 2)⁻¹) +
          Cb * A ^ 2 * ((τ ^ 2 + ε' ^ 2) * ∫ ω in S, lamE K⁻¹ ω ^ 2) := by
        simp only [G]
        rw [integral_add ((hiF.const_mul (R ^ 2)).const_mul _) ((hiL.const_mul _).const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        ring
    _ ≤ _ := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (intLam_ball_le hd hK) (by positivity)) (by positivity))

/-- **Absorption in `lem:tv-sum`(d)** (`η = ½`): there is `R ≥ 0` such that `X ≥ c₀B`, `E_lat ≤ o_LB`,
`E_diag ≤ C_bR²o_DB + C_b(τ_R² + ε'²)C_SB`, `o_L ≤ c₀/16`, `2C_bR²o_D ≤ c₀/16`, `2C_bε'²C_S ≤ c₀/16` give
`κc₀B/8 ≤ κ{(1−½)(X − E_lat) − (½)⁻¹E_diag}`. -/
theorem pb_lower_absorb {κ Cb CS c₀ : ℝ} (hκ : 0 < κ) (hCb : 0 ≤ Cb) (hCS : 0 ≤ CS) (hc₀ : 0 < c₀)
    {τ : ℝ → ℝ} (hτ : Tendsto τ atTop (𝓝 0)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {X El Ed B oL oD ε' : ℝ}, 0 ≤ B → c₀ * B ≤ X → El ≤ oL * B →
      Ed ≤ Cb * (R ^ 2 * oD * B) + Cb * ((τ R ^ 2 + ε' ^ 2) * CS * B) → oL ≤ c₀ / 16 →
      2 * Cb * R ^ 2 * oD ≤ c₀ / 16 → 2 * Cb * ε' ^ 2 * CS ≤ c₀ / 16 →
      κ * c₀ / 8 * B ≤ κ * ((1 - 1 / 2) * (X - El) - (1 / 2 : ℝ)⁻¹ * Ed) := by
  have hτ2 : Tendsto (fun R => 2 * Cb * CS * τ R ^ 2) atTop (𝓝 0) := by
    simpa using (hτ.pow 2).const_mul (2 * Cb * CS)
  obtain ⟨R, hR⟩ := ((hτ2.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < c₀ / 16))).and
    (eventually_ge_atTop 0)).exists
  refine ⟨R, hR.2, fun {X El Ed B oL oD ε'} hB hX hEl hEd hoL hoD hε => ?_⟩
  have h1 := hR.1
  have hB1 : 2 * Cb * CS * τ R ^ 2 * B ≤ c₀ / 16 * B := mul_le_mul_of_nonneg_right h1 hB
  have hB2 : 2 * Cb * R ^ 2 * oD * B ≤ c₀ / 16 * B := mul_le_mul_of_nonneg_right hoD hB
  have hB3 : 2 * Cb * ε' ^ 2 * CS * B ≤ c₀ / 16 * B := mul_le_mul_of_nonneg_right hε hB
  have hB4 : oL * B ≤ c₀ / 16 * B := mul_le_mul_of_nonneg_right hoL hB
  have key : c₀ / 8 * B ≤ (1 - 1 / 2) * (X - El) - (1 / 2 : ℝ)⁻¹ * Ed := by
    have : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
    rw [this]
    nlinarith
  calc κ * c₀ / 8 * B = κ * (c₀ / 8 * B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key hκ.le

end MLEJets.NlBeta
