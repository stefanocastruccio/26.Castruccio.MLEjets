import MLEJets.Bridge.NuggetEnv_56d
import GaussianLean.Lattice.RadialOrders
import GaussianLean.Lattice.LogGrowthIntegrals

/-!
# `thm:nugget`: orders of `∫_{C_h}(m_aφ_h)²`
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton Metric

variable {d : ℕ}

local notation "V" => (Fin d → ℝ)

lemma wpow_cont_56d (e : ℝ) : Continuous fun ω : V => (1 + ‖ω‖) ^ (-e) :=
  (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'

/-- `∫_{|ω|>M}(1+|ω|)^{-e} ≤ CM^{d-e}`, `e > d`. -/
lemma tail_int_56d (hd : 1 ≤ d) {e : ℝ} (he : (d : ℝ) < e) : ∃ C ≥ (0 : ℝ), ∀ M : ℝ, 0 < M →
    ∫ ω in {ω : V | M < ‖ω‖}, (1 + ‖ω‖) ^ (-e) ≤ C * M ^ ((d : ℝ) - e) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfr : Module.finrank ℝ V = d := by simp
  set B := volume.real (ball (0 : V) 1)
  have hB : 0 ≤ B := measureReal_nonneg
  have hed : 0 < e - d := by linarith
  refine ⟨d * B / (e - d), by positivity, fun M hM => ?_⟩
  have h1 := lintegral_tail_rpow_le (volume : Measure V) (s := e) (N := M) (by rw [hfr]; exact he) hM
  rw [hfr] at h1
  have hi : Integrable (fun ω : V => (1 + ‖ω‖) ^ (-e)) := integrable_one_add_norm (by rw [hfr]; exact he)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => by positivity) (wpow_cont_56d e).aestronglyMeasurable]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans (le_of_eq ?_)
  rw [ENNReal.toReal_ofReal (by positivity)]; ring

/-- `∫_{|ω|≤M}(1+|ω|)^{-2γ} ≤ CM^{d-2γ}`, `2γ < d`. -/
lemma ball_int_56d (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ < d) : ∃ C ≥ (0 : ℝ), ∀ M : ℝ, 0 < M →
    ∫ ω in closedBall (0 : V) M, (1 + ‖ω‖) ^ (-(2 * γ)) ≤ C * M ^ ((d : ℝ) - 2 * γ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfr : Module.finrank ℝ V = d := by simp
  set B := volume.real (ball (0 : V) 1)
  have hB : 0 ≤ B := measureReal_nonneg
  have hed : 0 < (d : ℝ) - 2 * γ := by linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨d * B / (d - 2 * γ), by positivity, fun M hM => ?_⟩
  set F : ℝ → ℝ := (Iic M).indicator fun y => (1 + y) ^ (-(2 * γ))
  have e1 : ∫ ω in closedBall (0 : V) M, (1 + ‖ω‖) ^ (-(2 * γ)) = ∫ ω : V, F ‖ω‖ := by
    rw [← integral_indicator isClosed_closedBall.measurableSet]
    congr 1; funext ω
    by_cases h : ‖ω‖ ≤ M
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 h)]; simp only [F]; rw [indicator_of_mem (mem_Iic.2 h)]
    · rw [indicator_of_notMem (fun h' => h (mem_closedBall_zero_iff.1 h'))]; simp only [F]
      rw [indicator_of_notMem (fun h' => h (mem_Iic.1 h'))]
  rw [e1, integral_fun_norm_addHaar (volume : Measure V) F, hfr]
  have hp : -1 < (d : ℝ) - 1 - 2 * γ := by linarith
  have hii : IntegrableOn (fun y : ℝ => y ^ ((d : ℝ) - 1 - 2 * γ)) (Ioc 0 M) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hM.le).1 (intervalIntegral.intervalIntegrable_rpow' hp)
  have e2 : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • F y ≤ M ^ ((d : ℝ) - 2 * γ) / (d - 2 * γ) := by
    have e3 : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • F y = ∫ y in Ioc (0 : ℝ) M, y ^ (d - 1) * (1 + y) ^ (-(2 * γ)) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1; funext y
      by_cases h0 : 0 < y
      · by_cases h1 : y ≤ M
        · rw [indicator_of_mem (mem_Ioi.2 h0), indicator_of_mem (mem_Ioc.2 ⟨h0, h1⟩)]
          simp only [F]; rw [indicator_of_mem (mem_Iic.2 h1), smul_eq_mul]
        · rw [indicator_of_mem (mem_Ioi.2 h0), indicator_of_notMem (fun h : y ∈ Ioc 0 M => h1 h.2)]
          simp only [F]; rw [indicator_of_notMem (fun h => h1 (mem_Iic.1 h)), smul_zero]
      · rw [indicator_of_notMem (fun h : y ∈ Ioi 0 => h0 h), indicator_of_notMem (fun h : y ∈ Ioc 0 M => h0 h.1)]
    have hle : ∀ y ∈ Ioc (0 : ℝ) M, y ^ (d - 1) * (1 + y) ^ (-(2 * γ)) ≤ y ^ ((d : ℝ) - 1 - 2 * γ) := fun y hy => by
      have hy0 : 0 < y := hy.1
      calc y ^ (d - 1) * (1 + y) ^ (-(2 * γ)) ≤ y ^ (d - 1) * y ^ (-(2 * γ)) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hy0 (by linarith) (by linarith)) (by positivity)
        _ = _ := by rw [← rpow_natCast, ← rpow_add hy0]; congr 1; push_cast [Nat.cast_sub hd]; ring
    have hint1 : IntegrableOn (fun y : ℝ => y ^ (d - 1) * (1 + y) ^ (-(2 * γ))) (Ioc 0 M) := by
      refine hii.mono' ?_ ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy => ?_))
      · exact Measurable.aestronglyMeasurable (by fun_prop)
      · have hy0 : 0 < y := hy.1
        rw [Real.norm_of_nonneg (by positivity)]; exact hle y hy
    rw [e3]
    refine (setIntegral_mono_on hint1 hii measurableSet_Ioc hle).trans (le_of_eq ?_)
    rw [← intervalIntegral.integral_of_le hM.le, integral_rpow (Or.inl hp), show (d : ℝ) - 1 - 2 * γ + 1 = d - 2 * γ by ring,
      zero_rpow hed.ne', sub_zero]
  rw [nsmul_eq_mul, smul_eq_mul]
  calc (d : ℝ) * (B * ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • F y) ≤ d * (B * (M ^ ((d : ℝ) - 2 * γ) / (d - 2 * γ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hB) (by positivity)
    _ = _ := by ring

/-- `∫_{|ω|<M}(1+|ω|)^{-d} ≤ C(1+log M)`, `M ≥ 1`. -/
lemma crit_int_56d (hd : 1 ≤ d) : ∃ C ≥ (0 : ℝ), ∀ M : ℝ, 1 ≤ M →
    ∫ ω in ball (0 : V) M, (1 + ‖ω‖) ^ (-(d : ℝ)) ≤ C * (1 + Real.log M) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfr : Module.finrank ℝ V = d := by simp
  set B := volume.real (ball (0 : V) 1)
  have hB : 0 ≤ B := measureReal_nonneg
  refine ⟨max B (d * B), le_max_of_le_left hB, fun M hM => ?_⟩
  have h1 := lintegral_ball_inv_dim_le (volume : Measure V) hM
  rw [hfr] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => by positivity) (wpow_cont_56d d).aestronglyMeasurable]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans (le_of_eq ?_)
  rw [ENNReal.toReal_ofReal (mul_nonneg (le_max_of_le_left hB) (by linarith [Real.log_nonneg hM]))]

section Scale

variable {s c₁ c₂ : ℝ} {h N : ℕ → ℝ} (hN : NoiseFreq_56d d s h N c₁ c₂) (hs : (d : ℝ) < s) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
include hN hs hh hh1

/-- `∫_{C_h, |ω|>RN_h}(m_γφ_h)² ≤ CR^{d-2γ-2s}N_h^{d-2γ}`. -/
theorem env_tail_56d (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) : ∃ C ≥ (0 : ℝ), ∀ R : ℝ, 0 < R → ∀ n,
    ∫ ω in gridCube (d := d) (h n) 0 ∩ {ω | R * N n < ‖ω‖}, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 ≤
      C * R ^ ((d : ℝ) - 2 * γ - 2 * s) * N n ^ ((d : ℝ) - 2 * γ) := by
  have hs0 := s_pos_56d hN hs hh hh1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨C, hC, H⟩ := tail_int_56d hd (e := 2 * γ + 2 * s) (by linarith)
  refine ⟨C, hC, fun R hR n => ?_⟩
  have hNp := hN.pos n
  have hm : MeasurableSet {ω : V | R * N n < ‖ω‖} := measurableSet_lt measurable_const measurable_norm
  have hfr : Module.finrank ℝ V = d := by simp
  have hi : Integrable (fun ω : V => (N n ^ s) ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ + 2 * s))) :=
    (integrable_one_add_norm (by rw [hfr]; linarith)).const_mul _
  have hc : Continuous fun ω : V => (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 :=
    ((continuous_mEnv _ _).mul (phi_continuous_56d _ _ _)).pow 2
  have hpt : ∀ ω ∈ gridCube (d := d) (h n) 0 ∩ {ω | R * N n < ‖ω‖}, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 ≤
      (N n ^ s) ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ + 2 * s)) := fun ω hω => by
    have h1 : phi_56d s (N n) (h n) ω ≤ N n ^ s * mEnv (h n) s ω := min_le_right _ _
    have h2 := mEnv_nonneg (d := d) (h n) γ ω
    refine (pow_le_pow_left₀ (mul_nonneg h2 (phi_nonneg_56d hNp.le ω)) (mul_le_mul_of_nonneg_left h1 h2) 2).trans (le_of_eq ?_)
    rw [mEnv_eq_on_cube (hh n) hω.1, mEnv_eq_on_cube (hh n) hω.1, mul_left_comm, mul_pow, ← rpow_add (by positivity),
      ← rpow_natCast ((1 + ‖ω‖) ^ _) 2, ← rpow_mul (by positivity)]
    congr 2; push_cast; ring
  calc _ ≤ ∫ ω in gridCube (d := d) (h n) 0 ∩ {ω | R * N n < ‖ω‖}, (N n ^ s) ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ + 2 * s)) :=
        setIntegral_mono_on ((integrableOn_gridCube hc (h n) 0).mono_set inter_subset_left) hi.integrableOn
          ((gridCube_measurable _ _).inter hm) hpt
    _ ≤ ∫ ω in {ω : V | R * N n < ‖ω‖}, (N n ^ s) ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ + 2 * s)) :=
        setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall inter_subset_right)
    _ ≤ (N n ^ s) ^ 2 * (C * (R * N n) ^ ((d : ℝ) - (2 * γ + 2 * s))) := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (H _ (by positivity)) (by positivity)
    _ = _ := by
        rw [mul_rpow hR.le hNp.le, show (d : ℝ) - (2 * γ + 2 * s) = d - 2 * γ - 2 * s by ring,
          show N n ^ ((d : ℝ) - 2 * γ) = N n ^ ((d : ℝ) - 2 * γ - 2 * s) * (N n ^ s) ^ 2 by
            rw [← rpow_natCast (N n ^ s) 2, ← rpow_mul hNp.le, ← rpow_add hNp]; congr 1; push_cast; ring]
        ring

/-- `∫_{C_h, |ω|≤M}(m_γφ_h)² ≤ ∫_{|ω|≤M}(1+|ω|)^{-2γ}`. -/
lemma env_ball_56d {γ : ℝ} (hγ : 0 ≤ γ) (M : ℝ) (n : ℕ) :
    ∫ ω in gridCube (d := d) (h n) 0 ∩ closedBall 0 M, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 ≤
      ∫ ω in closedBall (0 : V) M, (1 + ‖ω‖) ^ (-(2 * γ)) := by
  have hNp := hN.pos n
  have hc : Continuous fun ω : V => (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 :=
    ((continuous_mEnv _ _).mul (phi_continuous_56d _ _ _)).pow 2
  have hi : IntegrableOn (fun ω : V => (1 + ‖ω‖) ^ (-(2 * γ))) (closedBall 0 M) :=
    (wpow_cont_56d _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine (setIntegral_mono_on ((integrableOn_gridCube hc (h n) 0).mono_set inter_subset_left) (hi.mono_set inter_subset_right)
    ((gridCube_measurable _ _).inter isClosed_closedBall.measurableSet) fun ω hω => ?_).trans
    (setIntegral_mono_set hi (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall inter_subset_right))
  have h2 := mEnv_nonneg (d := d) (h n) γ ω
  refine (pow_le_pow_left₀ (mul_nonneg h2 (phi_nonneg_56d hNp.le ω)) (mul_le_of_le_one_right h2 (phi_le_one_56d _ _ _ _)) 2).trans
    (le_of_eq ?_)
  rw [mEnv_eq_on_cube (hh n) hω.1, ← rpow_natCast, ← rpow_mul (by positivity)]
  congr 1; push_cast; ring

lemma env_split_56d {γ : ℝ} (M : ℝ) (n : ℕ) : ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 =
    (∫ ω in gridCube (d := d) (h n) 0 ∩ closedBall 0 M, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2) +
      ∫ ω in gridCube (d := d) (h n) 0 ∩ {ω | M < ‖ω‖}, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 := by
  have hc : Continuous fun ω : V => (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 :=
    ((continuous_mEnv _ _).mul (phi_continuous_56d _ _ _)).pow 2
  have h1 := (integral_inter_add_sdiff isClosed_closedBall.measurableSet (integrableOn_gridCube hc (h n) 0) (t := closedBall (0 : V) M)).symm
  rw [h1]; congr 2
  congr 1
  ext ω; simp [and_comm]

/-- `∫_{C_h}(m_γφ_h)² ≤ CN_h^{d-2γ}`, `2γ < d`. -/
theorem env_upper_56d (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ < d) : ∃ C ≥ (0 : ℝ), ∀ n,
    ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 ≤ C * N n ^ ((d : ℝ) - 2 * γ) := by
  obtain ⟨C1, hC1, H1⟩ := ball_int_56d hd hγ hγd
  obtain ⟨C2, hC2, H2⟩ := env_tail_56d hN hs hh hh1 hd hγ
  refine ⟨C1 + C2, by positivity, fun n => ?_⟩
  rw [env_split_56d hN hs hh hh1 (N n) n, add_mul]
  have h2 := H2 1 one_pos n
  rw [one_mul, one_rpow, mul_one] at h2
  exact add_le_add ((env_ball_56d hN hs hh hh1 hγ _ n).trans (H1 _ (hN.pos n))) h2

/-- `∫_{C_h}(m_γφ_h)² ≤ C(1+log N_h)`, `2γ = d`. -/
theorem env_upper_crit_56d (hd : 1 ≤ d) {γ : ℝ} (hγd : 2 * γ = d) : ∃ C ≥ (0 : ℝ), ∀ n, 1 ≤ N n →
    ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 ≤ C * (1 + Real.log (N n)) := by
  have hγ : 0 ≤ γ := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  obtain ⟨C1, hC1, H1⟩ := crit_int_56d hd
  obtain ⟨C2, hC2, H2⟩ := env_tail_56d hN hs hh hh1 hd hγ
  refine ⟨2 * C1 + C2, by positivity, fun n hn => ?_⟩
  rw [env_split_56d hN hs hh hh1 (N n) n]
  have h2 := H2 1 one_pos n
  rw [one_mul, one_rpow, mul_one, show (d : ℝ) - 2 * γ = 0 by linarith, rpow_zero, mul_one] at h2
  have hl := Real.log_nonneg hn
  have h3 := env_ball_56d hN hs hh hh1 hγ (N n) n
  rw [hγd] at h3
  have hsub : closedBall (0 : V) (N n) ⊆ ball 0 (2 * N n) := closedBall_subset_ball (by linarith [hN.pos n])
  have h4 : ∫ ω in closedBall (0 : V) (N n), (1 + ‖ω‖) ^ (-(d : ℝ)) ≤ ∫ ω in ball (0 : V) (2 * N n), (1 + ‖ω‖) ^ (-(d : ℝ)) :=
    setIntegral_mono_set (((wpow_cont_56d _).continuousOn.integrableOn_compact (isCompact_closedBall _ (2 * N n))).mono_set
      ball_subset_closedBall) (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall hsub)
  have h5 := H1 (2 * N n) (by linarith)
  have h6 : Real.log (2 * N n) ≤ 1 + Real.log (N n) := by
    rw [Real.log_mul (by norm_num) (hN.pos n).ne']; linarith [Real.log_two_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_left h6 hC1, mul_nonneg hC1 hl, mul_nonneg hC2 hl]

/-- `∫_{C_h}(m_γφ_h)² ≥ c log N_h` for large `n`, `2γ = d`. -/
theorem env_lower_crit_56d (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) {γ : ℝ} (hγd : 2 * γ = d) : ∃ c > (0 : ℝ), ∀ᶠ n in atTop,
    c * Real.log (N n) ≤ ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hγ : 0 ≤ γ := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hfr : Module.finrank ℝ V = d := by simp
  obtain ⟨c, hc, ρ, hρ, hρ1, H⟩ := int_env_lower_56d hN hs hh hh1 hγ
  have hB : 0 < volume.real (ball (0 : V) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : V) one_pos).ne' measure_ball_lt_top.ne
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set c0 := (d : ℝ) * volume.real (ball (0 : V) 1) / 2 ^ d
  have hc0 : 0 < c0 := by positivity
  have hNt := hN.tendsto hs hh hh1 hd htend
  refine ⟨c * (c0 / 2), by positivity, ?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp hNt).eventually_ge_atTop (-2 * Real.log ρ), hNt.eventually_ge_atTop (1 / ρ)] with n h1 h2
  have h3 : 1 ≤ ρ * N n := by rw [div_le_iff₀ hρ] at h2; linarith
  refine le_trans ?_ (H n)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have h4 := log_le_integral_annulus_wpow (volume : Measure V) h3
  rw [hfr] at h4
  have hsub : (annulus 1 (ρ * N n) : Set V) ⊆ ball 0 (ρ * N n) := fun x hx => mem_ball_zero_iff.2 hx.2
  have h5 : ∫ ω in annulus 1 (ρ * N n), (1 + ‖ω‖) ^ (-(d : ℝ)) ≤ ∫ ω in ball (0 : V) (ρ * N n), (1 + ‖ω‖) ^ (-(d : ℝ)) :=
    setIntegral_mono_set (((wpow_cont_56d _).continuousOn.integrableOn_compact (isCompact_closedBall _ (ρ * N n))).mono_set
      ball_subset_closedBall) (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall hsub)
  rw [hγd]
  refine le_trans ?_ (h4.trans h5)
  rw [Real.log_mul hρ.ne' (hN.pos n).ne']
  simp only [Function.comp_apply] at h1
  nlinarith

end Scale

end MLEJets.Bridge
end
