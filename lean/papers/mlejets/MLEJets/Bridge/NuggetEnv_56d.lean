import MLEJets.Bridge.NuggetFold_56d

/-!
# `thm:nugget`: the envelope system `(m_aφ_h, Δ_{h,aa})`

Paper: `supp/part2.tex`, proof of `thm:nugget` ((e1)–(e4) with noise). `φ_h = min{1, (N_h/(1+dist(ω,Λ_h^*)))^{2β}}`, `N_h ≍ h^{-d/(2β)}`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton Metric

variable {d : ℕ}

/-- `φ_h(ω) = min{1, (N_h/(1+dist(ω,Λ_h^*)))^{s}}`, `s = 2β`. -/
def phi_56d (s N h : ℝ) (ω : Fin d → ℝ) : ℝ := min 1 (N ^ s * mEnv h s ω)

lemma phi_nonneg_56d {s N h : ℝ} (hN : 0 ≤ N) (ω : Fin d → ℝ) : 0 ≤ phi_56d s N h ω :=
  le_min zero_le_one (mul_nonneg (rpow_nonneg hN _) (mEnv_nonneg _ _ _))

lemma phi_le_one_56d (s N h : ℝ) (ω : Fin d → ℝ) : phi_56d s N h ω ≤ 1 := min_le_left _ _

lemma phi_continuous_56d (s N h : ℝ) : Continuous (phi_56d (d := d) s N h) :=
  continuous_const.min (continuous_const.mul (continuous_mEnv h s))

lemma phi_shift_56d {s N h : ℝ} (hs : 0 ≤ s) (hN : 0 ≤ N) (ω ξ : Fin d → ℝ) :
    phi_56d s N h (ω + ξ) ≤ (1 + ‖ξ‖) ^ s * phi_56d s N h ω := by
  have h1 : 1 ≤ (1 + ‖ξ‖) ^ s := one_le_rpow (by linarith [norm_nonneg ξ]) hs
  unfold phi_56d
  rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ (1 + ‖ξ‖) ^ s)]
  refine min_le_min (by linarith) ?_
  have h2 := (mEnv_shift (h := h) hs ω ξ).2
  calc N ^ s * mEnv h s (ω + ξ) ≤ N ^ s * ((1 + ‖ξ‖) ^ s * mEnv h s ω) := mul_le_mul_of_nonneg_left h2 (rpow_nonneg hN _)
    _ = _ := by ring

/-- The splitting of (e3) for an envelope with values in `[0,1]`. -/
lemma split_m1_56d {h R : ℝ} (hh : 0 < h) (hR : 0 < R) {M : (Fin d → ℝ) → ℝ} (hMc : Continuous M) (hM0 : ∀ ω, 0 ≤ M ω)
    (hM1 : ∀ ω, M ω ≤ 1) :
    ∫ ω in gridCube (d := d) h 0, M ω ^ 2 * mEnv h 1 ω ^ 2 ≤
      (2 * R) ^ d + (∫ ω in gridCube (d := d) h 0, M ω ^ 2) / (1 + R) ^ 2 := by
  set B : Set (Fin d → ℝ) := Metric.closedBall 0 R
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hcont : Continuous fun ω => M ω ^ 2 := hMc.pow 2
  have hint1 : IntegrableOn (fun ω => M ω ^ 2 * mEnv h 1 ω ^ 2) (gridCube (d := d) h 0) :=
    integrableOn_gridCube (hcont.mul ((continuous_mEnv h 1).pow 2)) h 0
  have hint2 : IntegrableOn (fun ω => M ω ^ 2) (gridCube (d := d) h 0) := integrableOn_gridCube hcont h 0
  have hind : IntegrableOn (B.indicator fun _ => (1 : ℝ)) (gridCube (d := d) h 0) :=
    (integrableOn_gridCube continuous_const h 0).indicator hBm
  have hpt : ∀ ω ∈ gridCube (d := d) h 0, M ω ^ 2 * mEnv h 1 ω ^ 2 ≤
      B.indicator (fun _ => (1 : ℝ)) ω + M ω ^ 2 / (1 + R) ^ 2 := by
    intro ω hωc
    have h10 := mEnv_nonneg (d := d) h 1 ω
    have h11 := mEnv_le_one (d := d) (h := h) zero_le_one ω
    have a1 : M ω ^ 2 ≤ 1 := pow_le_one₀ (hM0 ω) (hM1 ω)
    have a2 : mEnv h 1 ω ^ 2 ≤ 1 := pow_le_one₀ h10 h11
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      have : M ω ^ 2 * mEnv h 1 ω ^ 2 ≤ 1 := mul_le_one₀ a1 (sq_nonneg _) a2
      have : 0 ≤ M ω ^ 2 / (1 + R) ^ 2 := by positivity
      linarith
    · rw [Set.indicator_of_notMem hω, zero_add]
      have hωR : R < ‖ω‖ := by simpa [B] using hω
      have hm1 : mEnv h 1 ω ≤ (1 + R)⁻¹ := by
        rw [mEnv_eq_on_cube hh hωc, rpow_neg_one]
        exact inv_anti₀ (by positivity) (by linarith)
      have : mEnv h 1 ω ^ 2 ≤ ((1 + R) ^ 2)⁻¹ := by
        rw [← inv_pow]; exact pow_le_pow_left₀ h10 hm1 2
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  calc _ ≤ ∫ ω in gridCube h 0, (B.indicator (fun _ => (1 : ℝ)) ω + M ω ^ 2 / (1 + R) ^ 2) :=
        setIntegral_mono_on hint1 (hind.add (hint2.div_const _)) (gridCube_measurable h 0) hpt
    _ = (∫ ω in gridCube h 0, B.indicator (fun _ => (1 : ℝ)) ω) + (∫ ω in gridCube (d := d) h 0, M ω ^ 2) / (1 + R) ^ 2 := by
        rw [integral_add hind (hint2.div_const _), integral_div]
    _ ≤ _ := by
        gcongr
        rw [setIntegral_indicator hBm, setIntegral_const, smul_eq_mul, mul_one]
        calc volume.real (gridCube h 0 ∩ B) ≤ volume.real B :=
              measureReal_mono Set.inter_subset_right (by
                rw [Real.volume_pi_closedBall _ hR.le]; exact ENNReal.ofReal_ne_top)
          _ = (2 * R) ^ d := by
              rw [measureReal_def, Real.volume_pi_closedBall _ hR.le, Fintype.card_fin,
                ENNReal.toReal_ofReal (by positivity)]

/-- An envelope system from (e1), (e2), (e4) and `Δ → 0`, for envelopes with values in `[0,1]`. -/
lemma gridEnvSys_of_56d {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) {M : ℕ → (Fin d → ℝ) → ℝ} {Δ : ℕ → ℝ} {A C : ℝ}
    (hMc : ∀ n, Continuous (M n)) (hM0 : ∀ n ω, 0 ≤ M n ω) (hM1 : ∀ n ω, M n ω ≤ 1) (hΔ : ∀ n, 0 < Δ n)
    (e1 : ∀ n ω ξ, M n (ω + ξ) ≤ (1 + ‖ξ‖) ^ A * M n ω)
    (e2 : ∀ n, Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, M n ω ^ 2 ≤ C) (hΔ0 : Tendsto Δ atTop (𝓝 0))
    (e4 : ∃ C, ∀ δ, 0 < δ → δ ≤ 1 / 2 → ∀ n, ∀ ω ∈ gridCube (h n) 0 \ gridCube (h n) δ,
      Δ n * M n ω ≤ C * h n ^ ((d : ℝ) / 2)) : GridEnvSys (d := d) h M Δ A := by
  refine ⟨⟨1, fun n ω ξ => by rw [one_mul]; exact e1 n ω ξ⟩, ⟨C, e2⟩, ?_, ?_, e4⟩
  · refine tendsto_mul_of_split (I := fun n => ∫ ω in gridCube (d := d) (h n) 0, M n ω ^ 2) (C := C) (fun R => (2 * R) ^ d)
      (by simpa using hΔ0.pow 2) (fun n => sq_nonneg _)
      (fun n => setIntegral_nonneg (gridCube_measurable _ _) fun ω _ => by positivity)
      e2 (fun R hR n => split_m1_56d (hh n) hR (hMc n) (hM0 n) (hM1 n))
  · intro ε hε
    filter_upwards [hΔ0.eventually (gt_mem_nhds hε)] with n hn ω
    exact (mul_le_of_le_one_right (hΔ n).le (hM1 n ω)).trans hn.le

/-- `N_h ≍ h^{-d/s}`, `s = 2β`, in the form `c₁ ≤ N_h^sh^d ≤ c₂`. -/
structure NoiseFreq_56d (d : ℕ) (s : ℝ) (h N : ℕ → ℝ) (c₁ c₂ : ℝ) : Prop where
  c₁_pos : 0 < c₁
  pos : ∀ n, 0 < N n
  lo : ∀ n, c₁ ≤ N n ^ s * h n ^ d
  hi : ∀ n, N n ^ s * h n ^ d ≤ c₂

section Scale

variable {s c₁ c₂ : ℝ} {h N : ℕ → ℝ} (hN : NoiseFreq_56d d s h N c₁ c₂) (hs : (d : ℝ) < s) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
include hN hs hh hh1

lemma s_pos_56d : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs

lemma NoiseFreq_56d.c₂_pos : 0 < c₂ := hN.c₁_pos.trans_le ((hN.lo 0).trans (hN.hi 0))

/-- `N_hh ≤ X`. -/
lemma NoiseFreq_56d.Nh_le (n : ℕ) : N n * h n ≤ c₂ ^ (1 / s) := by
  have hs0 := s_pos_56d hN hs hh hh1
  have hNh : 0 < N n * h n := mul_pos (hN.pos n) (hh n)
  have h1 : (N n * h n) ^ s ≤ c₂ := by
    rw [mul_rpow (hN.pos n).le (hh n).le]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (hN.pos n).le _)) (hN.hi n)
    rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_ge (hh n) (hh1 n) hs.le
  calc N n * h n = ((N n * h n) ^ s) ^ (1 / s) := by rw [← rpow_mul hNh.le, mul_one_div_cancel hs0.ne', rpow_one]
    _ ≤ _ := rpow_le_rpow (by positivity) h1 (by positivity)

/-- `N_h ≥ Y > 0`. -/
lemma NoiseFreq_56d.N_ge (n : ℕ) : c₁ ^ (1 / s) ≤ N n := by
  have hs0 := s_pos_56d hN hs hh hh1
  have hNp := hN.pos n
  have h1 : c₁ ≤ N n ^ s := (hN.lo n).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (hh n).le (hh1 n)))
  calc c₁ ^ (1 / s) ≤ (N n ^ s) ^ (1 / s) := rpow_le_rpow hN.c₁_pos.le h1 (by positivity)
    _ = N n := by rw [← rpow_mul hNp.le, mul_one_div_cancel hs0.ne', rpow_one]

lemma NoiseFreq_56d.tendsto (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) : Tendsto N atTop atTop := by
  have hs0 := s_pos_56d hN hs hh hh1
  have h1 : Tendsto (fun n => (h n ^ d)⁻¹) atTop atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => pow_pos (hh n) d⟩)
    have h0 := htend.pow d
    rw [zero_pow (by omega : d ≠ 0)] at h0; exact h0
  have h2 : Tendsto (fun n => (c₁ * (h n ^ d)⁻¹) ^ (1 / s)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (h1.const_mul_atTop hN.c₁_pos)
  refine tendsto_atTop_mono (fun n => ?_) h2
  have hNp := hN.pos n
  have hhd := pow_pos (hh n) d
  calc (c₁ * (h n ^ d)⁻¹) ^ (1 / s) ≤ (N n ^ s) ^ (1 / s) := rpow_le_rpow (by have := hN.c₁_pos; positivity) (by
        rw [← div_eq_mul_inv, div_le_iff₀ hhd]; exact hN.lo n) (by positivity)
    _ = N n := by rw [← rpow_mul hNp.le, mul_one_div_cancel hs0.ne', rpow_one]

/-- **`∫_{C_h}(m_γφ_h)² ≥ c∫_{|ω|<ρN_h}(1+|ω|)^{-2γ}`.** -/
theorem int_env_lower_56d {γ : ℝ} (hγ : 0 ≤ γ) : ∃ c > 0, ∃ ρ > 0, ρ ≤ 1 ∧ ∀ n, c * ∫ ω in ball (0 : Fin d → ℝ) (ρ * N n), (1 + ‖ω‖) ^ (-(2 * γ)) ≤
    ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 := by
  have hs0 := s_pos_56d hN hs hh hh1
  set X := c₂ ^ (1 / s)
  set Y := c₁ ^ (1 / s)
  have hX : 0 < X := rpow_pos_of_pos (hN.c₂_pos hs hh hh1) _
  have hY : 0 < Y := rpow_pos_of_pos hN.c₁_pos _
  set ρ := min 1 (π / X)
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  set p := (Y / (1 + Y)) ^ s
  have hp : 0 < p := by positivity
  have hp1 : p ≤ 1 := rpow_le_one (by positivity) ((div_le_one (by positivity)).2 (by linarith)) hs0.le
  refine ⟨p ^ 2, by positivity, ρ, hρ, min_le_left _ _, fun n => ?_⟩
  have hNp := hN.pos n
  have hρN : ρ * N n ≤ π / h n := by
    rw [le_div_iff₀ (hh n), mul_assoc]
    calc ρ * (N n * h n) ≤ π / X * X := mul_le_mul (min_le_right _ _) (hN.Nh_le hs hh hh1 n)
          (mul_nonneg hNp.le (hh n).le) (by positivity)
      _ = π := by field_simp
  have hsub : ball (0 : Fin d → ℝ) (ρ * N n) ⊆ gridCube (h n) 0 := fun ω hω => by
    have := hh n
    rw [mem_gridCube (by simp; positivity)]
    simp only [sub_zero, one_mul]
    exact (mem_ball_zero_iff.1 hω).le.trans hρN
  have hc : Continuous fun ω : Fin d → ℝ => (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 :=
    ((continuous_mEnv _ _).mul (phi_continuous_56d _ _ _)).pow 2
  have hint := integrableOn_gridCube hc (h n) 0
  have hc2 : Continuous fun ω : Fin d → ℝ => (1 + ‖ω‖) ^ (-(2 * γ)) :=
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  refine le_trans ?_ (setIntegral_mono_set hint (Eventually.of_forall fun ω => sq_nonneg _) (Eventually.of_forall hsub))
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((hc2.const_mul _ |>.integrableOn_Icc (a := fun _ => -(π / h n)) (b := fun _ => π / h n)).mono_set
    (hsub.trans (by simp [gridCube]))) (hint.mono_set hsub) measurableSet_ball fun ω hω => ?_
  have hωn := (mem_ball_zero_iff.1 hω).le
  rw [mEnv_eq_on_cube (hh n) (hsub hω), mul_pow, mul_comm]
  have e1 : ((1 + ‖ω‖) ^ (-γ)) ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ)) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]; congr 1; push_cast; ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (le_min hp1 ?_) 2) (by positivity)
  rw [mEnv_eq_on_cube (hh n) (hsub hω), rpow_neg (by positivity), ← div_eq_mul_inv, ← div_rpow hNp.le (by positivity)]
  refine rpow_le_rpow (by positivity) ?_ hs0.le
  have hYN : Y ≤ N n := hN.N_ge hs hh hh1 n
  have hωN : ‖ω‖ ≤ N n := hωn.trans (mul_le_of_le_one_left hNp.le (min_le_left _ _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [norm_nonneg ω]

/-- `∫_{C_h}(m_γφ_h)² ≥ cN_h^{d-2γ}`. -/
theorem int_env_pow_56d {γ : ℝ} (hγ : 0 ≤ γ) : ∃ c > 0, ∀ n, c * N n ^ ((d : ℝ) - 2 * γ) ≤
    ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 := by
  obtain ⟨c, hc, ρ, hρ, hρ1, H⟩ := int_env_lower_56d hN hs hh hh1 hγ
  set Y := c₁ ^ (1 / s)
  have hY : 0 < Y := rpow_pos_of_pos hN.c₁_pos _
  refine ⟨c * ((2 * ρ) ^ d * (1 / Y + 1) ^ (-(2 * γ))), by positivity, fun n => le_trans ?_ (H n)⟩
  have hNp := hN.pos n
  have hYN : Y ≤ N n := hN.N_ge hs hh hh1 n
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have hv : volume.real (ball (0 : Fin d → ℝ) (ρ * N n)) = (2 * (ρ * N n)) ^ d := by
    rw [measureReal_def, Real.volume_pi_ball _ (by positivity), Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]
  have hlow : ∀ ω ∈ ball (0 : Fin d → ℝ) (ρ * N n), ((1 / Y + 1) * N n) ^ (-(2 * γ)) ≤ (1 + ‖ω‖) ^ (-(2 * γ)) := fun ω hω => by
    refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    have h1 : ‖ω‖ ≤ N n := (mem_ball_zero_iff.1 hω).le.trans (mul_le_of_le_one_left hNp.le hρ1)
    have h2 : 1 ≤ 1 / Y * N n := by rw [one_div_mul_eq_div, one_le_div hY]; exact hYN
    linarith
  have hc2 : Continuous fun ω : Fin d → ℝ => (1 + ‖ω‖) ^ (-(2 * γ)) :=
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0 : ℝ) < 1 + ‖ω‖).ne'
  have h3 := setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne hlow
    ((hc2.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : Fin d → ℝ) (ρ * N n))).mono_set
      ball_subset_closedBall)
  refine le_trans (le_of_eq ?_) h3
  rw [hv, mul_rpow (by positivity) hNp.le, ← mul_assoc 2 ρ, mul_pow, sub_eq_add_neg, rpow_add hNp, rpow_natCast]
  ring

/-- `∫_{C_h}(m_γφ_h)² → ∞` for `2γ ≤ d`. -/
theorem int_env_tendsto_56d (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) :
    Tendsto (fun n => ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2) atTop atTop := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨c, hc, ρ, hρ, hρ1, H⟩ := int_env_lower_56d hN hs hh hh1 hγ
  have h1 := (tendsto_integral_ball_wpow_atTop (volume : Measure (Fin d → ℝ)) hγ (by simpa using hγd)).comp
    ((hN.tendsto hs hh hh1 hd htend).const_mul_atTop hρ)
  exact tendsto_atTop_mono H (h1.const_mul_atTop hc)

/-- **(e1)–(e4) for `(m_γφ_h, Δ_h)`** (jet coordinates). -/
theorem env_jet_56d (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) {Δ : ℕ → ℝ}
    (hΔ : ∀ n, 0 < Δ n) {C : ℝ}
    (hC : ∀ n, Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 ≤ C) :
    Tendsto Δ atTop (𝓝 0) ∧
      GridEnvSys (d := d) h (fun n ω => mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) Δ (γ + s) := by
  have hs0 := s_pos_56d hN hs hh hh1
  have hN0 : ∀ n, 0 ≤ N n := fun n => (hN.pos n).le
  obtain ⟨cL, hcL, hL⟩ := int_env_pow_56d hN hs hh hh1 hγ
  have hI := int_env_tendsto_56d hN hs hh hh1 hd htend hγ hγd
  set I : ℕ → ℝ := fun n => ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2
  have hI0 : ∀ n, 0 < I n := fun n => lt_of_lt_of_le (mul_pos hcL (rpow_pos_of_pos (hN.pos n) _)) (hL n)
  have hC0 : 0 ≤ C := le_trans (by have := hΔ 0; have := hI0 0; positivity) (hC 0)
  have hΔ2 : ∀ n, Δ n ^ 2 ≤ C / I n := fun n => by rw [le_div_iff₀ (hI0 n)]; exact hC n
  have hΔ2t : Tendsto (fun n => Δ n ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) hΔ2 (tendsto_const_nhds.div_atTop hI)
  have hΔt : Tendsto Δ atTop (𝓝 0) := by
    have := hΔ2t.sqrt
    simp only [Real.sqrt_zero] at this
    exact this.congr fun n => Real.sqrt_sq (hΔ n).le
  refine ⟨hΔt, gridEnvSys_of_56d hh (fun n => (continuous_mEnv _ _).mul (phi_continuous_56d _ _ _))
    (fun n ω => mul_nonneg (mEnv_nonneg _ _ _) (phi_nonneg_56d (hN0 n) ω))
    (fun n ω => mul_le_one₀ (mEnv_le_one hγ ω) (phi_nonneg_56d (hN0 n) ω) (phi_le_one_56d _ _ _ ω)) hΔ
    (fun n ω ξ => ?_) hC hΔt ?_⟩
  · have h1 := (mEnv_shift (h := h n) hγ ω ξ).2
    have h2 := phi_shift_56d (h := h n) hs0.le (hN0 n) ω ξ
    calc _ ≤ ((1 + ‖ξ‖) ^ γ * mEnv (h n) γ ω) * ((1 + ‖ξ‖) ^ s * phi_56d s (N n) (h n) ω) :=
          mul_le_mul h1 h2 (phi_nonneg_56d (hN0 n) _) (mul_nonneg (by positivity) (mEnv_nonneg _ _ _))
      _ = _ := by rw [rpow_add (by positivity)]; ring
  · set X := c₂ ^ (1 / s)
    have hX : 0 < X := rpow_pos_of_pos (hN.c₂_pos hs hh hh1) _
    set e := 2 * γ + 2 * s - d with he
    have he0 : 0 ≤ e := by linarith
    set Q := (2 / π) ^ (2 * γ + 2 * s)
    refine ⟨Real.sqrt (C / cL * Q * X ^ e), fun δ hδ0 hδ n ω hω => ?_⟩
    have hn := hh n
    have hNp := hN.pos n
    have hm := mEnv_le_outer hn hγ hδ0 hδ hω
    have hms := mEnv_le_outer hn hs0.le hδ0 hδ hω
    have hm0 := mEnv_nonneg (d := d) (h n) γ ω
    have hf : phi_56d s (N n) (h n) ω ≤ N n ^ s * (2 * h n / π) ^ s :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hms (by positivity))
    have hf0 := phi_nonneg_56d (s := s) (h := h n) (hN0 n) ω
    have hsq : (Δ n * (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω)) ^ 2 ≤ C / cL * Q * X ^ e * h n ^ d := by
      have a1 : Δ n ^ 2 ≤ C / (cL * N n ^ ((d : ℝ) - 2 * γ)) :=
        (hΔ2 n).trans (div_le_div_of_nonneg_left hC0 (by positivity) (hL n))
      have a2 : (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 ≤ ((2 * h n / π) ^ γ * (N n ^ s * (2 * h n / π) ^ s)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hm0 hf0) (mul_le_mul hm hf hf0 (by positivity)) 2
      have a3 : ((2 * h n / π) ^ γ * (N n ^ s * (2 * h n / π) ^ s)) ^ 2 = Q * (h n ^ d * (N n ^ ((d : ℝ) - 2 * γ) * (N n * h n) ^ e)) := by
        have b1 : ((2 * h n / π) ^ γ * (N n ^ s * (2 * h n / π) ^ s)) ^ 2 = N n ^ (2 * s) * (2 * h n / π) ^ (2 * γ + 2 * s) := by
          rw [rpow_add (by positivity), mul_comm 2 s, mul_comm 2 γ, rpow_mul hNp.le, rpow_mul (by positivity : 0 ≤ 2 * h n / π),
            rpow_mul (by positivity : 0 ≤ 2 * h n / π), rpow_two, rpow_two, rpow_two]; ring
        rw [b1, show 2 * h n / π = 2 / π * h n by ring, mul_rpow (by positivity) hn.le, mul_rpow hNp.le hn.le,
          show N n ^ ((d : ℝ) - 2 * γ) * (N n ^ e * h n ^ e) = N n ^ (2 * s) * h n ^ e by
            rw [← mul_assoc, ← rpow_add hNp]; congr 2; simp only [he]; ring,
          show h n ^ (2 * γ + 2 * s) = h n ^ d * h n ^ e by
            rw [← rpow_natCast, ← rpow_add hn]; congr 1; simp only [he]; ring]
        ring
      have a4 : (N n * h n) ^ e ≤ X ^ e := rpow_le_rpow (by positivity) (hN.Nh_le hs hh hh1 n) he0
      calc (Δ n * (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω)) ^ 2 = Δ n ^ 2 * (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 := by ring
        _ ≤ C / (cL * N n ^ ((d : ℝ) - 2 * γ)) * (Q * (h n ^ d * (N n ^ ((d : ℝ) - 2 * γ) * (N n * h n) ^ e))) := by
            rw [← a3]; exact mul_le_mul a1 a2 (sq_nonneg _) (by positivity)
        _ = C / cL * Q * (N n * h n) ^ e * h n ^ d := by field_simp
        _ ≤ _ := by gcongr
    have hpos : 0 ≤ Δ n * (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) := mul_nonneg (hΔ n).le (mul_nonneg hm0 hf0)
    calc _ = Real.sqrt ((Δ n * (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω)) ^ 2) := (Real.sqrt_sq hpos).symm
      _ ≤ Real.sqrt (C / cL * Q * X ^ e * h n ^ d) := Real.sqrt_le_sqrt hsq
      _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (h n ^ d), ← Real.rpow_natCast (h n) d, ← rpow_mul hn.le]
        ring_nf

end Scale

/-- **(e1)–(e4) for the constant envelope of the noise variance**, `Δ² ≤ Ch^d`. -/
theorem env_noise_56d (hd : 1 ≤ d) {h Δ : ℕ → ℝ} (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0)) (hΔ : ∀ n, 0 < Δ n)
    {C : ℝ} (hC : ∀ n, Δ n ^ 2 ≤ C * h n ^ d) {A : ℝ} (hA : 0 ≤ A) :
    Tendsto Δ atTop (𝓝 0) ∧ GridEnvSys (d := d) h (fun _ _ => 1) Δ A := by
  have hC0 : 0 ≤ C := by
    have h1 := hC 0; have h2 := pow_pos (hh 0) d
    by_contra h3; push Not at h3
    nlinarith [sq_nonneg (Δ 0), mul_neg_of_neg_of_pos h3 h2]
  have hle : ∀ n, Δ n ≤ Real.sqrt C * h n ^ ((d : ℝ) / 2) := fun n => by
    have hn := hh n
    calc Δ n = Real.sqrt (Δ n ^ 2) := (Real.sqrt_sq (hΔ n).le).symm
      _ ≤ Real.sqrt (C * h n ^ d) := Real.sqrt_le_sqrt (hC n)
      _ = _ := by
        rw [Real.sqrt_mul hC0, Real.sqrt_eq_rpow (h n ^ d), ← Real.rpow_natCast (h n) d, ← rpow_mul hn.le]; ring_nf
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hΔt : Tendsto Δ atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hΔ n).le) hle ?_
    have h1 : Tendsto (fun n => h n ^ ((d : ℝ) / 2)) atTop (𝓝 0) := by
      have := htend.rpow_const (p := (d : ℝ) / 2) (Or.inr (by positivity))
      rwa [zero_rpow (by positivity)] at this
    simpa using h1.const_mul (Real.sqrt C)
  refine ⟨hΔt, gridEnvSys_of_56d (C := C * (2 * π) ^ d) hh (fun _ => continuous_const) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hΔ
    (fun n ω ξ => ?_) (fun n => ?_) hΔt ⟨Real.sqrt C, fun δ _ _ n ω _ => by rw [mul_one]; exact hle n⟩⟩
  · rw [mul_one]; exact one_le_rpow (by linarith [norm_nonneg ξ]) hA
  · have hn := hh n
    have hv : volume.real (gridCube (d := d) (h n) 0) = (2 * π / h n) ^ d := by
      rw [measureReal_def, volume_gridCube (by simp; positivity)]; congr 1; ring
    simp only [one_pow]
    rw [setIntegral_const, hv, smul_eq_mul, mul_one]
    calc Δ n ^ 2 * (2 * π / h n) ^ d ≤ C * h n ^ d * (2 * π / h n) ^ d := mul_le_mul_of_nonneg_right (hC n) (by positivity)
      _ = C * (2 * π) ^ d := by rw [mul_assoc, ← mul_pow, show h n * (2 * π / h n) = 2 * π by field_simp]

end MLEJets.Bridge
end
