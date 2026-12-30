import MLEJets.Bridge.MaternNlBetaII_52t

/-!
# The `(1, log)` system on balls, every dimension `d ≥ 1`

* `one_add_abs_log_sq_le_55i`: `(1+|log u|)² ≤ 16u^{-1/2}`, `0 < u ≤ 2`;
* `int_envβ_le_55i`: `∫_{|ω|≤K}(1+|log((1+|ω|)/K)|)² ≤ C K^d`, every `d ≥ 1` (52t: `d ≥ 2`);
* **`quad_tb_55i`**: `x²|B_K| + y²∫_{|ω|≤K}(1+|log((1+|ω|)/K)|)² ≤ C∫_{1≤|ω|≤K}(x + y(2log K − log(a₀+|ω|²)))²` for all
  `x, y` and large `K`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.R55i

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.Bridge.MaternNlBetaR52t

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma one_add_abs_log_sq_le_55i {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 2) :
    (1 + |Real.log u|) ^ 2 ≤ 16 * u ^ (-(1 / 2 : ℝ)) := by
  have h2e : u ^ (-(1 / 2 : ℝ)) = Real.exp (-Real.log u / 4) ^ 2 := by
    rw [Real.rpow_def_of_pos hu, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h2e]
  have h1 := Real.add_one_le_exp (-Real.log u / 4)
  have hp := Real.exp_pos (-Real.log u / 4)
  have key : 1 + |Real.log u| ≤ 4 * Real.exp (-Real.log u / 4) := by
    rcases le_or_gt 1 u with h | h
    · have hl : 0 ≤ Real.log u := Real.log_nonneg h
      have hl2 : Real.log u ≤ Real.log 2 := Real.log_le_log hu hu2
      have h7 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
      rw [abs_of_nonneg hl]; linarith
    · rw [abs_of_neg (Real.log_neg hu h)]; linarith
  calc _ ≤ (4 * Real.exp (-Real.log u / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) key 2
    _ = _ := by ring

lemma continuous_env_55i {K : ℝ} (hK : 0 < K) :
    Continuous fun ω : E => (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 :=
  (continuous_const.add ((Real.continuousOn_log.comp_continuous
    ((continuous_const.add continuous_norm).div_const K) fun ω => by
      have : 0 < (1 + ‖ω‖) / K := by positivity
      exact this.ne').abs)).pow 2

theorem int_envβ_le_55i (hd : 0 < d) : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ K : ℝ, 1 ≤ K →
    ∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 ≤ Cb * K ^ d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdh : (0 : ℝ) < (d : ℝ) - 1 / 2 := by linarith
  set Vb1 := volume.real {ω : E | ‖ω‖ ≤ 1}
  have hVb1 : 0 ≤ Vb1 := measureReal_nonneg
  have hVd := MLEJets.Part1Lower.Vd_nonneg d
  refine ⟨16 * (Vb1 + MLEJets.Part1Lower.Vd d * 2 ^ d / ((d : ℝ) - 1 / 2)), by positivity, fun K hK => ?_⟩
  have hK0 : 0 < K := by linarith
  set g : E → ℝ := fun ω => (1 + ‖ω‖) ^ (-(1 / 2 : ℝ))
  have hgc : Continuous g := (continuous_const.add continuous_norm).rpow_const fun ω =>
    Or.inl (by positivity : (0:ℝ) < 1 + ‖ω‖).ne'
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => by simp only [g]; positivity
  have step1 : ∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 ≤
      ∫ ω in {ω : E | ‖ω‖ ≤ K}, 16 * K ^ (1 / 2 : ℝ) * g ω := by
    refine setIntegral_mono_on (integrableOn_cont_ball (continuous_env_55i hK0) K)
      (integrableOn_cont_ball (continuous_const.mul hgc) K) (measurableSet_setBall K) fun ω hω => ?_
    have hω' : ‖ω‖ ≤ K := hω
    have hu : 0 < (1 + ‖ω‖) / K := by positivity
    have hu2 : (1 + ‖ω‖) / K ≤ 2 := by rw [div_le_iff₀ hK0]; linarith
    refine (one_add_abs_log_sq_le_55i hu hu2).trans (le_of_eq ?_)
    simp only [g]
    rw [Real.div_rpow (by positivity) hK0.le, Real.rpow_neg hK0.le, div_inv_eq_mul]; ring
  rw [integral_const_mul] at step1
  have hsub : {ω : E | ‖ω‖ ≤ K} ⊆ {ω : E | ‖ω‖ ≤ 1} ∪ closedAnnulus 1 K := by
    intro ω hω
    by_cases h : ‖ω‖ ≤ 1
    · exact Or.inl h
    · exact Or.inr ⟨(not_le.1 h).le, hω⟩
  have i1 : IntegrableOn g {ω : E | ‖ω‖ ≤ 1} := integrableOn_cont_ball hgc 1
  have i2 : IntegrableOn g (closedAnnulus 1 K : Set E) := integrableOn_cont_annulus hgc _ _
  have s2 : ∫ ω in {ω : E | ‖ω‖ ≤ K}, g ω ≤ ∫ ω in {ω : E | ‖ω‖ ≤ 1} ∪ closedAnnulus 1 K, g ω :=
    setIntegral_mono_set (i1.union i2) (Eventually.of_forall hg0) (Eventually.of_forall fun x hx => hsub hx)
  have s3 := setIntegral_union_le' hg0 i1 i2
  have s4 : ∫ ω in {ω : E | ‖ω‖ ≤ 1}, g ω ≤ Vb1 := by
    have : ∫ ω in {ω : E | ‖ω‖ ≤ 1}, g ω ≤ ∫ ω in {ω : E | ‖ω‖ ≤ 1}, (1 : ℝ) :=
      setIntegral_mono_on i1 (integrableOn_const (isCompact_setBall 1).measure_lt_top.ne)
        (measurableSet_setBall 1) fun ω _ => by
          simp only [g]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by norm_num)
    simpa using this
  have s5 := MLEJets.Part1Lower.integral_wpow_annulus_le_pow hd (p := 1 / 2) (by norm_num) (by linarith) hK
  have hKK : K ^ (1 / 2 : ℝ) * K ^ ((d : ℝ) - 1 / 2) = K ^ d := by
    rw [← Real.rpow_add hK0, ← Real.rpow_natCast]; congr 1; ring
  have hKh : K ^ (1 / 2 : ℝ) ≤ K ^ d := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have hK2 : 0 ≤ K ^ (1 / 2 : ℝ) := by positivity
  have hsum : ∫ ω in {ω : E | ‖ω‖ ≤ K}, g ω ≤ Vb1 +
      MLEJets.Part1Lower.Vd d * 2 ^ d * K ^ ((d : ℝ) - 1 / 2) / ((d : ℝ) - 1 / 2) := by
    simp only [g] at s2 s3 s4 ⊢; linarith
  refine step1.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_)
  have e : 16 * K ^ (1 / 2 : ℝ) * (Vb1 + MLEJets.Part1Lower.Vd d * 2 ^ d * K ^ ((d : ℝ) - 1 / 2) / ((d : ℝ) - 1 / 2)) =
      16 * Vb1 * K ^ (1 / 2 : ℝ) + 16 * (MLEJets.Part1Lower.Vd d * 2 ^ d / ((d : ℝ) - 1 / 2)) *
        (K ^ (1 / 2 : ℝ) * K ^ ((d : ℝ) - 1 / 2)) := by ring
  rw [e, hKK]
  have := mul_le_mul_of_nonneg_left hKh (by positivity : (0 : ℝ) ≤ 16 * Vb1)
  linarith

set_option maxHeartbeats 1600000 in
/-- **The `(1, log)` system on balls.** -/
theorem quad_tb_55i (hd : 0 < d) {a0 : ℝ} (ha0 : 0 < a0) : ∃ CQ > 0, ∀ᶠ K : ℝ in atTop, ∀ x y : ℝ,
    x ^ 2 * volume.real {ω : E | ‖ω‖ ≤ K} +
      y ^ 2 * ∫ ω in {ω : E | ‖ω‖ ≤ K}, (1 + |Real.log ((1 + ‖ω‖) / K)|) ^ 2 ≤
      CQ * ∫ ω in (closedAnnulus 1 K : Set E), (x + y * (2 * Real.log K - Real.log (a0 + ‖ω‖ ^ 2))) ^ 2 := by
  obtain ⟨Cb, hCb, henv⟩ := int_envβ_le_55i (d := d) hd
  set R0 : ℝ := 1 + 14 * a0 with hR0def
  have hR01 : 1 ≤ R0 := by linarith
  have hR0 : 14 * a0 ≤ R0 ^ 2 := by nlinarith
  set V := volume.real (ball (0 : E) 1)
  have hV : 0 < V := vol_ball_pos hd
  set c4 : ℝ := (4 : ℝ) ^ d
  have hc4 : 0 < c4 := by positivity
  set CY := 48000 * c4 / V
  have hCY : 0 ≤ CY := by positivity
  refine ⟨6 + 6 * Real.log 4 ^ 2 * V * CY + Cb * CY, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (8 * R0) 3)] with K hKmax
  intro x y
  have hK8 : 8 * R0 ≤ K := (le_max_left _ _).trans hKmax
  have hK3 : 3 ≤ K := (le_max_right _ _).trans hKmax
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hKa : a0 ≤ K ^ 2 := by nlinarith
  set ℓ : E → ℝ := fun ω => x + y * (2 * Real.log K - Real.log (a0 + ‖ω‖ ^ 2)) with hℓ
  have hℓc : Continuous ℓ := continuous_const.add (continuous_const.mul (continuous_const.sub (continuous_log_add_sq ha0)))
  set G := ∫ ω in (closedAnnulus 1 K : Set E), ℓ ω ^ 2
  have hsubG : ∀ {r : ℝ}, 1 ≤ r → ∫ ω in (closedAnnulus r K : Set E), ℓ ω ^ 2 ≤ G := fun hr =>
    setIntegral_mono_set (integrableOn_cont_annulus (hℓc.pow 2) _ _) (Eventually.of_forall fun ω => sq_nonneg _)
      (Eventually.of_forall fun x hx => (closedAnnulus_sub (d := d) hr le_rfl) hx)
  have h1 := ray_int_gen (d := d) (P := y ^ 2) (Q := 0) hℓc (by linarith : (0:ℝ) < R0) hK0.le (fun ω hω => by
    have ht : 0 < ‖ω‖ ^ 2 := by have : 0 < ‖ω‖ := by linarith
                                positivity
    have h := key_real_lin_52t (x := x + y * (2 * Real.log K)) (y := y) (z := 0) ha0.le
      (hR0.trans (pow_le_pow_left₀ (by linarith) hω 2)) ht
    have e : ∀ s : ℝ, 0 ≤ s → ℓ (s • ω) = x + y * (2 * Real.log K) - y * Real.log (a0 + s ^ 2 * ‖ω‖ ^ 2) + 0 /
        (a0 + s ^ 2 * ‖ω‖ ^ 2) := fun s hs => by
      simp only [ℓ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, zero_div, add_zero]; ring
    rw [e 1 (by norm_num), e 2 (by norm_num), e 4 (by norm_num)]
    norm_num at h ⊢
    exact h)
  rw [zero_mul, add_zero] at h1
  have h2 := outer_int_gen (d := d) (x := x) (W := 3 * Real.log 4 ^ 2 * y ^ 2) (K := K) hℓc (fun ω hω1 hω2 => by
    have hL := abs_LK_outer ha0.le hK0 hKa hω1 hω2
    have hL2 := pow_le_pow_left₀ (abs_nonneg _) hL 2
    rw [sq_abs] at hL2
    set LK := 2 * Real.log K - Real.log (a0 + ‖ω‖ ^ 2)
    have e : x = ℓ ω - y * LK := by simp only [ℓ, LK]; ring
    have h3 : (y * LK) ^ 2 ≤ y ^ 2 * Real.log 4 ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
    have h4 : x ^ 2 ≤ 2 * ℓ ω ^ 2 + 2 * (y * LK) ^ 2 := by
      rw [e]; nlinarith [sq_nonneg (ℓ ω + y * LK)]
    nlinarith [sq_nonneg (ℓ ω), mul_nonneg (sq_nonneg y) (sq_nonneg (Real.log 4))])
  have hG1 := hsubG hR01
  have hG2 := hsubG (r := K / 2) (by linarith)
  have hG0 : 0 ≤ G := setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
  have hKd : 0 < K ^ d := by positivity
  have hK4d : (K / 4) ^ d = K ^ d / c4 := div_pow K 4 d
  have hA : K ^ d * V / (2 * c4) ≤ volume.real (closedAnnulus R0 (K / 4) : Set E) := by
    have := vol_annulus_ge (d := d) hd (r1 := R0) (r2 := K / 4) (by linarith) (by linarith)
    rw [hK4d] at this
    calc K ^ d * V / (2 * c4) = K ^ d / c4 * V / 2 := by field_simp
      _ ≤ _ := this
  have hAout1 : K ^ d * V / 2 ≤ volume.real (closedAnnulus (K / 2) K : Set E) :=
    vol_annulus_ge (d := d) hd (by linarith) (by linarith)
  have hAout2 : volume.real (closedAnnulus (K / 2) K : Set E) ≤ K ^ d * V :=
    vol_annulus_le (d := d) hd (by linarith) (by linarith)
  have hY : 0 ≤ y ^ 2 := sq_nonneg _
  have hX : 0 ≤ x ^ 2 := sq_nonneg _
  have a1 : y ^ 2 * K ^ d ≤ CY * G := by
    have h := mul_le_mul_of_nonneg_left hA hY
    have e : y ^ 2 * (K ^ d * V / (2 * c4)) = y ^ 2 * K ^ d * (V / (2 * c4)) := by ring
    rw [e] at h
    have hp : 0 < V / (2 * c4) := by positivity
    have : y ^ 2 * K ^ d ≤ 24000 * G / (V / (2 * c4)) := by rw [le_div_iff₀ hp]; linarith
    calc y ^ 2 * K ^ d ≤ 24000 * G / (V / (2 * c4)) := this
      _ = CY * G := by simp only [CY]; field_simp; ring
  have a4 : x ^ 2 * (K ^ d * V) ≤ 6 * G + 6 * Real.log 4 ^ 2 * V * (y ^ 2 * K ^ d) := by
    set Ao := volume.real (closedAnnulus (K / 2) K : Set E)
    have e1 : x ^ 2 * (K ^ d * V) ≤ 2 * (x ^ 2 * Ao) := by nlinarith
    have e2 : 3 * Real.log 4 ^ 2 * y ^ 2 * Ao ≤ 3 * Real.log 4 ^ 2 * y ^ 2 * (K ^ d * V) :=
      mul_le_mul_of_nonneg_left hAout2 (by positivity)
    linarith
  rw [vol_setBall hd hK0.le]
  have t3 := mul_le_mul_of_nonneg_left (henv K hK1) hY
  have t3' : y ^ 2 * (Cb * K ^ d) ≤ Cb * (CY * G) := by
    rw [show y ^ 2 * (Cb * K ^ d) = Cb * (y ^ 2 * K ^ d) by ring]
    exact mul_le_mul_of_nonneg_left a1 hCb
  have t4 : 6 * Real.log 4 ^ 2 * V * (y ^ 2 * K ^ d) ≤ 6 * Real.log 4 ^ 2 * V * (CY * G) :=
    mul_le_mul_of_nonneg_left a1 (by positivity)
  calc _ ≤ 6 * G + 6 * Real.log 4 ^ 2 * V * (CY * G) + Cb * (CY * G) := by linarith
    _ = _ := by ring

end MLEJets.Bridge.R55i
