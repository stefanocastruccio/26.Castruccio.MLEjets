import MLEJets.Bridge.RemlAffKJointPt_53n

/-!
# the pointwise matrix form `CovNuisMatPt` from the probability form (Paley–Zygmund)

For a covariance experiment, the nuisance remainder at `(u,η)` is `Rₙ = ½Qₙ − Kₙ` with `Qₙ` a centred Gaussian
quadratic form, `E Qₙ² = 2 tr Dₙ²` (`logLik_nuisRem_eq`). The second chaos is hypercontractive
(`AsymptoticStats.chaos_moment_le`: `E Qₙ⁴ ≤ c (E Qₙ²)²`), so `E Rₙ⁴ ≤ c' (E Rₙ²)²` and the Paley–Zygmund inequality
gives `P(Rₙ² > ½E Rₙ²) ≥ 1/(4c')`. Hence `Rₙ → 0` in probability forces `E Rₙ² = ½tr Dₙ² + Kₙ² → 0`:

* `R53n.pz_53n`: Paley–Zygmund, `P(Z > v/2) ≥ v²/(4w)` for `Z ≥ 0`, `E Z = v`, `E Z² ≤ w`;
* **`R53n.covNuisMatPt_of_prob_53n`**: `CovNuisProbPt_53n C H₁ → CovNuisMatPt C H₁` for every covariance data `C`
  (with `covNuisProbPt_of_mat_53n` the two forms are equivalent);
* **`affK_covNuisMatPt_H_53n`**: the 53j named input `CovNuisMatPt` of the contrasts on `H` (affine-link Matérn,
  `d ≤ 3`): for every `u` and `η ∈ H`, `tr(Dᴬₙ(u,η)²) → 0` and `Kᴬₙ(u,η) → 0`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R53n

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton.LK
open scoped ENNReal

/-- **Paley–Zygmund**: for `Z ≥ 0` with `E Z = v > 0` and `E Z² ≤ w`, `P(Z > v/2) ≥ v²/(4w)`. -/
lemma pz_53n {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z μ) (hZ2 : Integrable (fun ω => Z ω ^ 2) μ)
    {v w : ℝ} (hv0 : 0 < v) (hw0 : 0 < w) (hv : ∫ ω, Z ω ∂μ = v) (hw : ∫ ω, Z ω ^ 2 ∂μ ≤ w) :
    v ^ 2 / (4 * w) ≤ μ.real {ω | v / 2 < Z ω} := by
  set A := {ω | v / 2 < Z ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hZm
  set t := 2 * w / v
  have ht : 0 < t := by positivity
  have hpt : ∀ ω, Z ω ≤ v / 2 + Z ω ^ 2 / (2 * t) + t / 2 * A.indicator 1 ω := fun ω => by
    by_cases h : ω ∈ A
    · rw [indicator_of_mem h, Pi.one_apply, mul_one]
      have h1 : Z ω ≤ Z ω ^ 2 / (2 * t) + t / 2 := by
        rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (Z ω - t)]
      linarith
    · rw [indicator_of_notMem h, mul_zero, add_zero]
      have h1 : Z ω ≤ v / 2 := not_lt.1 h
      have : 0 ≤ Z ω ^ 2 / (2 * t) := by positivity
      linarith
  have hI1 : Integrable (fun ω => Z ω ^ 2 / (2 * t)) μ := hZ2.div_const _
  have hI2 : Integrable (fun ω => t / 2 * A.indicator 1 ω) μ := ((integrable_const (1 : ℝ)).indicator hA).const_mul _
  have hint : Integrable (fun ω => v / 2 + Z ω ^ 2 / (2 * t) + t / 2 * A.indicator 1 ω) μ :=
    ((integrable_const (v / 2)).add hI1).add hI2
  have hmono := integral_mono hZi hint hpt
  have hI0 : Integrable (fun ω => v / 2 + Z ω ^ 2 / (2 * t)) μ := (integrable_const _).add hI1
  rw [integral_add hI0 hI2, integral_add (integrable_const _) hI1, integral_const,
    integral_div, integral_const_mul, integral_indicator_one hA, hv] at hmono
  simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
  have h2 : (∫ ω, Z ω ^ 2 ∂μ) / (2 * t) ≤ w / (2 * t) := div_le_div_of_nonneg_right hw (by positivity)
  have e1 : w / (2 * t) = v / 4 := by simp only [t]; field_simp; ring
  have e2 : t / 2 = w / v := by simp only [t]; ring
  rw [e1] at h2
  rw [e2] at hmono
  have h3 : v / 4 ≤ w / v * μ.real A := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h4 : v * (v / 4) ≤ v * (w / v * μ.real A) := mul_le_mul_of_nonneg_left h3 hv0.le
  have e3 : v * (w / v * μ.real A) = w * μ.real A := by field_simp
  nlinarith

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- `(a − b)⁴ ≤ 8(a⁴ + b⁴)`. -/
lemma sub_pow_four_le_53n (a b : ℝ) : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  have h2 : (a - b) ^ 4 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg (a - b)) h1 2
    calc (a - b) ^ 4 = ((a - b) ^ 2) ^ 2 := by ring
      _ ≤ _ := this
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

set_option maxHeartbeats 2000000 in
/-- **The matrix form from the probability form** (Paley–Zygmund and hypercontractivity of the second chaos). -/
theorem covNuisMatPt_of_prob_53n (C : CovData m q N) {H₁ : Set N} (h : CovNuisProbPt_53n C H₁) :
    CovNuisMatPt C H₁ := by
  intro u η hη
  set B := fun n => C.wh n C.η₀
  set S := fun n => C.Sig n 0 C.η₀
  set Mn := fun n => (B n)ᵀ * nuisDm C n u η * B n
  set T := fun n => (nuisDm C n u η * nuisDm C n u η).trace
  set K := fun n => nuisK C n u η
  set Q := fun n (y : EuclideanSpace ℝ (Fin (m n))) => quadForm (Mn n) y - (nuisDm C n u η).trace
  set c := AsymptoticStats.chaosConst 4
  have hc0 : 0 ≤ c := by simp only [c, AsymptoticStats.chaosConst]; positivity
  set c' := max (8 * c) 8
  have hc' : 0 < c' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hMs : ∀ n, (Mn n)ᵀ = Mn n := fun n => by
    simp only [Mn, transpose_mul, transpose_transpose, nuisDm_transpose, Matrix.mul_assoc]
  have hSp : ∀ n, (S n).PosSemidef := fun n => (C.Sig_pd n 0 C.η₀).posSemidef
  have htr : ∀ n, (Mn n * S n).trace = (nuisDm C n u η).trace := fun n => by
    have hw : B n * S n * (B n)ᵀ = 1 := C.wh_whiten n C.η₀
    simp only [Mn]
    calc ((B n)ᵀ * nuisDm C n u η * B n * S n).trace
        = ((B n)ᵀ * (nuisDm C n u η * (B n * S n))).trace := by simp only [Matrix.mul_assoc]
      _ = (nuisDm C n u η * (B n * S n) * (B n)ᵀ).trace := trace_mul_comm _ _
      _ = (nuisDm C n u η * (B n * S n * (B n)ᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (nuisDm C n u η).trace := by rw [hw, Matrix.mul_one]
  have htr2 : ∀ n, (Mn n * S n * Mn n * S n).trace = T n := fun n => by
    have hw : B n * S n * (B n)ᵀ = 1 := C.wh_whiten n C.η₀
    simp only [Mn, T]
    have e : (B n)ᵀ * nuisDm C n u η * B n * S n * ((B n)ᵀ * nuisDm C n u η * B n) * S n =
        (B n)ᵀ * (nuisDm C n u η * (B n * S n * (B n)ᵀ) * nuisDm C n u η) * (B n * S n) := by
      simp only [Matrix.mul_assoc]
    rw [e, hw, Matrix.mul_one]
    calc ((B n)ᵀ * (nuisDm C n u η * nuisDm C n u η) * (B n * S n)).trace
        = ((B n)ᵀ * ((nuisDm C n u η * nuisDm C n u η) * (B n * S n))).trace := by simp only [Matrix.mul_assoc]
      _ = ((nuisDm C n u η * nuisDm C n u η) * (B n * S n) * (B n)ᵀ).trace := trace_mul_comm _ _
      _ = ((nuisDm C n u η * nuisDm C n u η) * (B n * S n * (B n)ᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (nuisDm C n u η * nuisDm C n u η).trace := by rw [hw, Matrix.mul_one]
  -- the remainder as `½Q − K`
  have hR : ∀ n y, nuisRem C.toExper n u η y = (1 / 2) * Q n y - K n := fun n y => by
    show C.logLik n u η y - C.logLik n 0 η y - (C.logLik n u C.η₀ y - C.logLik n 0 C.η₀ y) = _
    exact logLik_nuisRem_eq C n u η y
  -- moments of `Q`
  have hQc : ∀ n, Continuous (Q n) := fun n => (continuous_quadForm _).sub continuous_const
  have hmom := fun n => AsymptoticStats.chaos_moment_le (hSp n) (hMs n) (p := 4) (by norm_num)
  have hQ2 : ∀ n, ∫ y, Q n y ^ 2 ∂multivariateGaussian 0 (S n) = 2 * T n := fun n => by
    have := (hmom n).1
    rw [htr n, htr2 n] at this
    exact this
  have hT0 : ∀ n, 0 ≤ T n := fun n => by
    have := integral_nonneg (μ := multivariateGaussian 0 (S n)) fun y => sq_nonneg (Q n y)
    rw [hQ2 n] at this; linarith
  have hQ4 : ∀ n, Integrable (fun y => Q n y ^ 4) (multivariateGaussian 0 (S n)) ∧
      ∫ y, Q n y ^ 4 ∂multivariateGaussian 0 (S n) ≤ c * (2 * T n) ^ 2 := fun n => by
    have hb := (hmom n).2
    rw [(hmom n).1, htr n, htr2 n] at hb
    have e : ∀ y, ‖quadForm (Mn n) y - (nuisDm C n u η).trace‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (Q n y ^ 4) := fun y => by
      rw [ENNReal.rpow_ofNat, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        show |Q n y| ^ 4 = Q n y ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]]
    simp_rw [e] at hb
    have hrhs : ENNReal.ofReal c * ENNReal.ofReal (Real.sqrt (2 * T n)) ^ (4 : ℝ) =
        ENNReal.ofReal (c * (2 * T n) ^ 2) := by
      rw [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul hc0]
      congr 2
      have h2 : (0 : ℝ) ≤ 2 * T n := by linarith [hT0 n]
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt h2]
    rw [hrhs] at hb
    have hint : Integrable (fun y => Q n y ^ 4) (multivariateGaussian 0 (S n)) := by
      refine ⟨((hQc n).pow 4).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)]
      exact lt_of_le_of_lt hb ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    have h1 := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by positivity)
    rw [← h1] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (by have := hT0 n; positivity)).1 hb
  have hQi : ∀ n, Integrable (Q n) (multivariateGaussian 0 (S n)) := fun n =>
    (integrable_quad_53n (hSp n) (Mn n)).sub (integrable_const _)
  have hQ1 : ∀ n, ∫ y, Q n y ∂multivariateGaussian 0 (S n) = 0 := fun n => by
    rw [show ∫ y, Q n y ∂multivariateGaussian 0 (S n) =
        ∫ y, (y.ofLp ⬝ᵥ Mn n *ᵥ y.ofLp - (nuisDm C n u η).trace) ∂multivariateGaussian 0 (S n) from rfl,
      integral_sub (integrable_quad_53n (hSp n) (Mn n)) (integrable_const _), integral_const, probReal_univ,
      one_smul]
    have := GaussianLean.Density.integral_quadForm_multivariateGaussian (hSp n) (Mn n)
    have e : ∫ y, quadForm (Mn n) y ∂multivariateGaussian 0 (S n) =
        ∫ y, y.ofLp ⬝ᵥ Mn n *ᵥ y.ofLp ∂multivariateGaussian 0 (S n) := rfl
    rw [this, htr n, sub_self]
  have hQsq : ∀ n, Integrable (fun y => Q n y ^ 2) (multivariateGaussian 0 (S n)) := fun n =>
    ((hQ4 n).1.add (integrable_const 1)).mono' ((hQc n).pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        show Q n y ^ 2 ≤ Q n y ^ 4 + 1
        nlinarith [sq_nonneg (Q n y ^ 2 - 1)])
  -- the variance `v = ½T + K²`
  set v := fun n => T n / 2 + K n ^ 2
  have hv0 : ∀ n, 0 ≤ v n := fun n => by have := hT0 n; positivity
  have hvt : Tendsto v atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set θ := Real.sqrt (δ / 2)
    have hθ : 0 < θ := Real.sqrt_pos.2 (by positivity)
    have hp := h u η hη θ hθ
    have hev := hp.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < 1 / (4 * c'))))
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
    refine ⟨n₀, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv0 n)]
    by_contra hcon
    have hvd : δ ≤ v n := not_lt.1 hcon
    have hvpos : 0 < v n := lt_of_lt_of_le hδ hvd
    set μ := multivariateGaussian 0 (S n)
    set Y := fun y => (1 / 2) * Q n y - K n
    set Z := fun y => Y y ^ 2
    have hZm : Measurable Z := ((continuous_const.mul (hQc n)).sub continuous_const).pow 2 |>.measurable
    have hYi : Integrable (fun y => Y y ^ 2) μ := by
      have e : (fun y => Y y ^ 2) = fun y => (1 / 4) * Q n y ^ 2 + (-K n) * Q n y + K n ^ 2 := by
        funext y; simp only [Y]; ring
      rw [e]
      exact (((hQsq n).const_mul _).add ((hQi n).const_mul _)).add (integrable_const _)
    have hZv : ∫ y, Z y ∂μ = v n := by
      have e : (fun y => Z y) = fun y => (1 / 4) * Q n y ^ 2 + (-K n) * Q n y + K n ^ 2 := by
        funext y; simp only [Z, Y]; ring
      have i1 : Integrable (fun y => (1 / 4) * Q n y ^ 2 + (-K n) * Q n y) μ :=
        ((hQsq n).const_mul _).add ((hQi n).const_mul _)
      rw [e, integral_add i1 (integrable_const _),
        integral_add ((hQsq n).const_mul _) ((hQi n).const_mul _), integral_const_mul, integral_const_mul,
        integral_const, probReal_univ, one_smul, hQ2 n, hQ1 n]
      simp only [v]; ring
    have hY4 : ∀ y, Z y ^ 2 ≤ (1 / 2) * Q n y ^ 4 + 8 * K n ^ 4 := fun y => by
      have := sub_pow_four_le_53n ((1 / 2) * Q n y) (K n)
      have e : Z y ^ 2 = ((1 / 2) * Q n y - K n) ^ 4 := by simp only [Z, Y]; ring
      rw [e]
      have e2 : 8 * (((1 / 2) * Q n y) ^ 4 + K n ^ 4) = (1 / 2) * Q n y ^ 4 + 8 * K n ^ 4 := by ring
      linarith
    have hZ2i : Integrable (fun y => Z y ^ 2) μ :=
      (((hQ4 n).1.const_mul (1 / 2)).add (integrable_const _)).mono' (hZm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hY4 y)
    have hZ2 : ∫ y, Z y ^ 2 ∂μ ≤ c' * v n ^ 2 := by
      have i2 : Integrable (fun y => (1 / 2) * Q n y ^ 4 + 8 * K n ^ 4) μ :=
        ((hQ4 n).1.const_mul (1 / 2)).add (integrable_const _)
      have h1 := integral_mono hZ2i i2 hY4
      rw [integral_add ((hQ4 n).1.const_mul _) (integrable_const _), integral_const_mul, integral_const,
        probReal_univ, one_smul] at h1
      have h2 := (hQ4 n).2
      have hT := hT0 n
      have hK4 : 0 ≤ K n ^ 4 := by positivity
      have hc8 : 8 * c ≤ c' := le_max_left _ _
      have h88 : (8 : ℝ) ≤ c' := le_max_right _ _
      have hv2 : T n ^ 2 / 4 + K n ^ 4 ≤ v n ^ 2 := by
        simp only [v]; nlinarith [mul_nonneg hT (sq_nonneg (K n))]
      have h3 : (1 / 2) * (c * (2 * T n) ^ 2) + 8 * K n ^ 4 ≤ c' * (T n ^ 2 / 4 + K n ^ 4) := by
        have : (1 / 2) * (c * (2 * T n) ^ 2) = 8 * c * (T n ^ 2 / 4) := by ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_right hc8 (by positivity : (0 : ℝ) ≤ T n ^ 2 / 4),
          mul_le_mul_of_nonneg_right h88 hK4]
      nlinarith [mul_le_mul_of_nonneg_left hv2 hc'.le]
    have hpz := pz_53n (μ := μ) hZm (fun y => sq_nonneg _) hYi hZ2i hvpos (by positivity) hZv hZ2
    have e : v n ^ 2 / (4 * (c' * v n ^ 2)) = 1 / (4 * c') := by field_simp
    rw [e] at hpz
    have hsub : {y | v n / 2 < Z y} ⊆ {y | θ ≤ |nuisRem C.toExper n u η y|} := fun y hy => by
      simp only [mem_ofPred_eq] at hy ⊢
      rw [hR]
      have h1 : δ / 2 ≤ Y y ^ 2 := by simp only [Z] at hy; linarith
      calc θ ≤ Real.sqrt (Y y ^ 2) := Real.sqrt_le_sqrt h1
        _ = |Y y| := Real.sqrt_sq_eq_abs _
    have hlt := hn₀ n hn
    have hge : ENNReal.ofReal (1 / (4 * c')) ≤ Pb C.toExper C.η₀ n {y | θ ≤ |nuisRem C.toExper n u η y|} := by
      refine le_trans ?_ (measure_mono (μ := μ) hsub)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hpz
    exact absurd hlt (not_lt.2 hge)
  -- conclusion
  refine ⟨?_, ?_⟩
  · refine squeeze_zero' (Eventually.of_forall hT0) (Eventually.of_forall fun n => ?_)
      (by simpa using hvt.const_mul 2)
    show T n ≤ 2 * v n
    simp only [v]; nlinarith [sq_nonneg (K n)]
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    have hs : Tendsto (fun n => Real.sqrt (v n)) atTop (𝓝 0) := by simpa using hvt.sqrt
    refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hs
    show |K n| ≤ Real.sqrt (v n)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by simp only [v]; linarith [hT0 n])

/-- The matrix and probability forms of the pointwise nuisance remainder are equivalent. -/
theorem covNuisMatPt_iff_prob_53n (C : CovData m q N) (H₁ : Set N) :
    CovNuisMatPt C H₁ ↔ CovNuisProbPt_53n C H₁ :=
  ⟨covNuisProbPt_of_mat_53n C, covNuisMatPt_of_prob_53n C⟩

end MLEJets.Bridge.R53n

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.MeanE
open scoped ENNReal Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **The 53j named input, proved: `CovNuisMatPt` of the contrasts on `H`** (`d ≤ 3`, `H` compact, `η₀ ∈ H`, `a`
continuous on `H`): for every `u` and every `η ∈ H`, `tr(Dᴬₙ(u,η)²) → 0` and `Kᴬₙ(u,η) → 0`
(`affK_covNuisProbPt_H_53n` and `R53n.covNuisMatPt_of_prob_53n`). -/
theorem affK_covNuisMatPt_H_53n (hd3 : d ≤ 3) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    (hsτ : max |tlo| |thi| + 4 + 6 ≤ s)
    (hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hη0 : η0 ∈ H) (haH : ContinuousOn a H)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    CovNuisMatPt (contrCov Dm.C Dm.A Dm.A_inj) H :=
  R53n.covNuisMatPt_of_prob_53n _ (affK_covNuisProbPt_H_53n a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD
    hDi hxD hx A0 hK hfill w Cn Θr hslo hΘr hΘ0 hsτ hsσ hHc hη0 haH X hX Ac hspan hk hDm)

end MLEJets.NlBetaW
