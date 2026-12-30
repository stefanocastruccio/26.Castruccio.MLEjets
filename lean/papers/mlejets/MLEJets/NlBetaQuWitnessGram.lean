import MLEJets.NlBetaQuOrders

/-!
# `ass:nlbeta`(ii) for the centred logarithmic score: the Gram matrix of `1` and `2log K − log(1+|ω|²)`

Paper: `supp/part2.tex` l.546-548 (`ass:nlbeta`(ii): the normalised Gram matrix of `1`, `s_β^{(K)}` (and the `s_a`) in
`L²(1 ≤ |ω| ≤ K)` has eigenvalues bounded away from zero as `K → ∞`), and the Matérn verification l.555-556 ("after
`ω = Kξ`, `1` and `log(K/|ω|)` are fixed linearly independent functions on the unit ball").

For `σ_K(ω) = 2log K − log(1+|ω|²)` (the centred score of `β` for `log f = τ − βlog(1+|ω|²)`), in every dimension:
on `R₁ = {1 ≤ |ω| ≤ Ke^{-3}}`, `σ_K ≥ 5`; on `R₂ = {Ke^{-1} ≤ |ω| ≤ K}`, `−1 ≤ σ_K ≤ 2`; both have volume `≍ K^d`.
Cauchy–Schwarz on `R₁`, `R₂` (`∫_R f² ≥ (∫_R f)²/|R|`) and the separation of the two means give
`∫_{1≤|ω|≤K}(w₀ + w₁σ_K)² ≥ c K^d(w₀² + w₁²)`, while `|A(1,K)| ≤ CK^d` and `∫σ_K² ≤ CK^d`.

* `vol_closedAnnulus`: `|{a ≤ |ω| ≤ b}| = (b^d − a^d)|B₁|`.
* `sq_integral_le`: `(∫_R f)² ≤ |R|∫_R f²`.
* `two_means`: `w₀² + w₁² ≤ 4((w₀ + w₁m₁)² + (w₀ + w₁m₂)²)` for `m₁ ≥ m₂ + 3`, `|m₂| ≤ 2`.
* **`gram_log_centred`**: `∃ λ > 0, ∀ᶠ K, ∀ w₀ w₁, λ(w₀²|A| + w₁²∫_Aσ_K²) ≤ ∫_A(w₀ + w₁σ_K)²`, `A = A(1,K)`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma closedAnnulus_eq_diff (a b : ℝ) : (closedAnnulus a b : Set E) = closedBall (0 : E) b \ ball (0 : E) a := by
  ext ω
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mem_closedBall_zero_iff.2 h2, fun h => absurd (mem_ball_zero_iff.1 h) (not_lt.2 h1)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨not_lt.1 fun h => h2 (mem_ball_zero_iff.2 h), mem_closedBall_zero_iff.1 h1⟩

/-- `|{a ≤ |ω| ≤ b}| = (b^d − a^d)|B₁|` for `0 ≤ a ≤ b`. -/
lemma vol_closedAnnulus (hd : 0 < d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume.real (closedAnnulus a b : Set E) = (b ^ d - a ^ d) * volume.real (ball (0 : E) 1) := by
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  rw [closedAnnulus_eq_diff, measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hab))
    measurableSet_ball measure_closedBall_lt_top.ne]
  simp only [Measure.real]
  rw [MeasureTheory.Measure.addHaar_closedBall _ _ (ha.trans hab), MeasureTheory.Measure.addHaar_ball _ _ ha,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (ha.trans hab) d), ENNReal.toReal_ofReal (pow_nonneg ha d)]
  ring

/-- **Cauchy–Schwarz on a set**: `(∫_R f)² ≤ |R|∫_R f²` for `f` square integrable on `R` of finite measure. -/
lemma sq_integral_le {R : Set E} (hR : volume R ≠ ⊤) {f : E → ℝ} (hf : IntegrableOn f R)
    (hf2 : IntegrableOn (fun ω => f ω ^ 2) R) :
    (∫ ω in R, f ω) ^ 2 ≤ volume.real R * ∫ ω in R, f ω ^ 2 := by
  set V := volume.real R
  set S := ∫ ω in R, f ω
  have hV : 0 ≤ V := measureReal_nonneg
  rcases hV.lt_or_eq with hV0 | hV0
  · set c := S / V
    have h0 : 0 ≤ ∫ ω in R, (f ω - c) ^ 2 := setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun _ => sq_nonneg _)
    have hc : IntegrableOn (fun _ : E => c) R := integrableOn_const hR
    have hexp : ∫ ω in R, (f ω - c) ^ 2 = (∫ ω in R, f ω ^ 2) - 2 * c * S + c ^ 2 * V := by
      have e : (fun ω => (f ω - c) ^ 2) = fun ω => f ω ^ 2 - (2 * c) * f ω + c ^ 2 := by
        funext ω; ring
      have i1 : IntegrableOn (fun ω => f ω ^ 2 - 2 * c * f ω) R := hf2.sub (hf.const_mul (2 * c))
      have i2 : IntegrableOn (fun ω => 2 * c * f ω) R := hf.const_mul (2 * c)
      have i3 : IntegrableOn (fun _ : E => c ^ 2) R := integrableOn_const hR
      rw [e, integral_add i1 i3, integral_sub hf2 i2,
        integral_const_mul, setIntegral_const, smul_eq_mul]
      simp only [V, S]; ring
    rw [hexp] at h0
    have : c * V = S := by simp only [c]; field_simp
    nlinarith
  · have hR0 : volume R = 0 := by
      have : volume.real R = 0 := hV0.symm
      rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left hR] at this
    have : S = 0 := by simp only [S]; rw [Measure.restrict_eq_zero.2 hR0, integral_zero_measure]
    rw [this, ← hV0]; simp

/-- Two separated means control both coefficients. -/
lemma two_means {w₀ w₁ m₁ m₂ : ℝ} (h12 : m₂ + 3 ≤ m₁) (hm₂ : |m₂| ≤ 2) :
    w₀ ^ 2 + w₁ ^ 2 ≤ 4 * ((w₀ + w₁ * m₁) ^ 2 + (w₀ + w₁ * m₂) ^ 2) := by
  set X₁ := w₀ + w₁ * m₁
  set X₂ := w₀ + w₁ * m₂
  have hw1 : w₁ * (m₁ - m₂) = X₁ - X₂ := by simp only [X₁, X₂]; ring
  have h3 : 3 ≤ m₁ - m₂ := by linarith
  have hw1sq : 9 * w₁ ^ 2 ≤ (X₁ - X₂) ^ 2 := by
    rw [← hw1, mul_pow]
    have : 9 ≤ (m₁ - m₂) ^ 2 := by nlinarith
    nlinarith [sq_nonneg w₁]
  have hm2sq : m₂ ^ 2 ≤ 4 := by
    have := sq_abs m₂; nlinarith [abs_nonneg m₂]
  have hw0 : w₀ = X₂ - w₁ * m₂ := by simp only [X₂]; ring
  have hw0sq : w₀ ^ 2 ≤ 2 * X₂ ^ 2 + 8 * w₁ ^ 2 := by
    rw [hw0]; nlinarith [sq_nonneg (X₂ + w₁ * m₂), sq_nonneg w₁, mul_le_mul_of_nonneg_left hm2sq (sq_nonneg w₁)]
  nlinarith [sq_nonneg (X₁ + X₂)]

/-- `σ_K(ω) = 2log K − log(1+|ω|²)`. -/
def sigLog (K : ℝ) (ω : E) : ℝ := 2 * Real.log K - Real.log (1 + ‖ω‖ ^ 2)

lemma continuous_sigLog (K : ℝ) : Continuous (sigLog (d := d) K) := by
  unfold sigLog
  have hne : ∀ ω : E, 1 + ‖ω‖ ^ 2 ≠ 0 := fun ω => by positivity
  fun_prop (disch := exact hne _)

lemma log_sq_bounds (ω : E) :
    2 * Real.log (1 + ‖ω‖) - Real.log 2 ≤ Real.log (1 + ‖ω‖ ^ 2) ∧
      Real.log (1 + ‖ω‖ ^ 2) ≤ 2 * Real.log (1 + ‖ω‖) := by
  have hr := norm_nonneg ω
  have h1 : 0 < 1 + ‖ω‖ ^ 2 := by positivity
  have h2 : 0 < 1 + ‖ω‖ := by positivity
  have hl : Real.log ((1 + ‖ω‖) ^ 2) = 2 * Real.log (1 + ‖ω‖) := by rw [Real.log_pow]; norm_num
  constructor
  · have : (1 + ‖ω‖) ^ 2 ≤ 2 * (1 + ‖ω‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖ω‖)]
    have := Real.log_le_log (by positivity) this
    rw [hl, Real.log_mul (by norm_num) h1.ne'] at this
    linarith
  · have : 1 + ‖ω‖ ^ 2 ≤ (1 + ‖ω‖) ^ 2 := by nlinarith
    have := Real.log_le_log h1 this
    rwa [hl] at this

lemma intOn_cont {g : E → ℝ} (hg : Continuous g) (a b : ℝ) : IntegrableOn g (closedAnnulus a b : Set E) :=
  hg.continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)

/-- One region: `∫_R(w₀ + w₁σ)² ≥ |R|(w₀ + w₁m)²` with `m = ∫_Rσ/|R|`. -/
lemma region_lower {R : Set E} (hR : volume R ≠ ⊤) (hV : 0 < volume.real R) {σ : E → ℝ}
    (hσ : IntegrableOn σ R) (hσ2 : IntegrableOn (fun ω => (σ ω) ^ 2) R) (w₀ w₁ : ℝ) :
    volume.real R * (w₀ + w₁ * ((∫ ω in R, σ ω) / volume.real R)) ^ 2 ≤ ∫ ω in R, (w₀ + w₁ * σ ω) ^ 2 := by
  have hf : IntegrableOn (fun ω => w₀ + w₁ * σ ω) R := (integrableOn_const hR).add (hσ.const_mul w₁)
  have hf2 : IntegrableOn (fun ω => (w₀ + w₁ * σ ω) ^ 2) R := by
    have e : (fun ω => (w₀ + w₁ * σ ω) ^ 2) = fun ω => w₀ ^ 2 + (2 * w₀ * w₁) * σ ω + w₁ ^ 2 * σ ω ^ 2 := by
      funext ω; ring
    rw [e]
    exact ((integrableOn_const hR).add (hσ.const_mul _)).add (hσ2.const_mul _)
  have hcs := sq_integral_le hR hf hf2
  have hint : ∫ ω in R, (w₀ + w₁ * σ ω) = volume.real R * (w₀ + w₁ * ((∫ ω in R, σ ω) / volume.real R)) := by
    rw [integral_add (integrableOn_const hR) (hσ.const_mul w₁), setIntegral_const, smul_eq_mul, integral_const_mul]
    field_simp
  rw [hint] at hcs
  have : volume.real R * (volume.real R * (w₀ + w₁ * ((∫ ω in R, σ ω) / volume.real R)) ^ 2) ≤
      volume.real R * ∫ ω in R, (w₀ + w₁ * σ ω) ^ 2 := by nlinarith
  exact le_of_mul_le_mul_left this hV

set_option maxHeartbeats 4000000 in
/-- **`ass:nlbeta`(ii) for `1` and `σ_K`** (see the module docstring). -/
theorem gram_log_centred (hd : 1 ≤ d) :
    ∃ lam > (0 : ℝ), ∀ᶠ K : ℝ in atTop, ∀ w₀ w₁ : ℝ,
      lam * (w₀ ^ 2 * (∫ ω in (closedAnnulus 1 K : Set E), (1 : ℝ) ^ 2) +
        w₁ ^ 2 * ∫ ω in (closedAnnulus 1 K : Set E), sigLog K ω ^ 2) ≤
      ∫ ω in (closedAnnulus 1 K : Set E), (w₀ * 1 + w₁ * sigLog K ω) ^ 2 := by
  have hd0 : 0 < d := hd
  have : Nontrivial E := by
    have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
    infer_instance
  set V := volume.real (ball (0 : E) 1)
  have hV : 0 < V := by
    simp only [V, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set CS := intSConst (volume : Measure E) 2
  have hCS : 0 ≤ CS := by
    simp only [CS, intSConst]
    exact setIntegral_nonneg measurableSet_closedBall fun w _ => by positivity
  set e3 : ℝ := Real.exp (-3)
  have he3 : 0 < e3 := Real.exp_pos _
  set e1 : ℝ := Real.exp (-1)
  have he1 : 0 < e1 := Real.exp_pos _
  have he13 : e3 < e1 := Real.exp_lt_exp.2 (by norm_num)
  have he1lt : e1 < 1 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  set Mx := max (max V (9 * CS)) 1
  have hMx : 0 < Mx := lt_of_lt_of_le one_pos (le_max_right _ _)
  set lam := e3 ^ d * V / (8 * Mx)
  refine ⟨lam, by positivity, ?_⟩
  have hT3 : Tendsto (fun K : ℝ => (K * e3) ^ d) atTop atTop :=
    (tendsto_pow_atTop hd0.ne').comp (tendsto_id.atTop_mul_const he3)
  filter_upwards [eventually_ge_atTop (2 : ℝ), (tendsto_id.atTop_mul_const he3).eventually_ge_atTop 1,
    hT3.eventually_ge_atTop 2] with K hK2 hKa hKad w₀ w₁
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  simp only [id] at hKa
  set a := K * e3
  set σ := sigLog (d := d) K
  have hσc : Continuous σ := continuous_sigLog K
  set R1 : Set E := closedAnnulus 1 a
  set R2 : Set E := closedAnnulus (K * e1) K
  set A : Set E := closedAnnulus 1 K
  have hlogK : Real.log a = Real.log K - 3 := by
    simp only [a, e3]; rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hlogK1 : Real.log (K * e1) = Real.log K - 1 := by
    simp only [e1]; rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the values of `σ` on the two regions
  have hσ1 : ∀ ω ∈ R1, 5 ≤ σ ω := fun ω hω => by
    have h1 : 1 ≤ ‖ω‖ := hω.1
    have h2 : ‖ω‖ ≤ a := hω.2
    have : 1 + ‖ω‖ ^ 2 ≤ 2 * a ^ 2 := by nlinarith
    have hl := Real.log_le_log (by positivity) this
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hlogK] at hl
    simp only [σ, sigLog]; push_cast at hl; linarith
  have hσ2 : ∀ ω ∈ R2, -1 ≤ σ ω ∧ σ ω ≤ 2 := fun ω hω => by
    have h1 : K * e1 ≤ ‖ω‖ := hω.1
    have h2 : ‖ω‖ ≤ K := hω.2
    have hKe : 0 < K * e1 := by positivity
    constructor
    · have : 1 + ‖ω‖ ^ 2 ≤ 2 * K ^ 2 := by nlinarith
      have hl := Real.log_le_log (by positivity) this
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
      simp only [σ, sigLog]; push_cast at hl; linarith
    · have : (K * e1) ^ 2 ≤ 1 + ‖ω‖ ^ 2 := by nlinarith
      have hl := Real.log_le_log (by positivity) this
      rw [Real.log_pow, hlogK1] at hl
      simp only [σ, sigLog]; push_cast at hl; linarith
  -- volumes
  have hv1 : V * (K ^ d * e3 ^ d / 2) ≤ volume.real R1 := by
    rw [vol_closedAnnulus hd0 zero_le_one hKa, one_pow]
    have : (K * e3) ^ d = K ^ d * e3 ^ d := mul_pow _ _ _
    simp only [a] at hKad ⊢
    rw [this] at hKad ⊢
    nlinarith
  have hv2 : V * (K ^ d * e3 ^ d / 2) ≤ volume.real R2 := by
    rw [vol_closedAnnulus hd0 (by positivity) (by nlinarith), mul_pow]
    have h1 : e1 ^ d ≤ e1 := pow_le_of_le_one he1.le he1lt.le (by omega)
    have h3 : e3 ^ d ≤ e3 := pow_le_of_le_one he3.le (he13.trans he1lt).le (by omega)
    have h4 : e3 / 2 + e1 ≤ 1 := by
      have hb : e1 < 0.37 := by
        have := Real.exp_one_gt_d9
        simp only [e1]
        rw [Real.exp_neg]; rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
      have hc : e3 < 0.37 := he13.trans hb
      linarith
    have hKd0 : 0 ≤ K ^ d := by positivity
    have key : K ^ d * e3 ^ d / 2 ≤ K ^ d - K ^ d * e1 ^ d := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hKd0, mul_le_mul_of_nonneg_left h3 hKd0,
        mul_le_mul_of_nonneg_left h4 hKd0]
    calc V * (K ^ d * e3 ^ d / 2) ≤ V * (K ^ d - K ^ d * e1 ^ d) := mul_le_mul_of_nonneg_left key hV.le
      _ = _ := by ring
  set vm := V * (K ^ d * e3 ^ d / 2)
  have hvm : 0 < vm := by positivity
  have hR1f : volume R1 ≠ ⊤ := (closedAnnulus_isCompact _ _).measure_lt_top.ne
  have hR2f : volume R2 ≠ ⊤ := (closedAnnulus_isCompact _ _).measure_lt_top.ne
  -- the two regions inside `A`, disjoint
  have hdisj : Disjoint R1 R2 := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have : ‖ω‖ ≤ a := h1.2
    have : K * e1 ≤ ‖ω‖ := h2.1
    have : a < K * e1 := by simp only [a]; nlinarith
    linarith
  have hsub : R1 ∪ R2 ⊆ A := by
    rintro ω (h | h)
    · exact ⟨h.1, h.2.trans (by simp only [a]; nlinarith)⟩
    · exact ⟨le_trans (by nlinarith) h.1, h.2⟩
  set f : E → ℝ := fun ω => (w₀ * 1 + w₁ * σ ω) ^ 2
  have hfc : Continuous f := (continuous_const.add (continuous_const.mul hσc)).pow 2
  have hAR : (∫ ω in R1, f ω) + ∫ ω in R2, f ω ≤ ∫ ω in A, f ω := by
    rw [← setIntegral_union hdisj (closedAnnulus_measurableSet _ _) (intOn_cont hfc _ _) (intOn_cont hfc _ _)]
    exact setIntegral_mono_set (intOn_cont hfc _ _) (Eventually.of_forall fun ω => sq_nonneg _)
      (Eventually.of_forall hsub)
  -- the means
  have hσ2i : Continuous fun ω => σ ω ^ 2 := hσc.pow 2
  have hV1 : 0 < volume.real R1 := lt_of_lt_of_le hvm hv1
  have hV2 : 0 < volume.real R2 := lt_of_lt_of_le hvm hv2
  set m1 := (∫ ω in R1, σ ω) / volume.real R1
  set m2 := (∫ ω in R2, σ ω) / volume.real R2
  have hm1 : 5 ≤ m1 := by
    rw [le_div_iff₀ hV1]
    have := setIntegral_mono_on (intOn_cont continuous_const 1 a) (intOn_cont hσc _ _)
      (closedAnnulus_measurableSet _ _) (fun ω hω => hσ1 ω hω)
    rw [setIntegral_const, smul_eq_mul] at this
    linarith
  have hm2 : |m2| ≤ 2 := by
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hV2]
      have := setIntegral_mono_on (intOn_cont continuous_const (K * e1) K) (intOn_cont hσc _ _)
        (closedAnnulus_measurableSet _ _) (fun ω hω => (hσ2 ω hω).1)
      rw [setIntegral_const, smul_eq_mul] at this
      linarith
    · rw [div_le_iff₀ hV2]
      have := setIntegral_mono_on (intOn_cont hσc _ _) (intOn_cont continuous_const (K * e1) K)
        (closedAnnulus_measurableSet _ _) (fun ω hω => (hσ2 ω hω).2)
      rw [setIntegral_const, smul_eq_mul] at this
      linarith
  have hr1 := region_lower hR1f hV1 (intOn_cont hσc 1 a) (intOn_cont hσ2i 1 a) w₀ w₁
  have hr2 := region_lower hR2f hV2 (intOn_cont hσc (K * e1) K) (intOn_cont hσ2i (K * e1) K) w₀ w₁
  have hmeans := two_means (w₀ := w₀) (w₁ := w₁) (m₁ := m1) (m₂ := m2) (by linarith [(abs_le.1 hm2).2, hm1]) hm2
  have hI1 : vm * (w₀ + w₁ * m1) ^ 2 ≤ ∫ ω in R1, f ω := by
    refine le_trans (mul_le_mul_of_nonneg_right hv1 (sq_nonneg _)) ?_
    simpa [f, mul_one] using hr1
  have hI2 : vm * (w₀ + w₁ * m2) ^ 2 ≤ ∫ ω in R2, f ω := by
    refine le_trans (mul_le_mul_of_nonneg_right hv2 (sq_nonneg _)) ?_
    simpa [f, mul_one] using hr2
  have hlow : vm / 4 * (w₀ ^ 2 + w₁ ^ 2) ≤ ∫ ω in A, f ω := by
    have := mul_le_mul_of_nonneg_left hmeans hvm.le
    nlinarith
  -- the upper bounds
  have hAvol : (∫ ω in A, (1 : ℝ) ^ 2) ≤ V * K ^ d := by
    rw [one_pow, setIntegral_const, smul_eq_mul, mul_one, vol_closedAnnulus hd0 zero_le_one hK1, one_pow]
    nlinarith
  have hσA : ∫ ω in A, σ ω ^ 2 ≤ 9 * CS * K ^ d := by
    have hB : A ⊆ closedBall (0 : E) (2 * K) := fun ω hω => by
      rw [mem_closedBall_zero_iff]; have := hω.2; linarith
    have hpt : ∀ ω ∈ A, σ ω ^ 2 ≤ 9 * lamE K⁻¹ ω ^ 2 := fun ω hω => by
      obtain ⟨l1, l2⟩ := log_sq_bounds ω
      have hω0 : 0 < 1 + ‖ω‖ := by positivity
      have hlam := one_le_lamE K⁻¹ ω
      have e : Real.log (K⁻¹ * (1 + ‖ω‖)) = Real.log (1 + ‖ω‖) - Real.log K := by
        rw [Real.log_mul (inv_pos.2 hK0).ne' hω0.ne', Real.log_inv]; ring
      have hab : |σ ω| ≤ 3 * lamE K⁻¹ ω := by
        unfold lamE at hlam ⊢
        rw [e] at hlam ⊢
        simp only [σ, sigLog]
        rw [abs_le]
        constructor
        · have := le_abs_self (Real.log (1 + ‖ω‖) - Real.log K)
          have := abs_nonneg (Real.log (1 + ‖ω‖) - Real.log K)
          linarith
        · have := le_abs_self (Real.log (1 + ‖ω‖) - Real.log K)
          have := neg_abs_le (Real.log (1 + ‖ω‖) - Real.log K)
          linarith
      calc σ ω ^ 2 = |σ ω| ^ 2 := (sq_abs _).symm
        _ ≤ (3 * lamE K⁻¹ ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
        _ = _ := by ring
    have h1 : ∫ ω in A, σ ω ^ 2 ≤ ∫ ω in closedBall (0 : E) (2 * K), 9 * lamE K⁻¹ ω ^ 2 :=
      setIntegral_mono_ball (F := fun ω => σ ω ^ 2) (G := fun ω => 9 * lamE K⁻¹ ω ^ 2) (fun ω => sq_nonneg _)
        (continuous_const.mul (continuous_lamE_sq (inv_pos.2 hK0))) (closedAnnulus_measurableSet _ _)
        measurableSet_closedBall hB le_rfl hpt (fun ω _ => by positivity)
    rw [integral_const_mul] at h1
    have h2 := intLam_ball_le (d := d) hd hK1
    exact h1.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by simp only [CS]; ring))
  -- assembly
  have hS : lam * (w₀ ^ 2 * (∫ ω in A, (1 : ℝ) ^ 2) + w₁ ^ 2 * ∫ ω in A, σ ω ^ 2) ≤
      lam * (Mx * K ^ d * (w₀ ^ 2 + w₁ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hVM : V ≤ Mx := (le_max_left _ _).trans (le_max_left _ _)
    have hCM : 9 * CS ≤ Mx := (le_max_right _ _).trans (le_max_left _ _)
    have hKd : 0 ≤ K ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hAvol (sq_nonneg w₀), mul_le_mul_of_nonneg_left hσA (sq_nonneg w₁),
      mul_le_mul_of_nonneg_right hVM hKd, mul_le_mul_of_nonneg_right hCM hKd, sq_nonneg w₀, sq_nonneg w₁]
  have hlam : lam * (Mx * K ^ d * (w₀ ^ 2 + w₁ ^ 2)) = vm / 4 * (w₀ ^ 2 + w₁ ^ 2) := by
    simp only [lam, vm]; field_simp; ring
  rw [hlam] at hS
  exact hS.trans hlow

end MLEJets.NlBeta
