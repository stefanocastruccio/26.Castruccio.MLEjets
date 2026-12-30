import GaussianLean.Lattice.RadialOrders
import GaussianLean.Lattice.AnnulusCells

/-!
# Power weights on closed annuli: scaling, doubling and the order `ϑ = o(b²)`

For an additive Haar measure `μ` on a finite-dimensional space of dimension `d`, `w_s(ω) = (1+|ω|)^{-s}`, `s ≥ 0`,
and the closed annuli `closedAnnulus r₁ r₂ = {r₁ ≤ |ω| ≤ r₂}`:

* `setIntegral_closedAnnulus_two_smul`: `∫_{2a≤|ω|≤2b} φ = 2^d ∫_{a≤|ω|≤b} φ(2ω)` (any `φ`);
* `setIntegral_closedAnnulus_split_le`: `∫_{a≤|ω|≤c} f ≤ ∫_{a≤|ω|≤b} f + ∫_{b≤|ω|≤c} f` for `f ≥ 0`;
* `integral_wpow_double_le`: `∫_{T≤|ω|≤2T} w_s ≤ 2^d ∫_{T/2≤|ω|≤T} w_s` (doubling, scaling argument);
* `integral_wpow_inner_le`: `∫_{1/2≤|ω|≤1} w_s ≤ 2^s ∫_{1≤|ω|≤2} w_s`;
* `integral_wpow_enlarge_le`: `∫_{1/2≤|ω|≤2K} w_s ≤ (2^s + 1 + 2^d) ∫_{1≤|ω|≤K} w_s` for `K ≥ 2`;
* `integral_wpow_inner_enlarge_le`: `∫_{1/2≤|ω|≤T} w_s ≤ (2^s + 1) ∫_{1≤|ω|≤T} w_s` for `T ≥ 2`;
* `integral_wpow_tendsto_atTop`: `∫_{1≤|ω|≤K} w_{2γ} → ∞` for `2γ < d`;
* `integral_wpow_crit_bdd`: `∫_{1≤|ω|≤T} w_{d+2} ≤ 2d|B₁|` for all `T`;
* `tendsto_integral_wpow_ratio`: `∫_{1≤|ω|≤2K} w_{2γ+2} / ∫_{1≤|ω|≤K} w_{2γ} → 0` for `0 ≤ 2γ < d` (split at a fixed
  radius `T`, doubling, and `∫ w_{2γ} → ∞`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

lemma continuous_wpow (s : ℝ) : Continuous fun x : E => (1 + ‖x‖) ^ (-s) :=
  (continuous_const.add continuous_norm).rpow_const fun x => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)))

lemma wpow_nonneg (s : ℝ) (x : E) : 0 ≤ (1 + ‖x‖) ^ (-s) := by positivity

lemma integrableOn_wpow_closedAnnulus (s r₁ r₂ : ℝ) :
    IntegrableOn (fun x : E => (1 + ‖x‖) ^ (-s)) (closedAnnulus r₁ r₂) μ :=
  (continuous_wpow s).continuousOn.integrableOn_compact (closedAnnulus_isCompact _ _)

/-- Scaling: `∫_{2a≤|ω|≤2b} φ = 2^d ∫_{a≤|ω|≤b} φ(2ω)`. -/
theorem setIntegral_closedAnnulus_two_smul (φ : E → ℝ) (a b : ℝ) :
    ∫ x in closedAnnulus (2 * a) (2 * b), φ x ∂μ =
      2 ^ Module.finrank ℝ E * ∫ x in closedAnnulus a b, φ ((2 : ℝ) • x) ∂μ := by
  rw [← integral_indicator (closedAnnulus_measurableSet _ _),
    ← integral_indicator (closedAnnulus_measurableSet _ _)]
  have h := Measure.integral_comp_smul μ ((closedAnnulus (2 * a) (2 * b) : Set E).indicator φ) (2 : ℝ)
  have hfun : (fun x => (closedAnnulus (2 * a) (2 * b) : Set E).indicator φ ((2 : ℝ) • x)) =
      (closedAnnulus a b : Set E).indicator fun x => φ ((2 : ℝ) • x) := by
    funext x
    have hn : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by rw [norm_smul, Real.norm_two]
    by_cases hx : x ∈ (closedAnnulus a b : Set E)
    · have : (2 : ℝ) • x ∈ (closedAnnulus (2 * a) (2 * b) : Set E) := by
        obtain ⟨h1, h2⟩ := hx; exact ⟨by rw [hn]; linarith, by rw [hn]; linarith⟩
      rw [indicator_of_mem this, indicator_of_mem hx]
    · have : (2 : ℝ) • x ∉ (closedAnnulus (2 * a) (2 * b) : Set E) := by
        rintro ⟨h1, h2⟩; rw [hn] at h1 h2; exact hx ⟨by linarith, by linarith⟩
      rw [indicator_of_notMem this, indicator_of_notMem hx]
  rw [hfun] at h
  rw [h, smul_eq_mul, ← mul_assoc, abs_inv, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), one_mul]

/-- `∫_{a≤|ω|≤c} f ≤ ∫_{a≤|ω|≤b} f + ∫_{b≤|ω|≤c} f` for `f ≥ 0` integrable on the larger annulus. -/
theorem setIntegral_closedAnnulus_split_le {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) {a b c : ℝ}
    (hi : IntegrableOn f (closedAnnulus a c) μ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫ x in closedAnnulus a c, f x ∂μ ≤ (∫ x in closedAnnulus a b, f x ∂μ) + ∫ x in closedAnnulus b c, f x ∂μ := by
  set A1 : Set E := closedAnnulus a b
  set A2 : Set E := {x | b < ‖x‖ ∧ ‖x‖ ≤ c}
  have hA2m : MeasurableSet A2 :=
    (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hU : (closedAnnulus a c : Set E) = A1 ∪ A2 := by
    ext x
    simp only [A1, A2, closedAnnulus, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : ‖x‖ ≤ b
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨lt_of_not_ge h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans hbc⟩
      · exact ⟨by linarith, h2⟩
  have hdisj : Disjoint A1 A2 := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h2⟩ ⟨h3, _⟩
    linarith
  have hi1 : IntegrableOn f A1 μ := hi.mono_set (hU ▸ subset_union_left)
  have hi2 : IntegrableOn f A2 μ := hi.mono_set (hU ▸ subset_union_right)
  have hA2sub : A2 ⊆ closedAnnulus b c := fun x hx => ⟨hx.1.le, hx.2⟩
  have hi2' : IntegrableOn f (closedAnnulus b c) μ :=
    hi.mono_set fun x hx => ⟨hab.trans hx.1, hx.2⟩
  rw [hU, setIntegral_union hdisj hA2m hi1 hi2]
  exact add_le_add le_rfl (setIntegral_mono_set hi2' (Eventually.of_forall hf) (Eventually.of_forall hA2sub))

lemma wpow_two_smul_le {s : ℝ} (hs : 0 ≤ s) (x : E) :
    (1 + ‖(2 : ℝ) • x‖) ^ (-s) ≤ (1 + ‖x‖) ^ (-s) := by
  rw [norm_smul, Real.norm_two]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_nonneg x]) (by linarith)

lemma wpow_two_smul_ge {s : ℝ} (hs : 0 ≤ s) (x : E) :
    (2 : ℝ) ^ (-s) * (1 + ‖x‖) ^ (-s) ≤ (1 + ‖(2 : ℝ) • x‖) ^ (-s) := by
  rw [norm_smul, Real.norm_two, ← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_nonneg x]) (by linarith)

/-- **Doubling**: `∫_{T≤|ω|≤2T} w_s ≤ 2^d ∫_{T/2≤|ω|≤T} w_s`, `s ≥ 0`. -/
theorem integral_wpow_double_le {s : ℝ} (hs : 0 ≤ s) (T : ℝ) :
    ∫ x in closedAnnulus T (2 * T), (1 + ‖x‖) ^ (-s) ∂μ ≤
      2 ^ Module.finrank ℝ E * ∫ x in closedAnnulus (T / 2) T, (1 + ‖x‖) ^ (-s) ∂μ := by
  have e := setIntegral_closedAnnulus_two_smul μ (fun x : E => (1 + ‖x‖) ^ (-s)) (T / 2) T
  rw [show 2 * (T / 2) = T by ring] at e
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_on (((continuous_wpow s).comp (continuous_const_smul (2 : ℝ))).continuousOn.integrableOn_compact
    (closedAnnulus_isCompact _ _)) (integrableOn_wpow_closedAnnulus μ s _ _) (closedAnnulus_measurableSet _ _)
    fun x _ => wpow_two_smul_le hs x

/-- **Inner shell**: `∫_{1/2≤|ω|≤1} w_s ≤ 2^s ∫_{1≤|ω|≤2} w_s`, `s ≥ 0`. -/
theorem integral_wpow_inner_le {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in closedAnnulus (1 / 2) 1, (1 + ‖x‖) ^ (-s) ∂μ ≤
      2 ^ s * ∫ x in closedAnnulus 1 2, (1 + ‖x‖) ^ (-s) ∂μ := by
  have e := setIntegral_closedAnnulus_two_smul μ (fun x : E => (1 + ‖x‖) ^ (-s)) (1 / 2) 1
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, mul_one] at e
  rw [e]
  have hI : 0 ≤ ∫ x in closedAnnulus (1 / 2) 1, (1 + ‖x‖) ^ (-s) ∂μ :=
    setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun x _ => wpow_nonneg s x
  have hmono : (2 : ℝ) ^ (-s) * ∫ x in closedAnnulus (1 / 2) 1, (1 + ‖x‖) ^ (-s) ∂μ ≤
      ∫ x in closedAnnulus (1 / 2) 1, (1 + ‖(2 : ℝ) • x‖) ^ (-s) ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((integrableOn_wpow_closedAnnulus μ s _ _).const_mul _) ?_
      (closedAnnulus_measurableSet _ _) fun x _ => wpow_two_smul_ge hs x
    exact ((continuous_wpow s).comp (continuous_const_smul (2 : ℝ))).continuousOn.integrableOn_compact
      (closedAnnulus_isCompact _ _)
  have h2d : (1 : ℝ) ≤ 2 ^ Module.finrank ℝ E := one_le_pow₀ (by norm_num)
  have hJ : 0 ≤ ∫ x in closedAnnulus (1 / 2) 1, (1 + ‖(2 : ℝ) • x‖) ^ (-s) ∂μ :=
    setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun x _ => wpow_nonneg s _
  have h22 : (2 : ℝ) ^ s * 2 ^ (-s) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have h2s : 0 ≤ (2 : ℝ) ^ s := by positivity
  calc ∫ x in closedAnnulus (1 / 2) 1, (1 + ‖x‖) ^ (-s) ∂μ
      = 2 ^ s * (2 ^ (-s) * ∫ x in closedAnnulus (1 / 2) 1, (1 + ‖x‖) ^ (-s) ∂μ) := by
        rw [← mul_assoc, h22, one_mul]
    _ ≤ 2 ^ s * ∫ x in closedAnnulus (1 / 2) 1, (1 + ‖(2 : ℝ) • x‖) ^ (-s) ∂μ := by gcongr
    _ ≤ 2 ^ s * (2 ^ Module.finrank ℝ E * ∫ x in closedAnnulus (1 / 2) 1, (1 + ‖(2 : ℝ) • x‖) ^ (-s) ∂μ) := by
        gcongr; exact le_mul_of_one_le_left hJ h2d

/-- `∫_{1/2≤|ω|≤T} w_s ≤ (2^s + 1) ∫_{1≤|ω|≤T} w_s` for `T ≥ 2`. -/
theorem integral_wpow_inner_enlarge_le {s T : ℝ} (hs : 0 ≤ s) (hT : 2 ≤ T) :
    ∫ x in closedAnnulus (1 / 2) T, (1 + ‖x‖) ^ (-s) ∂μ ≤
      (2 ^ s + 1) * ∫ x in closedAnnulus 1 T, (1 + ‖x‖) ^ (-s) ∂μ := by
  have hsplit := setIntegral_closedAnnulus_split_le μ (wpow_nonneg s) (integrableOn_wpow_closedAnnulus μ s _ _)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ T)
  have hin := integral_wpow_inner_le μ hs
  have h12 : ∫ x in closedAnnulus 1 2, (1 + ‖x‖) ^ (-s) ∂μ ≤ ∫ x in closedAnnulus 1 T, (1 + ‖x‖) ^ (-s) ∂μ :=
    setIntegral_mono_set (integrableOn_wpow_closedAnnulus μ s _ _) (Eventually.of_forall fun x => wpow_nonneg s x)
      (Eventually.of_forall fun x hx => ⟨hx.1, hx.2.trans hT⟩)
  have h2s : 0 ≤ (2 : ℝ) ^ s := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h12 h2s]

/-- **Enlargement**: `∫_{1/2≤|ω|≤2K} w_s ≤ (2^s + 1 + 2^d) ∫_{1≤|ω|≤K} w_s` for `K ≥ 2`, `s ≥ 0`. -/
theorem integral_wpow_enlarge_le {s K : ℝ} (hs : 0 ≤ s) (hK : 2 ≤ K) :
    ∫ x in closedAnnulus (1 / 2) (2 * K), (1 + ‖x‖) ^ (-s) ∂μ ≤
      (2 ^ s + 1 + 2 ^ Module.finrank ℝ E) * ∫ x in closedAnnulus 1 K, (1 + ‖x‖) ^ (-s) ∂μ := by
  have hs1 := setIntegral_closedAnnulus_split_le μ (wpow_nonneg s) (integrableOn_wpow_closedAnnulus μ s _ _)
    (by linarith : (1 / 2 : ℝ) ≤ K) (by linarith : K ≤ 2 * K)
  have hin := integral_wpow_inner_enlarge_le μ hs hK
  have hdbl := integral_wpow_double_le μ hs K
  have hhalf : ∫ x in closedAnnulus (K / 2) K, (1 + ‖x‖) ^ (-s) ∂μ ≤ ∫ x in closedAnnulus 1 K, (1 + ‖x‖) ^ (-s) ∂μ :=
    setIntegral_mono_set (integrableOn_wpow_closedAnnulus μ s _ _) (Eventually.of_forall fun x => wpow_nonneg s x)
      (Eventually.of_forall fun x hx => ⟨by linarith [hx.1], hx.2⟩)
  have h2d : (0 : ℝ) ≤ 2 ^ Module.finrank ℝ E := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hhalf h2d]

/-- `∫_{1≤|ω|≤K} w_{2γ} → ∞` as `K → ∞` when `2γ < d`. -/
theorem integral_wpow_tendsto_atTop [Nontrivial E] {γ : ℝ} (hγ : 0 ≤ γ)
    (hγd : 2 * γ < Module.finrank ℝ E) :
    Tendsto (fun K : ℝ => ∫ x in closedAnnulus 1 K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ) atTop atTop := by
  set d := Module.finrank ℝ E
  set V := μ.real (ball (0 : E) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ (0 : E) one_pos).ne' measure_ball_lt_top.ne
  -- lower bound `∫_{1≤|ω|≤K} ≥ V 2^{-2γ} K^{d-2γ} - V`
  have hlow : ∀ K : ℝ, 1 ≤ K → V / 2 ^ (2 * γ) * K ^ ((d : ℝ) - 2 * γ) - V ≤
      ∫ x in closedAnnulus 1 K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ := by
    intro K hK
    have hr := rpow_le_lintegral_ball μ hγ hK
    have hint : IntegrableOn (fun x : E => (1 + ‖x‖) ^ (-(2 * γ))) (closedBall (0 : E) K) μ :=
      (continuous_wpow _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => wpow_nonneg _ x),
      ← ENNReal.ofReal_mul (by positivity)] at hr
    have hr' := (ENNReal.ofReal_le_ofReal_iff (by
      exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_closedBall fun x _ => wpow_nonneg _ x))).1 hr
    -- split the ball
    have hsub : closedBall (0 : E) K ⊆ closedBall (0 : E) 1 ∪ closedAnnulus 1 K := by
      intro x hx
      rw [mem_closedBall, dist_zero_right] at hx
      by_cases h : ‖x‖ ≤ 1
      · exact Or.inl (by rw [mem_closedBall, dist_zero_right]; exact h)
      · exact Or.inr ⟨le_of_lt (lt_of_not_ge h), hx⟩
    have hiU : IntegrableOn (fun x : E => (1 + ‖x‖) ^ (-(2 * γ))) (closedBall (0 : E) 1 ∪ closedAnnulus 1 K) μ :=
      ((continuous_wpow _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).union
        (integrableOn_wpow_closedAnnulus μ _ _ _)
    have h1 : ∫ x in closedBall (0 : E) K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ ≤
        ∫ x in closedBall (0 : E) 1 ∪ closedAnnulus 1 K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ :=
      setIntegral_mono_set hiU (Eventually.of_forall fun x => wpow_nonneg _ x) (Eventually.of_forall hsub)
    have h2 : ∫ x in closedBall (0 : E) 1 ∪ closedAnnulus 1 K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ ≤
        (∫ x in closedBall (0 : E) 1, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ) +
          ∫ x in closedAnnulus 1 K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ := by
      rw [← integral_add_measure (hiU.mono_set subset_union_left) (hiU.mono_set subset_union_right)]
      exact integral_mono_measure (Measure.restrict_union_le _ _)
        (Eventually.of_forall fun x => wpow_nonneg _ x)
        ((hiU.mono_set subset_union_left).integrable.add_measure (hiU.mono_set subset_union_right))
    have h3 : ∫ x in closedBall (0 : E) 1, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ ≤ V := by
      calc ∫ x in closedBall (0 : E) 1, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ ≤ ∫ x in closedBall (0 : E) 1, (1 : ℝ) ∂μ :=
            setIntegral_mono_on ((continuous_wpow _).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
              (integrableOn_const (measure_closedBall_lt_top).ne) measurableSet_closedBall fun x _ =>
                Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith)
        _ = V := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
            simp only [V, Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball]
    have h2g : 0 < (2 : ℝ) ^ (2 * γ) := by positivity
    have : V / 2 ^ (2 * γ) * K ^ ((d : ℝ) - 2 * γ) ≤ ∫ x in closedBall (0 : E) K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h2g]
      have e : 2 ^ (2 * γ) / V * (∫ x in closedBall (0 : E) K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ) * V =
          (∫ x in closedBall (0 : E) K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ) * 2 ^ (2 * γ) := by
        field_simp
      have := mul_le_mul_of_nonneg_right hr' hV.le
      rw [e] at this
      linarith
    linarith
  have hpow : Tendsto (fun K : ℝ => V / 2 ^ (2 * γ) * K ^ ((d : ℝ) - 2 * γ) - V) atTop atTop := by
    refine tendsto_atTop_add_const_right _ _ ?_
    exact (tendsto_rpow_atTop (by linarith)).const_mul_atTop (by positivity)
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop 1 |>.mono fun K hK => hlow K hK) hpow

/-- **Critical case**: `∫_{1≤|ω|≤T} w_{d+2} ≤ 2d|B₁|` for every `T` (`ϑ_a` bounded for `γ_a = d/2`). -/
theorem integral_wpow_crit_bdd [Nontrivial E] (T : ℝ) :
    ∫ x in closedAnnulus 1 T, (1 + ‖x‖) ^ (-((Module.finrank ℝ E : ℝ) + 2)) ∂μ ≤
      2 * Module.finrank ℝ E * μ.real (ball (0 : E) 1) := by
  set d := Module.finrank ℝ E
  have ht := lintegral_tail_rpow_le μ (s := (d : ℝ) + 2) (N := 1 / 2) (by linarith) (by norm_num)
  have hsub : (closedAnnulus 1 T : Set E) ⊆ {x : E | 1 / 2 < ‖x‖} := fun x hx => by
    show 1 / 2 < ‖x‖; linarith [hx.1]
  have hi := integrableOn_wpow_closedAnnulus μ ((d : ℝ) + 2) 1 T
  have hle : ENNReal.ofReal (∫ x in closedAnnulus 1 T, (1 + ‖x‖) ^ (-((d : ℝ) + 2)) ∂μ) ≤
      ENNReal.ofReal (d * μ.real (ball (0 : E) 1) * ((1 / 2) ^ ((d : ℝ) - (d + 2)) / (d + 2 - d))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => wpow_nonneg _ x)]
    exact (lintegral_mono_set hsub).trans ht
  have hV : 0 ≤ μ.real (ball (0 : E) 1) := measureReal_nonneg
  have e : ((1 / 2 : ℝ) ^ ((d : ℝ) - (d + 2)) / (d + 2 - d)) = 2 := by
    rw [show (d : ℝ) - (d + 2) = -2 by ring, show (d : ℝ) + 2 - d = 2 by ring, Real.rpow_neg (by norm_num)]
    norm_num
  rw [e] at hle
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  linarith

/-- **`ϑ = o(b²)`**: for `0 ≤ 2γ < d`,
`∫_{1≤|ω|≤2K} w_{2γ}w_1² / ∫_{1≤|ω|≤K} w_{2γ} → 0` as `K → ∞` (`w_{2γ}w_1² = w_{2γ+2}`). -/
theorem tendsto_integral_wpow_ratio [Nontrivial E] {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ < Module.finrank ℝ E) :
    Tendsto (fun K : ℝ => (∫ x in closedAnnulus 1 (2 * K), (1 + ‖x‖) ^ (-(2 * γ + 2)) ∂μ) /
      ∫ x in closedAnnulus 1 K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ) atTop (𝓝 0) := by
  set d := Module.finrank ℝ E
  set b : ℝ → ℝ := fun K => ∫ x in closedAnnulus 1 K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ
  set θ : ℝ → ℝ := fun K => ∫ x in closedAnnulus 1 (2 * K), (1 + ‖x‖) ^ (-(2 * γ + 2)) ∂μ
  have hb := integral_wpow_tendsto_atTop μ hγ hγd
  have hθ0 : ∀ K, 0 ≤ θ K := fun K => setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun x _ => wpow_nonneg _ x
  set D : ℝ := 2 ^ (2 * γ) + 1 + 2 ^ d
  have hD : 0 < D := by positivity
  -- for each `T ≥ 1`, eventually `θ K ≤ θ(T) + (1+T)^{-2} D b K`
  have hsplit : ∀ T : ℝ, 1 ≤ T → ∀ K : ℝ, 2 ≤ K → T ≤ 2 * K →
      θ K ≤ θ T + (1 + T) ^ (-(2 : ℝ)) * (D * b K) := by
    intro T hT K hK hTK
    have h1 := setIntegral_closedAnnulus_split_le μ (wpow_nonneg (2 * γ + 2))
      (integrableOn_wpow_closedAnnulus μ _ 1 (2 * K)) hT hTK
    have hθT : ∫ x in closedAnnulus 1 T, (1 + ‖x‖) ^ (-(2 * γ + 2)) ∂μ ≤ θ T :=
      setIntegral_mono_set (integrableOn_wpow_closedAnnulus μ _ _ _) (Eventually.of_forall fun x => wpow_nonneg _ x)
        (Eventually.of_forall fun x hx => ⟨hx.1, hx.2.trans (by linarith)⟩)
    have h2 : ∫ x in closedAnnulus T (2 * K), (1 + ‖x‖) ^ (-(2 * γ + 2)) ∂μ ≤
        (1 + T) ^ (-(2 : ℝ)) * ∫ x in closedAnnulus T (2 * K), (1 + ‖x‖) ^ (-(2 * γ)) ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrableOn_wpow_closedAnnulus μ _ _ _)
        ((integrableOn_wpow_closedAnnulus μ _ _ _).const_mul _) (closedAnnulus_measurableSet _ _) fun x hx => ?_
      have hxT : T ≤ ‖x‖ := hx.1
      rw [show -(2 * γ + 2) = -(2 : ℝ) + -(2 * γ) by ring, Real.rpow_add (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))
        (wpow_nonneg _ x)
    have h3 : ∫ x in closedAnnulus T (2 * K), (1 + ‖x‖) ^ (-(2 * γ)) ∂μ ≤ D * b K := by
      have hA : ∫ x in closedAnnulus T (2 * K), (1 + ‖x‖) ^ (-(2 * γ)) ∂μ ≤
          ∫ x in closedAnnulus (1 / 2) (2 * K), (1 + ‖x‖) ^ (-(2 * γ)) ∂μ :=
        setIntegral_mono_set (integrableOn_wpow_closedAnnulus μ _ _ _) (Eventually.of_forall fun x => wpow_nonneg _ x)
          (Eventually.of_forall fun x hx => ⟨by linarith [hx.1], hx.2⟩)
      exact hA.trans (integral_wpow_enlarge_le μ (by positivity) hK)
    have hT2 : 0 ≤ (1 + T) ^ (-(2 : ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hT2]
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose `T` with `(1+T)^{-2} D < ε/2`
  obtain ⟨T, hT1, hTε⟩ : ∃ T : ℝ, 1 ≤ T ∧ (1 + T) ^ (-(2 : ℝ)) * D < ε / 2 := by
    have ht : Tendsto (fun T : ℝ => (1 + T) ^ (-(2 : ℝ)) * D) atTop (𝓝 (0 * D)) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
        (tendsto_atTop_add_const_left _ 1 tendsto_id)).mul_const D
    rw [zero_mul] at ht
    obtain ⟨T, hT⟩ := ((ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).and
      (eventually_ge_atTop 1)).exists
    exact ⟨T, hT.2, hT.1⟩
  -- eventually `b K > 2 θ(T)/ε` and `b K > 0`
  obtain ⟨K₀, hK₀⟩ := (eventually_atTop.1 ((hb.eventually_gt_atTop (2 * θ T / ε + 1))))
  refine ⟨max K₀ (max 2 T), fun K hK => ?_⟩
  have hKK₀ : K₀ ≤ K := (le_max_left _ _).trans hK
  have hK2 : 2 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKT : T ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hbK := hK₀ K hKK₀
  have hθT0 := hθ0 T
  have hbpos : 0 < b K := by
    have : 0 ≤ 2 * θ T / ε := by positivity
    linarith
  have hs := hsplit T hT1 K hK2 (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hθ0 K) hbpos.le), div_lt_iff₀ hbpos]
  have hθTb : θ T < ε / 2 * b K := by
    have h1 : 2 * θ T / ε < b K := by linarith
    rw [div_lt_iff₀ hε] at h1
    nlinarith
  have : (1 + T) ^ (-(2 : ℝ)) * (D * b K) < ε / 2 * b K := by
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hTε hbpos
  show θ K < ε * b K
  linarith

end GaussianLean
