import Mathlib

/-!
# The taper factor `κ_χ ≥ 1` and the efficiency `eff(χ) ≤ 1` (Cauchy–Schwarz for tapers; microergodic paper,
definition before Theorem `thm:clt`, Remark `rem:efficiency`)

The paper defines, for a taper `χ` supported in a cube of side `L`,
`κ_χ = L^d ∫χ⁴ / (∫χ²)² ≥ 1`, and `eff(χ) = (∫χ²)² / (|D| ∫χ⁴) ≤ 1`, "which can be made arbitrarily close to `1`".

* `sq_integral_sq_le`: `(∫χ²)² ≤ μ(K) ∫χ⁴` when `χ` vanishes off a set `K` of finite measure (Cauchy–Schwarz),
  with **equality iff `χ²` is a.e. constant on `K`** (`sq_integral_sq_eq_iff`);
* `kappa_ge_one`: `κ_χ ≥ 1` in the paper's normalization (`χ : ℝᵈ → ℝ` vanishing off a cube of side `L`,
  `volume` = Lebesgue measure);
* `eff_le_one`: `eff(χ) ≤ 1` for `χ` vanishing off `D`;
* `eff_ge_of_plateau`: a plateau taper (`0 ≤ χ ≤ 1`, `χ = 1` on `K' ⊆ D`) has `eff(χ) ≥ (|K'|/|D|)²`, so
  `eff → 1` along plateau tapers whose plateau fills `D`.
-/

open MeasureTheory
open scoped ENNReal

namespace GaussianLean

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Key identity: `∫_K (χ² - c)² = ∫χ⁴ - (∫χ²)²/μ(K)` with `c = ∫χ²/μ(K)`. -/
lemma integral_sq_sub_mean {K : Set α} (_hK : MeasurableSet K) (hKfin : μ K ≠ ∞) (hKpos : μ K ≠ 0)
    (χ : α → ℝ) (h2 : IntegrableOn (fun x => χ x ^ 2) K μ) (h4 : IntegrableOn (fun x => χ x ^ 4) K μ) :
    ∫ x in K, (χ x ^ 2 - (∫ y in K, χ y ^ 2 ∂μ) / (μ K).toReal) ^ 2 ∂μ =
      ∫ x in K, χ x ^ 4 ∂μ - (∫ x in K, χ x ^ 2 ∂μ) ^ 2 / (μ K).toReal := by
  set c := (∫ y in K, χ y ^ 2 ∂μ) / (μ K).toReal
  set I2 := ∫ y in K, χ y ^ 2 ∂μ
  have hV : 0 < (μ K).toReal := ENNReal.toReal_pos hKpos hKfin
  have hexp : (fun x => (χ x ^ 2 - c) ^ 2) = fun x => (χ x ^ 4 - 2 * c * χ x ^ 2) + c ^ 2 := by
    funext x; ring
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hKfin
  have hA : Integrable (fun x => χ x ^ 4 - 2 * c * χ x ^ 2) (μ.restrict K) := h4.sub (h2.const_mul _)
  have hB : Integrable (fun x => 2 * c * χ x ^ 2) (μ.restrict K) := h2.const_mul _
  rw [hexp, integral_add hA (integrable_const _), integral_sub h4 hB,
    integral_const_mul, integral_const]
  simp only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
  simp only [c]
  field_simp
  ring

/-- **Cauchy–Schwarz for the taper**: `(∫_K χ²)² ≤ μ(K) ∫_K χ⁴`. -/
theorem sq_integral_sq_le {K : Set α} (hK : MeasurableSet K) (hKfin : μ K ≠ ∞)
    (χ : α → ℝ) (h2 : IntegrableOn (fun x => χ x ^ 2) K μ) (h4 : IntegrableOn (fun x => χ x ^ 4) K μ) :
    (∫ x in K, χ x ^ 2 ∂μ) ^ 2 ≤ (μ K).toReal * ∫ x in K, χ x ^ 4 ∂μ := by
  by_cases hKpos : μ K = 0
  · have : μ.restrict K = 0 := Measure.restrict_eq_zero.mpr hKpos
    simp [this]
  have hV : 0 < (μ K).toReal := ENNReal.toReal_pos hKpos hKfin
  have h := integral_sq_sub_mean hK hKfin hKpos χ h2 h4
  have hnn : 0 ≤ ∫ x in K, (χ x ^ 2 - (∫ y in K, χ y ^ 2 ∂μ) / (μ K).toReal) ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg _
  rw [h, sub_nonneg, div_le_iff₀ hV] at hnn
  linarith

/-- **Equality case**: `(∫_K χ²)² = μ(K) ∫_K χ⁴` iff `χ²` is a.e. constant on `K`. -/
theorem sq_integral_sq_eq_iff {K : Set α} (hK : MeasurableSet K) (hKfin : μ K ≠ ∞) (hKpos : μ K ≠ 0)
    (χ : α → ℝ) (h2 : IntegrableOn (fun x => χ x ^ 2) K μ) (h4 : IntegrableOn (fun x => χ x ^ 4) K μ) :
    (∫ x in K, χ x ^ 2 ∂μ) ^ 2 = (μ K).toReal * ∫ x in K, χ x ^ 4 ∂μ ↔
      ∃ c : ℝ, ∀ᵐ x ∂(μ.restrict K), χ x ^ 2 = c := by
  have hV : 0 < (μ K).toReal := ENNReal.toReal_pos hKpos hKfin
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hKfin
  set c := (∫ y in K, χ y ^ 2 ∂μ) / (μ K).toReal
  have hint : Integrable (fun x => (χ x ^ 2 - c) ^ 2) (μ.restrict K) := by
    have : (fun x => (χ x ^ 2 - c) ^ 2) = fun x => (χ x ^ 4 - 2 * c * χ x ^ 2) + c ^ 2 := by
      funext x; ring
    rw [this]; exact (h4.sub (h2.const_mul _)).add (integrable_const _)
  have hzero := integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (χ x ^ 2 - c)) hint
  rw [integral_sq_sub_mean hK hKfin hKpos χ h2 h4] at hzero
  constructor
  · intro heq
    refine ⟨c, ?_⟩
    have h0 : ∫ x in K, χ x ^ 4 ∂μ - (∫ x in K, χ x ^ 2 ∂μ) ^ 2 / (μ K).toReal = 0 := by
      rw [heq]; field_simp; ring
    filter_upwards [hzero.mp h0] with x hx
    simpa [sub_eq_zero] using hx
  · rintro ⟨c', hc'⟩
    -- integrate the a.e. identity
    have hI2 : ∫ x in K, χ x ^ 2 ∂μ = c' * (μ K).toReal := by
      rw [integral_congr_ae hc', integral_const]; simp [Measure.real, smul_eq_mul, mul_comm]
    have hI4 : ∫ x in K, χ x ^ 4 ∂μ = c' ^ 2 * (μ K).toReal := by
      have : ∀ᵐ x ∂(μ.restrict K), χ x ^ 4 = c' ^ 2 := by
        filter_upwards [hc'] with x hx; rw [← hx]; ring
      rw [integral_congr_ae this, integral_const]; simp [Measure.real, smul_eq_mul, mul_comm]
    rw [hI2, hI4]; ring

/-! ### The paper's normalization on `ℝᵈ` -/

/-- The cube `[a, a+L]^d`. -/
def cube {d : ℕ} (a : Fin d → ℝ) (L : ℝ) : Set (Fin d → ℝ) := Set.univ.pi fun i => Set.Icc (a i) (a i + L)

lemma volume_cube {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    (volume (cube a L)).toReal = L ^ d := by
  rw [cube, volume_pi_pi]
  simp [Real.volume_Icc, ENNReal.toReal_ofReal hL]

/-- The taper factor `κ_χ = L^d ∫χ⁴ / (∫χ²)²` of the paper. -/
noncomputable def kappa {d : ℕ} (L : ℝ) (χ : (Fin d → ℝ) → ℝ) : ℝ :=
  L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2

/-- **`κ_χ ≥ 1`** for a continuous taper `χ ≢ 0` vanishing outside a cube of side `L`. -/
theorem kappa_ge_one {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L) (χ : (Fin d → ℝ) → ℝ)
    (hχ : Continuous χ) (hsupp : ∀ x, x ∉ cube a L → χ x = 0) (hne : ∃ x, χ x ≠ 0) :
    1 ≤ kappa L χ := by
  set K := cube a L
  have hKc : IsCompact K := isCompact_univ_pi fun i => isCompact_Icc
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hKfin : volume K ≠ ∞ := hKc.measure_lt_top.ne
  have h2 : IntegrableOn (fun x => χ x ^ 2) K := (hχ.pow 2).continuousOn.integrableOn_compact hKc
  have h4 : IntegrableOn (fun x => χ x ^ 4) K := (hχ.pow 4).continuousOn.integrableOn_compact hKc
  have hres : ∀ k : ℕ, 0 < k → ∫ x, χ x ^ k = ∫ x in K, χ x ^ k := by
    intro k hk
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx; rw [hsupp x hx]; exact zero_pow hk.ne'
  -- `∫χ² > 0`
  obtain ⟨x0, hx0⟩ := hne
  have hpos2 : 0 < ∫ x, χ x ^ 2 := by
    have hint : Integrable (fun x => χ x ^ 2) := by
      have : (fun x => χ x ^ 2) = K.indicator (fun x => χ x ^ 2) := by
        funext x; by_cases hx : x ∈ K
        · simp [hx]
        · simp [hx, hsupp x hx]
      rw [this]; exact h2.integrable_indicator hKm
    rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hint]
    have hopen : IsOpen (Function.support fun x => χ x ^ 2) :=
      isOpen_ne_fun (hχ.pow 2) continuous_const
    have hne' : (Function.support fun x => χ x ^ 2).Nonempty :=
      ⟨x0, by simp [Function.mem_support, hx0]⟩
    exact hopen.measure_pos volume hne'
  have hCS := sq_integral_sq_le hKm hKfin χ h2 h4
  rw [← hres 2 (by norm_num), ← hres 4 (by norm_num), volume_cube a hL] at hCS
  unfold kappa
  rw [le_div_iff₀ (pow_pos hpos2 2), one_mul]
  exact hCS

/-! ### Remark `rem:efficiency` -/

/-- `eff(χ) = (∫χ²)² / (|D| ∫χ⁴)`. -/
noncomputable def eff (χ : α → ℝ) (D : Set α) (μ : Measure α) : ℝ :=
  (∫ x, χ x ^ 2 ∂μ) ^ 2 / ((μ D).toReal * ∫ x, χ x ^ 4 ∂μ)

/-- `eff(χ) ≤ 1` for `χ` vanishing off `D`, `|D| < ∞`. -/
theorem eff_le_one {D : Set α} (hD : MeasurableSet D) (hDfin : μ D ≠ ∞) (χ : α → ℝ)
    (hsupp : ∀ x, x ∉ D → χ x = 0) (h2 : IntegrableOn (fun x => χ x ^ 2) D μ)
    (h4 : IntegrableOn (fun x => χ x ^ 4) D μ) : eff χ D μ ≤ 1 := by
  have hres : ∀ k : ℕ, 0 < k → ∫ x, χ x ^ k ∂μ = ∫ x in D, χ x ^ k ∂μ := by
    intro k hk
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx; rw [hsupp x hx]; exact zero_pow hk.ne'
  have hCS := sq_integral_sq_le hD hDfin χ h2 h4
  rw [← hres 2 (by norm_num), ← hres 4 (by norm_num)] at hCS
  unfold eff
  rcases (mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun x => by positivity :
      (0:ℝ) ≤ ∫ x, χ x ^ 4 ∂μ)).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · rw [div_le_one hpos]; exact hCS

/-- **Plateau tapers.** If `0 ≤ χ ≤ 1`, `χ = 1` on `K' ⊆ D` and `χ = 0` off `D`, then
`eff(χ) ≥ (|K'|/|D|)²`; hence `eff(χ) → 1` as the plateau `K'` fills `D`. -/
theorem eff_ge_of_plateau {D K' : Set α} (_hD : MeasurableSet D) (hDfin : μ D ≠ ∞)
    (hK' : MeasurableSet K') (hK'D : K' ⊆ D) (hK'pos : μ K' ≠ 0)
    (χ : α → ℝ) (hχm : Measurable χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
    (hplat : ∀ x ∈ K', χ x = 1) (hsupp : ∀ x, x ∉ D → χ x = 0) :
    ((μ K').toReal / (μ D).toReal) ^ 2 ≤ eff χ D μ := by
  have : IsFiniteMeasure (μ.restrict D) := isFiniteMeasure_restrict.mpr hDfin
  have hK'fin : μ K' ≠ ∞ := ne_top_of_le_ne_top hDfin (measure_mono hK'D)
  have hVK : 0 < (μ K').toReal := ENNReal.toReal_pos hK'pos hK'fin
  have hVD : 0 < (μ D).toReal := ENNReal.toReal_pos
    (fun h => hK'pos (measure_mono_null hK'D h)) hDfin
  have hres : ∀ k : ℕ, 0 < k → ∫ x, χ x ^ k ∂μ = ∫ x in D, χ x ^ k ∂μ := by
    intro k hk
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx; rw [hsupp x hx]; exact zero_pow hk.ne'
  have hb : ∀ k : ℕ, IntegrableOn (fun x => χ x ^ k) D μ := by
    intro k
    refine Integrable.mono' (integrable_const (1:ℝ)) (hχm.pow_const k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (h0 x) k)]
    exact pow_le_one₀ (h0 x) (h1 x)
  -- `∫χ⁴ ≤ |D|`
  have hI4 : ∫ x, χ x ^ 4 ∂μ ≤ (μ D).toReal := by
    rw [hres 4 (by norm_num)]
    calc ∫ x in D, χ x ^ 4 ∂μ ≤ ∫ x in D, (1:ℝ) ∂μ :=
          integral_mono (hb 4) (integrable_const 1) fun x => pow_le_one₀ (h0 x) (h1 x)
      _ = (μ D).toReal := by simp [Measure.real]
  -- `∫χ² ≥ |K'|`
  have hI2 : (μ K').toReal ≤ ∫ x, χ x ^ 2 ∂μ := by
    rw [hres 2 (by norm_num)]
    calc (μ K').toReal = ∫ x in K', χ x ^ 2 ∂μ := by
          rw [setIntegral_congr_fun hK' (g := fun _ => (1:ℝ)) (fun x hx => by simp [hplat x hx])]
          simp [Measure.real]
      _ ≤ ∫ x in D, χ x ^ 2 ∂μ :=
          setIntegral_mono_set (hb 2) (Filter.Eventually.of_forall fun x => sq_nonneg _)
            (Filter.Eventually.of_forall hK'D)
  have hI4pos : 0 < ∫ x, χ x ^ 4 ∂μ := by
    have : ∫ x in K', χ x ^ 4 ∂μ ≤ ∫ x, χ x ^ 4 ∂μ := by
      rw [hres 4 (by norm_num)]
      exact setIntegral_mono_set (hb 4) (Filter.Eventually.of_forall fun x => by positivity)
        (Filter.Eventually.of_forall hK'D)
    have hK4 : ∫ x in K', χ x ^ 4 ∂μ = (μ K').toReal := by
      rw [setIntegral_congr_fun hK' (g := fun _ => (1:ℝ)) (fun x hx => by simp [hplat x hx])]
      simp [Measure.real]
    linarith
  unfold eff
  rw [div_pow, div_le_div_iff₀ (pow_pos hVD 2) (mul_pos hVD hI4pos)]
  have := pow_le_pow_left₀ hVK.le hI2 2
  calc (μ K').toReal ^ 2 * ((μ D).toReal * ∫ x, χ x ^ 4 ∂μ)
      ≤ (∫ x, χ x ^ 2 ∂μ) ^ 2 * ((μ D).toReal * (μ D).toReal) := by
        apply mul_le_mul this (mul_le_mul_of_nonneg_left hI4 hVD.le) (by positivity) (by positivity)
    _ = (∫ x, χ x ^ 2 ∂μ) ^ 2 * (μ D).toReal ^ 2 := by ring

end GaussianLean
