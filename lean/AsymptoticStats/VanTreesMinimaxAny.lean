import AsymptoticStats.VanTreesMinimax

/-!
# Local minimax lower bounds for arbitrary estimators

`AsymptoticStats.VanTreesMinimax` bounds the local minimax risk of an estimator `θ̂` for which the risk
`(θ̂ - θ₀ - x)² q_x` is integrable on `[-ρ, ρ] × X` (field `SubmodelReg.int_risk`), with the risk written as a
Bochner integral. Here the risk is the `ℝ≥0∞`-valued integral `∫⁻ (θ̂ - θ₀ - x)² q_x dμ` (`+∞` allowed), and the
estimator is only assumed measurable: if the risk is bounded on `[-δ, δ]` then `int_risk` holds (Tonelli), and
otherwise it exceeds every bound somewhere on `[-δ, δ]`. The information bound is only needed on the shrinking
neighbourhoods `|x| ≤ M rate_n^{-1/2}`.

Main results:
* `DensReg`: `SubmodelReg` without the estimator fields (`meas`, `int_risk`), plus joint measurability of `q`.
* `DensReg.toSubmodelReg`: a measurable estimator with risk bounded on `[-ρ, ρ]` gives `SubmodelReg`.
* `vanTrees_any`: every `r < {Imax + π²/δ²}⁻¹` is exceeded by the risk at some `|x| ≤ δ`, for every measurable `θ̂`.
* `minimax_any_fixedM`, `minimax_any`: `lim_M liminf_n rate_n · sup_{|x|≤M rate_n^{-1/2}} risk ≥ 1/K` for every
  measurable estimator, from `sup_{|x|≤M rate_n^{-1/2}} I_n(θ_x) ≤ (1+ε) K rate_n + C_{ε,M}`.
* `hinfo_local_of_uniform`: the uniform information bound of `minimax_lower_bound` implies the local one.
All class 1.
-/

namespace AsymptoticStats

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

/-- Regularity of the densities of a one-parameter submodel on `[-ρ, ρ]` (no estimator): `SubmodelReg` without
`meas` and `int_risk`, plus joint measurability of `(x, y) ↦ q x y`. -/
structure DensReg {X : Type*} [MeasurableSpace X] (μ : Measure X) (q q' : ℝ → X → ℝ) (ρ : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ q x y
  deriv : ∀ y, ∀ x ∈ Icc (-ρ) ρ, HasDerivAt (fun t => q t y) (q' x y) x
  mass : ∀ x ∈ Icc (-ρ) ρ, ∫ y, q x y ∂μ = 1
  score_mean : ∀ x ∈ Icc (-ρ) ρ, ∫ y, q' x y ∂μ = 0
  meas : Measurable (fun z : ℝ × X => q z.1 z.2)
  int_info : Integrable (fun z : ℝ × X => q' z.1 z.2 ^ 2 / q z.1 z.2)
    ((volume.restrict (Ioc (-ρ) ρ)).prod μ)
  int_dens : Integrable (fun z : ℝ × X => q z.1 z.2) ((volume.restrict (Ioc (-ρ) ρ)).prod μ)
  int_score : Integrable (fun z : ℝ × X => q' z.1 z.2) ((volume.restrict (Ioc (-ρ) ρ)).prod μ)

/-- `DensReg` on `[-ρ, ρ]` gives it on `[-δ, δ]`, `δ ≤ ρ`. -/
theorem DensReg.mono {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {q q' : ℝ → X → ℝ} {ρ δ : ℝ} (h : DensReg μ q q' ρ) (hδρ : δ ≤ ρ) : DensReg μ q q' δ := by
  have hI : Icc (-δ) δ ⊆ Icc (-ρ) ρ := Icc_subset_Icc (by linarith) hδρ
  have hI' : Ioc (-δ) δ ⊆ Ioc (-ρ) ρ := Ioc_subset_Ioc (by linarith) hδρ
  exact ⟨h.nonneg, fun y x hx => h.deriv y x (hI hx), fun x hx => h.mass x (hI hx),
    fun x hx => h.score_mean x (hI hx), h.meas,
    AsymptoticStats.Integrable.restrict_prod_mono h.int_info hI',
    AsymptoticStats.Integrable.restrict_prod_mono h.int_dens hI',
    AsymptoticStats.Integrable.restrict_prod_mono h.int_score hI'⟩

/-- The `ℝ≥0∞` risk `∫⁻ (θ̂ - θ₀ - x)² q_x dμ` of an estimator `θ̂` of `θ₀ + x`. -/
noncomputable def riskE {X : Type*} [MeasurableSpace X] (μ : Measure X) (q : ℝ → X → ℝ) (θhat : X → ℝ)
    (θ0 x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((θhat y - θ0 - x) ^ 2 * q x y) ∂μ

lemma DensReg.measurable_risk {X : Type*} [MeasurableSpace X] {μ : Measure X} {q q' : ℝ → X → ℝ} {ρ : ℝ}
    (h : DensReg μ q q' ρ) {θhat : X → ℝ} (hT : Measurable θhat) (θ0 : ℝ) :
    Measurable (fun z : ℝ × X => (θhat z.2 - θ0 - z.1) ^ 2 * q z.1 z.2) :=
  ((((hT.comp measurable_snd).sub_const θ0).sub measurable_fst).pow_const 2).mul h.meas

/-- **A measurable estimator with bounded risk on `[-ρ, ρ]` is regular**: `int_risk` by Tonelli. -/
theorem DensReg.toSubmodelReg {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {q q' : ℝ → X → ℝ} {ρ : ℝ} (h : DensReg μ q q' ρ) {θhat : X → ℝ} (hT : Measurable θhat) {θ0 : ℝ}
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hrisk : ∀ x ∈ Icc (-ρ) ρ, riskE μ q θhat θ0 x ≤ B) :
    SubmodelReg μ q q' θhat θ0 ρ := by
  refine ⟨h.nonneg, h.deriv, h.mass, h.score_mean, hT, ?_, h.int_info, h.int_dens, h.int_score⟩
  have hm := h.measurable_risk hT θ0
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hnn : ∀ z : ℝ × X, 0 ≤ (θhat z.2 - θ0 - z.1) ^ 2 * q z.1 z.2 :=
    fun z => mul_nonneg (sq_nonneg _) (h.nonneg _ _)
  unfold HasFiniteIntegral
  have e : ∀ z : ℝ × X, ‖(θhat z.2 - θ0 - z.1) ^ 2 * q z.1 z.2‖ₑ =
      ENNReal.ofReal ((θhat z.2 - θ0 - z.1) ^ 2 * q z.1 z.2) := fun z => Real.eNorm_of_nonneg (hnn z)
  simp_rw [e]
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((θhat (x, y).2 - θ0 - (x, y).1) ^ 2 * q (x, y).1 (x, y).2) ∂μ
        ∂(volume.restrict (Ioc (-ρ) ρ))
      ≤ ∫⁻ _x, B ∂(volume.restrict (Ioc (-ρ) ρ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hrisk x (Ioc_subset_Icc_self hx)
    _ = B * volume (Ioc (-ρ) ρ) := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ < ⊤ := ENNReal.mul_lt_top hB.lt_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)

/-- **The van Trees step for an arbitrary measurable estimator**: every `r < {Imax + π²/δ²}⁻¹` is exceeded by the
risk `∫⁻ (θ̂ - θ₀ - x)² q_x` at some `x ∈ [-δ, δ]`. -/
theorem vanTrees_any {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {q q' : ℝ → X → ℝ} {δ : ℝ} (hδ : 0 < δ) (h : DensReg μ q q' δ) {θhat : X → ℝ} (hT : Measurable θhat)
    (θ0 : ℝ) {Imax : ℝ} (hIb : ∀ x ∈ Icc (-δ) δ, fisherInfo μ q q' x ≤ Imax)
    {r : ℝ} (hr : r < 1 / (Imax + π ^ 2 / δ ^ 2)) :
    ∃ x ∈ Icc (-δ) δ, ENNReal.ofReal r < riskE μ q θhat θ0 x := by
  by_contra hcon
  have hcon' : ∀ x ∈ Icc (-δ) δ, riskE μ q θhat θ0 x ≤ ENNReal.ofReal r := fun x hx =>
    not_lt.1 fun hlt => hcon ⟨x, hx, hlt⟩
  have hI0 : 0 ≤ Imax := le_trans (integral_nonneg fun y => div_nonneg (sq_nonneg _) (h.nonneg _ _))
    (hIb 0 ⟨by linarith, by linarith⟩)
  have hden : 0 < Imax + π ^ 2 / δ ^ 2 := by
    have : 0 < π ^ 2 / δ ^ 2 := div_pos (pow_pos Real.pi_pos 2) (pow_pos hδ 2)
    linarith
  have hbpos : 0 < 1 / (Imax + π ^ 2 / δ ^ 2) := one_div_pos.2 hden
  have hreg := h.toSubmodelReg hT ENNReal.ofReal_ne_top hcon'
  obtain ⟨x, hx, hlt⟩ := vanTrees_submodel hδ hreg hIb (r := max r 0) (max_lt hr hbpos)
  have hm : Measurable fun y => (θhat y - θ0 - x) ^ 2 * q x y :=
    (((hT.sub_const θ0).sub_const x).pow_const 2).mul (h.meas.comp measurable_prodMk_left)
  have heq : ∫ y, (θhat y - θ0 - x) ^ 2 * q x y ∂μ = (riskE μ q θhat θ0 x).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (h.nonneg _ _))
      hm.aestronglyMeasurable
  have h1 : (riskE μ q θhat θ0 x).toReal ≤ (ENNReal.ofReal r).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcon' x hx)
  have h2 : (ENNReal.ofReal r).toReal = max r 0 := ENNReal.toReal_ofReal'
  rw [heq] at hlt
  exact absurd (hlt.trans_le (h1.trans h2.le)) (lt_irrefl _)

/-- **Local minimax lower bound for arbitrary estimators, fixed `M`**: with `δ_n = M rate_n^{-1/2}`,
`rate_n → ∞`, and the local information bound `sup_{|x|≤δ_n} I_n(θ_x) ≤ (1+ε) K rate_n + C_ε`,
`liminf_n rate_n · sup_{|x|≤δ_n} ∫⁻(θ̂_n - θ₀ - x)² q_{n,x} ≥ 1/(K + π²/M²)` for every measurable `θ̂_n`. -/
theorem minimax_any_fixedM {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, SFinite (μ n)] {q q' : ∀ n, ℝ → X n → ℝ} {θhat : ∀ n, X n → ℝ}
    {θ0 ρ K : ℝ} {rate : ℕ → ℝ} (hρ : 0 < ρ) (hK : 0 < K) (hrate : Tendsto rate atTop atTop)
    (hreg : ∀ n, DensReg (μ n) (q n) (q' n) ρ) (hT : ∀ n, Measurable (θhat n))
    {M : ℝ} (hM : 0 < M)
    (hinfo : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Icc (-(M / √(rate n))) (M / √(rate n)),
      fisherInfo (μ n) (q n) (q' n) x ≤ (1 + ε) * K * rate n + C)
    {c : ℝ} (hc : c < 1 / (K + π ^ 2 / M ^ 2)) :
    ∀ᶠ n in atTop, ∃ x ∈ Icc (-(M / √(rate n))) (M / √(rate n)),
      ENNReal.ofReal c < ENNReal.ofReal (rate n) * riskE (μ n) (q n) (θhat n) θ0 x := by
  set B0 := K + π ^ 2 / M ^ 2 with hB0
  have hB0pos : 0 < B0 := by positivity
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_between (max_lt hc (by positivity : (0:ℝ) < 1 / B0))
  have hc₂pos : 0 < c₂ := (le_max_right _ _).trans_lt hc₂
  have hcc₂ : c < c₂ := (le_max_left _ _).trans_lt hc₂
  have hc₂B0 : c₂ * B0 < 1 := by rwa [lt_div_iff₀ hB0pos] at hc₂'
  set ε := (1 - c₂ * B0) / (2 * c₂ * K) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨C, hev⟩ := hinfo ε hεpos
  set B := (1 + ε) * K + π ^ 2 / M ^ 2 with hB
  have hc₂B : c₂ * B < 1 := by
    have e1 : c₂ * B = c₂ * B0 + c₂ * ε * K := by rw [hB, hB0]; ring
    have e2 : c₂ * ε * K = (1 - c₂ * B0) / 2 := by
      rw [hε]; field_simp
    have : c₂ * B = c₂ * B0 + (1 - c₂ * B0) / 2 := by rw [e1, e2]
    linarith
  set T1 := (c₂ * |C| + 1) / (1 - c₂ * B) with hT1
  filter_upwards [hev, hrate.eventually_gt_atTop 0, hrate.eventually_ge_atTop T1,
    hrate.eventually_ge_atTop ((M / ρ) ^ 2)] with n h1 h2 h3 h4
  set rn := rate n
  set δ := M / √rn with hδ
  have hsq : 0 < √rn := Real.sqrt_pos.2 h2
  have hδpos : 0 < δ := div_pos hM hsq
  have hδm : δ ≤ ρ := by
    have : M / ρ ≤ √rn := Real.le_sqrt_of_sq_le h4
    rw [hδ, div_le_iff₀ hsq]
    rw [div_le_iff₀ hρ] at this
    linarith
  have hδ2 : π ^ 2 / δ ^ 2 = π ^ 2 * rn / M ^ 2 := by
    rw [hδ, div_pow, Real.sq_sqrt h2.le]; field_simp
  have hreg' := (hreg n).mono hδm
  have hI0 : 0 ≤ (1 + ε) * K * rn + C :=
    le_trans (integral_nonneg fun y => div_nonneg (sq_nonneg _) ((hreg n).nonneg _ _))
      (h1 0 ⟨by linarith, by linarith⟩)
  have hD : 0 < (1 + ε) * K * rn + C + π ^ 2 / δ ^ 2 := by positivity
  have hr : c₂ / rn < 1 / ((1 + ε) * K * rn + C + π ^ 2 / δ ^ 2) := by
    rw [div_lt_div_iff₀ h2 hD, one_mul, hδ2]
    have hT1' : (c₂ * |C| + 1) ≤ rn * (1 - c₂ * B) := by
      rwa [hT1, div_le_iff₀ (by linarith)] at h3
    have hCabs : c₂ * C ≤ c₂ * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) hc₂pos.le
    have : c₂ * ((1 + ε) * K * rn + C + π ^ 2 * rn / M ^ 2) = c₂ * B * rn + c₂ * C := by
      rw [hB]; field_simp; ring
    rw [this]
    nlinarith
  obtain ⟨x, hx, hlt⟩ := vanTrees_any hδpos hreg' (hT n) θ0 h1 hr
  refine ⟨x, hx, ?_⟩
  calc ENNReal.ofReal c ≤ ENNReal.ofReal c₂ := ENNReal.ofReal_le_ofReal hcc₂.le
    _ = ENNReal.ofReal rn * ENNReal.ofReal (c₂ / rn) := by
        rw [← ENNReal.ofReal_mul h2.le]; congr 1; field_simp
    _ < ENNReal.ofReal rn * riskE (μ n) (q n) (θhat n) θ0 x :=
        ENNReal.mul_lt_mul_right (by simpa using h2) ENNReal.ofReal_ne_top hlt

/-- **Local asymptotic minimax lower bound for arbitrary measurable estimators**:
`lim_M liminf_n rate_n · sup_{|x|≤M rate_n^{-1/2}} ∫⁻(θ̂_n - θ₀ - x)² q_{n,x} ≥ 1/K`, from the local information bound
`sup_{|x|≤M rate_n^{-1/2}} I_n(θ_x) ≤ (1+ε) K rate_n + C_{ε,M}`. -/
theorem minimax_any {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, SFinite (μ n)] {q q' : ∀ n, ℝ → X n → ℝ} {θhat : ∀ n, X n → ℝ}
    {θ0 ρ K : ℝ} {rate : ℕ → ℝ} (hρ : 0 < ρ) (hK : 0 < K) (hrate : Tendsto rate atTop atTop)
    (hreg : ∀ n, DensReg (μ n) (q n) (q' n) ρ) (hT : ∀ n, Measurable (θhat n))
    (hinfo : ∀ M > 0, ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Icc (-(M / √(rate n))) (M / √(rate n)),
      fisherInfo (μ n) (q n) (q' n) x ≤ (1 + ε) * K * rate n + C)
    {c : ℝ} (hc : c < 1 / K) :
    ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ x ∈ Icc (-(M / √(rate n))) (M / √(rate n)),
      ENNReal.ofReal c < ENNReal.ofReal (rate n) * riskE (μ n) (q n) (θhat n) θ0 x := by
  have hlim : Tendsto (fun M : ℝ => 1 / (K + π ^ 2 / M ^ 2)) atTop (𝓝 (1 / K)) := by
    have h0 : Tendsto (fun M : ℝ => π ^ 2 / M ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have := ((tendsto_const_nhds (x := K)).add h0).inv₀ (by simpa using hK.ne')
    simpa [one_div] using this
  filter_upwards [hlim.eventually (lt_mem_nhds hc), eventually_gt_atTop 0] with M hM1 hM0
  exact minimax_any_fixedM hρ hK hrate hreg hT hM0 (hinfo M hM0) hM1

/-- The uniform information bound of `minimax_lower_bound` (on a fixed neighbourhood `|x| ≤ ρ'_ε`) implies the
local one of `minimax_any` (on `|x| ≤ M rate_n^{-1/2}`), when `rate_n → ∞`. -/
theorem hinfo_local_of_uniform {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} {q q' : ∀ n, ℝ → X n → ℝ} {K : ℝ} {rate : ℕ → ℝ}
    (hrate : Tendsto rate atTop atTop)
    (hinfo : ∀ ε > 0, ∃ C : ℝ, ∃ ρ' > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc (-ρ') ρ',
      fisherInfo (μ n) (q n) (q' n) x ≤ (1 + ε) * K * rate n + C) :
    ∀ M > 0, ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Icc (-(M / √(rate n))) (M / √(rate n)),
      fisherInfo (μ n) (q n) (q' n) x ≤ (1 + ε) * K * rate n + C := by
  intro M hM ε hε
  obtain ⟨C, ρ', hρ', hev⟩ := hinfo ε hε
  refine ⟨C, ?_⟩
  filter_upwards [hev, hrate.eventually_gt_atTop 0, hrate.eventually_ge_atTop ((M / ρ') ^ 2)] with n h1 h2 h4
  intro x hx
  have hsq : 0 < √(rate n) := Real.sqrt_pos.2 h2
  have hδm : M / √(rate n) ≤ ρ' := by
    have : M / ρ' ≤ √(rate n) := Real.le_sqrt_of_sq_le h4
    rw [div_le_iff₀ hsq]
    rw [div_le_iff₀ hρ'] at this
    linarith
  exact h1 x ⟨by linarith [hx.1], hx.2.trans hδm⟩

end AsymptoticStats
