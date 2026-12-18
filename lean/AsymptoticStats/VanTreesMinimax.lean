import AsymptoticStats.VanTrees

/-!
# Local minimax lower bounds from the van Trees inequality

Along a one-parameter submodel `θ_x = θ₀ + x e_j`, `|x| ≤ δ_n`, with the prior `π_n(x) = δ_n⁻¹ cos²(πx/(2δ_n))` of
information `π²/δ_n²`, the van Trees inequality (Gill–Levit 1995, `AsymptoticStats.vanTrees`) gives
`sup_{|x|≤δ_n} E_{θ_x}(θ̂_n - θ₀ - x)² ≥ {sup_{|x|≤δ_n} I_n(θ_x) + π²/δ_n²}⁻¹`. With `δ_n = M rate_n^{-1/2}` and an
information bound `sup_x I_n(θ_x) ≤ (1+ε) K rate_n + C_ε`, `lim_M liminf_n rate_n · sup risk ≥ 1/K`.

The data of the `n`-th experiment are abstract: a measurable space `X n` with an s-finite dominating measure `μ n`,
the densities `q n x` of the submodel with `x`-derivatives `q' n x`, and an estimator `θhat n`; the Fisher
information of the submodel is `fisherInfo (μ n) (q n) (q' n) x`.

Main results:
* `SubmodelReg`: the regularity of the submodel on `[-ρ, ρ]` used by van Trees; `SubmodelReg.mono`.
* `vanTrees_submodel`: every `r < {Imax + π²/δ²}⁻¹` is exceeded by `E_{θ_x}(θ̂ - θ₀ - x)²` at some `|x| ≤ δ`.
* `minimax_lower_bound_fixedM`: `liminf_n rate_n · sup_{|x|≤M rate_n^{-1/2}} risk ≥ 1/(K + π²/M²)` for every
  `M > 0`, for any rate `rate_n → ∞`.
* `minimax_lower_bound`: `lim_M liminf_n rate_n · sup risk ≥ 1/K`.

`liminf ≥ L` is stated as `∀ c < L, ∀ᶠ n, ∃ x, |x| ≤ δ_n ∧ c < rate_n · risk_n(x)`, and `lim_M ... ≥ L` as
`∀ c < L, ∀ᶠ M, ∀ᶠ n, ...`. Split from the MLE-jets file `MLEJets.VanTreesUses` (December 2026); all class 1.
-/

namespace AsymptoticStats

open MeasureTheory Set Filter Topology Real

/-- Regularity of the one-parameter submodel `x ↦ θ₀ + x e_j` on `[-ρ, ρ]`, as used by the van Trees
inequality: densities `q x ≥ 0` w.r.t. `μ`, differentiable in `x` with derivative `q' x`, of mass one, with
mean-zero score (`∫ q' = 0`, differentiation under the integral), a measurable estimator `θhat` of `θ_j`, and
integrability on `[-ρ, ρ] × X` of the risk `(θhat - θ_{0j} - x)² q`, the information `q'²/q`, `q` and `q'`. -/
structure SubmodelReg {X : Type*} [MeasurableSpace X] (μ : Measure X) (q q' : ℝ → X → ℝ)
    (θhat : X → ℝ) (θ0 ρ : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ q x y
  deriv : ∀ y, ∀ x ∈ Icc (-ρ) ρ, HasDerivAt (fun t => q t y) (q' x y) x
  mass : ∀ x ∈ Icc (-ρ) ρ, ∫ y, q x y ∂μ = 1
  score_mean : ∀ x ∈ Icc (-ρ) ρ, ∫ y, q' x y ∂μ = 0
  meas : Measurable θhat
  int_risk : Integrable (fun z : ℝ × X => (θhat z.2 - θ0 - z.1) ^ 2 * q z.1 z.2)
    ((volume.restrict (Ioc (-ρ) ρ)).prod μ)
  int_info : Integrable (fun z : ℝ × X => q' z.1 z.2 ^ 2 / q z.1 z.2)
    ((volume.restrict (Ioc (-ρ) ρ)).prod μ)
  int_dens : Integrable (fun z : ℝ × X => q z.1 z.2) ((volume.restrict (Ioc (-ρ) ρ)).prod μ)
  int_score : Integrable (fun z : ℝ × X => q' z.1 z.2) ((volume.restrict (Ioc (-ρ) ρ)).prod μ)

/-- `SubmodelReg` on `[-ρ, ρ]` gives it on every `[-δ, δ]`, `δ ≤ ρ`. -/
theorem SubmodelReg.mono {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {q q' : ℝ → X → ℝ} {θhat : X → ℝ} {θ0 ρ δ : ℝ} (h : SubmodelReg μ q q' θhat θ0 ρ) (hδρ : δ ≤ ρ) :
    SubmodelReg μ q q' θhat θ0 δ := by
  have hI : Icc (-δ) δ ⊆ Icc (-ρ) ρ := Icc_subset_Icc (by linarith) hδρ
  have hI' : Ioc (-δ) δ ⊆ Ioc (-ρ) ρ := Ioc_subset_Ioc (by linarith) hδρ
  exact ⟨h.nonneg, fun y x hx => h.deriv y x (hI hx), fun x hx => h.mass x (hI hx),
    fun x hx => h.score_mean x (hI hx), h.meas,
    AsymptoticStats.Integrable.restrict_prod_mono h.int_risk hI',
    AsymptoticStats.Integrable.restrict_prod_mono h.int_info hI',
    AsymptoticStats.Integrable.restrict_prod_mono h.int_dens hI',
    AsymptoticStats.Integrable.restrict_prod_mono h.int_score hI'⟩

/-- **The van Trees step of `gd-cor:minimax`** (displayed inequality of its proof), with the prior
`δ⁻¹ cos²(πx/(2δ))` on `[-δ, δ]` (information `π²/δ²`): if `Imax` bounds the submodel Fisher information
`e_jᵀ I(θ_x) e_j` for `|x| ≤ δ`, then `sup_{|x|≤δ} E_{θ_x}(θ̂ - θ_{0j} - x)² ≥ {Imax + π²/δ²}⁻¹`: every `r`
below the bound is exceeded at some `x ∈ [-δ, δ]`. -/
theorem vanTrees_submodel {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {q q' : ℝ → X → ℝ} {θhat : X → ℝ} {θ0 δ : ℝ} (hδ : 0 < δ) (h : SubmodelReg μ q q' θhat θ0 δ)
    {Imax : ℝ} (hIb : ∀ x ∈ Icc (-δ) δ, fisherInfo μ q q' x ≤ Imax)
    {r : ℝ} (hr : r < 1 / (Imax + π ^ 2 / δ ^ 2)) :
    ∃ x ∈ Icc (-δ) δ, r < ∫ y, (θhat y - θ0 - x) ^ 2 * q x y ∂μ := by
  have e1 : (0 : ℝ) - δ = -δ := by ring
  have e2 : (0 : ℝ) + δ = δ := by ring
  have := exists_sqRisk_gt_of_vanTrees_cosSq (c := 0) (T := fun y => θhat y - θ0) hδ h.nonneg
    (by rw [e1, e2]; exact h.deriv) (by rw [e1, e2]; exact h.mass)
    (by rw [e1, e2]; exact h.score_mean) (h.meas.sub_const θ0) (by rw [e1, e2]; exact h.int_risk)
    (by rw [e1, e2]; exact h.int_info) (by rw [e1, e2]; exact h.int_dens)
    (by rw [e1, e2]; exact h.int_score) (by rw [e1, e2]; exact hIb) hr
  rw [e1, e2] at this
  exact this

/-- **Local asymptotic minimax lower bound, fixed `M`** (`gd-cor:minimax`, before `M → ∞`): with
`δ_n = M rate_n^{-1/2}`, `rate_n → ∞`, and the information bound
`sup_{|x|≤ρ'} e_jᵀ I_n(θ_x) e_j ≤ (1+ε) K rate_n + C_ε` (for every `ε > 0`, some `C_ε`, `ρ'_ε > 0`, large `n`),
`liminf_n rate_n · sup_{|x|≤δ_n} E_{θ_x}(θ̂_n - θ_{0j} - x)² ≥ 1/(K + π²/M²)`. -/
theorem minimax_lower_bound_fixedM {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, SFinite (μ n)] {q q' : ∀ n, ℝ → X n → ℝ} {θhat : ∀ n, X n → ℝ}
    {θ0 ρ K : ℝ} {rate : ℕ → ℝ} (hρ : 0 < ρ) (hK : 0 < K) (hrate : Tendsto rate atTop atTop)
    (hreg : ∀ n, SubmodelReg (μ n) (q n) (q' n) (θhat n) θ0 ρ)
    (hinfo : ∀ ε > 0, ∃ C : ℝ, ∃ ρ' > 0, ∀ᶠ n in atTop,
      ∀ x ∈ Icc (-ρ') ρ', fisherInfo (μ n) (q n) (q' n) x ≤ (1 + ε) * K * rate n + C)
    {M : ℝ} (hM : 0 < M) {c : ℝ} (hc : c < 1 / (K + π ^ 2 / M ^ 2)) :
    ∀ᶠ n in atTop, ∃ x ∈ Icc (-(M / √(rate n))) (M / √(rate n)),
      c < rate n * ∫ y, (θhat n y - θ0 - x) ^ 2 * q n x y ∂(μ n) := by
  set B0 := K + π ^ 2 / M ^ 2 with hB0
  have hB0pos : 0 < B0 := by positivity
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_between (max_lt hc (by positivity : (0:ℝ) < 1 / B0))
  have hc₂pos : 0 < c₂ := (le_max_right _ _).trans_lt hc₂
  have hcc₂ : c < c₂ := (le_max_left _ _).trans_lt hc₂
  have hc₂B0 : c₂ * B0 < 1 := by rwa [lt_div_iff₀ hB0pos] at hc₂'
  set ε := (1 - c₂ * B0) / (2 * c₂ * K) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨C, ρ', hρ', hev⟩ := hinfo ε hεpos
  set B := (1 + ε) * K + π ^ 2 / M ^ 2 with hB
  have hc₂B : c₂ * B < 1 := by
    have e1 : c₂ * B = c₂ * B0 + c₂ * ε * K := by rw [hB, hB0]; ring
    have e2 : c₂ * ε * K = (1 - c₂ * B0) / 2 := by
      rw [hε]; field_simp
    have : c₂ * B = c₂ * B0 + (1 - c₂ * B0) / 2 := by rw [e1, e2]
    linarith
  set m := min ρ ρ' with hm
  have hmpos : 0 < m := lt_min hρ hρ'
  set T1 := (c₂ * |C| + 1) / (1 - c₂ * B) with hT1
  filter_upwards [hev, hrate.eventually_gt_atTop 0, hrate.eventually_ge_atTop T1,
    hrate.eventually_ge_atTop ((M / m) ^ 2)] with n h1 h2 h3 h4
  set rn := rate n
  set δ := M / √rn with hδ
  have hsq : 0 < √rn := Real.sqrt_pos.2 h2
  have hδpos : 0 < δ := div_pos hM hsq
  have hδm : δ ≤ m := by
    have : M / m ≤ √rn := Real.le_sqrt_of_sq_le h4
    rw [hδ, div_le_iff₀ hsq]
    rw [div_le_iff₀ hmpos] at this
    linarith
  have hδ2 : π ^ 2 / δ ^ 2 = π ^ 2 * rn / M ^ 2 := by
    rw [hδ, div_pow, Real.sq_sqrt h2.le]; field_simp
  have hreg' := (hreg n).mono (hδm.trans (min_le_left _ _))
  have hIb : ∀ x ∈ Icc (-δ) δ, fisherInfo (μ n) (q n) (q' n) x ≤ (1 + ε) * K * rn + C := by
    intro x hx
    exact h1 x (Icc_subset_Icc (by linarith [min_le_right ρ ρ']) (hδm.trans (min_le_right _ _)) hx)
  have hI0 : 0 ≤ (1 + ε) * K * rn + C :=
    le_trans (integral_nonneg fun y => div_nonneg (sq_nonneg _) ((hreg n).nonneg _ _))
      (hIb 0 ⟨by linarith, by linarith⟩)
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
  obtain ⟨x, hx, hlt⟩ := vanTrees_submodel hδpos hreg' hIb hr
  refine ⟨x, hx, ?_⟩
  rw [div_lt_iff₀ h2] at hlt
  linarith

/-- **Local asymptotic minimax lower bound** (`gd-cor:minimax`, abstract rate):
`lim_{M→∞} liminf_n rate_n · sup_{|x|≤M rate_n^{-1/2}} E_{θ_x}(θ̂_n - θ_{0j} - x)² ≥ 1/K`. -/
theorem minimax_lower_bound {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, SFinite (μ n)] {q q' : ∀ n, ℝ → X n → ℝ} {θhat : ∀ n, X n → ℝ}
    {θ0 ρ K : ℝ} {rate : ℕ → ℝ} (hρ : 0 < ρ) (hK : 0 < K) (hrate : Tendsto rate atTop atTop)
    (hreg : ∀ n, SubmodelReg (μ n) (q n) (q' n) (θhat n) θ0 ρ)
    (hinfo : ∀ ε > 0, ∃ C : ℝ, ∃ ρ' > 0, ∀ᶠ n in atTop,
      ∀ x ∈ Icc (-ρ') ρ', fisherInfo (μ n) (q n) (q' n) x ≤ (1 + ε) * K * rate n + C)
    {c : ℝ} (hc : c < 1 / K) :
    ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ x ∈ Icc (-(M / √(rate n))) (M / √(rate n)),
      c < rate n * ∫ y, (θhat n y - θ0 - x) ^ 2 * q n x y ∂(μ n) := by
  have hlim : Tendsto (fun M : ℝ => 1 / (K + π ^ 2 / M ^ 2)) atTop (𝓝 (1 / K)) := by
    have h0 : Tendsto (fun M : ℝ => π ^ 2 / M ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have := ((tendsto_const_nhds (x := K)).add h0).inv₀ (by simpa using hK.ne')
    simpa [one_div] using this
  filter_upwards [hlim.eventually (lt_mem_nhds hc), eventually_gt_atTop 0] with M hM1 hM0
  exact minimax_lower_bound_fixedM hρ hK hrate hreg hinfo hM0 hM1

end AsymptoticStats
