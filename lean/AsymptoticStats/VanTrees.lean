import Mathlib

/-!
# The van Trees inequality (Bayesian Cramér–Rao bound)

Gill & Levit (1995). One-dimensional parameter `θ ∈ [a, b]`, data `x ∈ X` with a σ-finite (s-finite)
dominating measure `μ`, densities `p θ x` with `θ`-derivative `p' θ x`, a prior density `lam` on `[a, b]`
with derivative `lam'`, vanishing at `a` and `b`, a functional `ψ` with derivative `ψ'` and an estimator `T`.

Main results:
* `AsymptoticStats.sq_integral_le_of_abs_le_sqrt_mul_sqrt`: Cauchy–Schwarz in the form used below.
* `AsymptoticStats.vanTrees`: `(∫ψ'λ)² ≤ (∫ E_θ(T-ψ(θ))² λ(θ) dθ) · (∫ I(θ)λ(θ) dθ + J(λ))`,
  with `I(θ) = ∫ p'²/p dμ` (`fisherInfo`) and `J(λ) = ∫ λ'²/λ` (`priorInfo`), under explicit integrability
  (domination) hypotheses on the product measure `(volume|[a,b]) ⊗ μ`.
* `AsymptoticStats.vanTrees_div`: the same in the quotient form `∫ E(T-ψ)²λ ≥ (∫ψ'λ)²/(∫Iλ + J)`.
* `AsymptoticStats.vanTrees_integrable_of_bounded`: for a prior with bounded measurable `λ, λ', λ'²/λ` and
  bounded `ψ'`, the six domination hypotheses reduce to integrability of `(T-ψ)²p`, `p'²/p`, `p`, `p'`.
* `AsymptoticStats.vanTrees_sup`: the minimax form `(∫ψ'λ)² ≤ R (Imax + J(λ))` when `R` bounds the risk and
  `Imax` the Fisher information on `[a, b]` and `∫λ = 1`.
* `AsymptoticStats.cosSqPrior`: the prior `δ⁻¹ cos²(π(t-c)/(2δ))` on `[c-δ, c+δ]`, with total mass `1`
  (`integral_cosSqPrior`) and information `J = π²/δ²` (`priorInfo_cosSqPrior`).
* `AsymptoticStats.vanTrees_cosSq`, `AsymptoticStats.exists_sqRisk_gt_of_vanTrees_cosSq`: the bound for
  `ψ(θ) = θ` and the `cos²` prior, `sup_{|θ-c|≤δ} E_θ(T-θ)² ≥ 1/(sup_{|θ-c|≤δ} I(θ) + π²/δ²)`.

Only the one-dimensional form is given: the paper applies van Trees along one-parameter submodels
`θ₀ + x e_j`, so the multivariate form is not needed.

Conventions: Lean's `x / 0 = 0`, so `p'²/p` and `λ'²/λ` vanish where the denominator does; since
`p, λ ≥ 0` are differentiable, their derivatives vanish there too, so no information is lost.
-/

open MeasureTheory Set Filter Topology

namespace AsymptoticStats

/-- **Cauchy–Schwarz** through AM–GM: if `|h| ≤ √A √B` a.e. with `A, B ≥ 0` integrable and `h` integrable,
then `(∫ h)² ≤ (∫ A)(∫ B)`. -/
theorem sq_integral_le_of_abs_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {h A B : Ω → ℝ} (hh : Integrable h ν) (hA : Integrable A ν) (hB : Integrable B ν)
    (hA0 : ∀ᵐ z ∂ν, 0 ≤ A z) (hB0 : ∀ᵐ z ∂ν, 0 ≤ B z)
    (hle : ∀ᵐ z ∂ν, |h z| ≤ Real.sqrt (A z) * Real.sqrt (B z)) :
    (∫ z, h z ∂ν) ^ 2 ≤ (∫ z, A z ∂ν) * ∫ z, B z ∂ν := by
  set α := ∫ z, A z ∂ν
  set β := ∫ z, B z ∂ν
  set H := |∫ z, h z ∂ν|
  have hα : 0 ≤ α := integral_nonneg_of_ae hA0
  have hβ : 0 ≤ β := integral_nonneg_of_ae hB0
  have hH : 0 ≤ H := abs_nonneg _
  -- AM–GM bound for every `c > 0`
  have key : ∀ c : ℝ, 0 < c → H ≤ (c * α + β / c) / 2 := by
    intro c hc
    have h1 : H ≤ ∫ z, |h z| ∂ν := abs_integral_le_integral_abs
    have h2 : ∫ z, |h z| ∂ν ≤ ∫ z, (c * A z + B z / c) / 2 ∂ν := by
      apply integral_mono_ae hh.abs
      · exact ((hA.const_mul c).add (hB.div_const c)).div_const 2
      filter_upwards [hle, hA0, hB0] with z hz hAz hBz
      refine hz.trans ?_
      have hsa := Real.sq_sqrt hAz
      have hsb := Real.sq_sqrt hBz
      set u := Real.sqrt (A z)
      set v := Real.sqrt (B z)
      have e : (c * u ^ 2 + v ^ 2 / c) / 2 - u * v = (c * u - v) ^ 2 / (2 * c) := by
        field_simp; ring
      have : 0 ≤ (c * u - v) ^ 2 / (2 * c) := by positivity
      rw [hsa, hsb] at e
      linarith
    have h3 : ∫ z, (c * A z + B z / c) / 2 ∂ν = (c * α + β / c) / 2 := by
      rw [MeasureTheory.integral_div, integral_add (hA.const_mul c) (hB.div_const c),
        integral_const_mul, MeasureTheory.integral_div]
    linarith
  have hsq : H ^ 2 = (∫ z, h z ∂ν) ^ 2 := sq_abs _
  rw [← hsq]
  rcases hα.eq_or_lt with hα0 | hαpos
  · -- `α = 0`: then `H = 0`
    have : H ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have := key ((β + 1) / H) (by positivity)
      rw [← hα0, mul_zero, zero_add, div_div_eq_mul_div] at this
      have h' : β * H / (β + 1) / 2 < H := by
        rw [div_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    have : H = 0 := le_antisymm this hH
    rw [this, ← hα0]; simp
  rcases hβ.eq_or_lt with hβ0 | hβpos
  · have : H ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have := key (H / (α + 1)) (by positivity)
      rw [← hβ0, zero_div, add_zero] at this
      have h' : H / (α + 1) * α / 2 < H := by
        rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    have : H = 0 := le_antisymm this hH
    rw [this, ← hβ0]; simp
  · have hc : 0 < Real.sqrt β / Real.sqrt α := by positivity
    have := key _ hc
    have hsa := Real.sq_sqrt hα
    have hsb := Real.sq_sqrt hβ
    have hsa' : 0 < Real.sqrt α := Real.sqrt_pos.2 hαpos
    have hsb' : 0 < Real.sqrt β := Real.sqrt_pos.2 hβpos
    have e0 : ∀ s t : ℝ, 0 < s → 0 < t → (t / s * s ^ 2 + t ^ 2 / (t / s)) / 2 = s * t := by
      intro s t hs ht; field_simp; ring
    have e := e0 _ _ hsa' hsb'
    rw [hsa, hsb] at e
    rw [e] at this
    calc H ^ 2 ≤ (Real.sqrt α * Real.sqrt β) ^ 2 := pow_le_pow_left₀ hH this 2
      _ = α * β := by rw [mul_pow, hsa, hsb]

/-! ### Definitions -/

/-- Fisher information `I(θ) = ∫ p'(θ,x)² / p(θ,x) dμ(x)` of the family of densities `p` with
`θ`-derivative `p'` (with `x / 0 = 0`). -/
noncomputable def fisherInfo {X : Type*} [MeasurableSpace X] (μ : Measure X) (p p' : ℝ → X → ℝ)
    (θ : ℝ) : ℝ :=
  ∫ x, p' θ x ^ 2 / p θ x ∂μ

/-- Fisher information of a prior density `lam` with derivative `lam'` on `[a, b]`:
`J(λ) = ∫_a^b λ'(θ)² / λ(θ) dθ` (with `x / 0 = 0`). -/
noncomputable def priorInfo (lam lam' : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ θ in a..b, lam' θ ^ 2 / lam θ

/-- Quadratic risk `E_θ (T - ψ(θ))² = ∫ (T x - ψ θ)² p(θ,x) dμ(x)` of the estimator `T` of `ψ(θ)`. -/
noncomputable def sqRisk {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ → X → ℝ) (T : X → ℝ)
    (ψ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ x, (T x - ψ θ) ^ 2 * p θ x ∂μ

/-! ### Auxiliary lemmas -/

/-- A nonnegative function differentiable at a zero has derivative `0` there (a minimum). -/
theorem hasDerivAt_eq_zero_of_nonneg {f : ℝ → ℝ} {f' θ : ℝ} (h0 : ∀ t, 0 ≤ f t)
    (hf : HasDerivAt f f' θ) (hz : f θ = 0) : f' = 0 :=
  IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun t => hz ▸ h0 t) hf

/-- On `(volume|s) ⊗ μ`, almost every point has first coordinate in `s`. -/
theorem ae_fst_mem_restrict_prod {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∀ᵐ z ∂((volume.restrict s).prod μ), z.1 ∈ s := by
  rw [ae_iff]
  have : {z : ℝ × X | ¬ z.1 ∈ s} = sᶜ ×ˢ univ := by ext z; simp
  rw [this, Measure.prod_prod, Measure.restrict_apply hs.compl, compl_inter_self, measure_empty,
    zero_mul]

/-- Pointwise algebra behind van Trees: with `G = p'²/p·λ + 2p'λ' + p·λ'²/λ` (the joint Fisher
information integrand, equal to `(∂(pλ))²/(pλ)`), `G ≥ 0` and `|r ∂(pλ)| ≤ √(r²pλ) √G`, provided
`p, λ ≥ 0` and the derivatives vanish where the functions do. -/
theorem vanTrees_pointwise {r p p' l l' : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l) (hp' : p = 0 → p' = 0)
    (hl' : l = 0 → l' = 0) :
    0 ≤ p' ^ 2 / p * l + 2 * (p' * l') + p * (l' ^ 2 / l) ∧
    |r * (p' * l + p * l')| ≤
      Real.sqrt (r ^ 2 * (p * l)) * Real.sqrt (p' ^ 2 / p * l + 2 * (p' * l') + p * (l' ^ 2 / l)) := by
  rcases hp.eq_or_lt with h | h
  · have := hp' h.symm; subst this; rw [← h]; simp
  rcases hl.eq_or_lt with h' | h'
  · have := hl' h'.symm; subst this; rw [← h']; simp
  have hG : p' ^ 2 / p * l + 2 * (p' * l') + p * (l' ^ 2 / l) = (p' * l + p * l') ^ 2 / (p * l) := by
    field_simp; ring
  rw [hG]
  refine ⟨by positivity, le_of_eq ?_⟩
  rw [← Real.sqrt_mul (by positivity)]
  have : r ^ 2 * (p * l) * ((p' * l + p * l') ^ 2 / (p * l)) = (r * (p' * l + p * l')) ^ 2 := by
    field_simp
  rw [this, Real.sqrt_sq_eq_abs]

/-! ### The van Trees inequality -/

/-- **van Trees inequality** (Gill–Levit 1995), one-dimensional parameter on `[a, b]`.

Data: densities `p θ x ≥ 0` w.r.t. an s-finite `μ`, with `θ`-derivatives `p' θ x` (at every `θ ∈ [a,b]`,
for every `x`); a prior density `lam ≥ 0` with derivative `lam'` on `[a,b]` and `lam a = lam b = 0`;
a differentiable functional `ψ` with derivative `ψ'`; an estimator `T`. Regularity: `∫ p θ dμ = 1` and
`∫ p' θ dμ = 0` for `θ ∈ [a,b]` (differentiation under the integral sign), and the six integrands
below are integrable on `(volume|(a,b]) ⊗ μ` (domination for Fubini). Then
`(∫ψ'λ)² ≤ (∫ E_θ(T-ψ(θ))² λ(θ) dθ) · (∫ I(θ)λ(θ) dθ + J(λ))`. -/
theorem vanTrees {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {a b : ℝ} (hab : a ≤ b)
    {p p' : ℝ → X → ℝ} {lam lam' ψ ψ' : ℝ → ℝ} {T : X → ℝ}
    (hp0 : ∀ θ x, 0 ≤ p θ x) (hlam0 : ∀ θ, 0 ≤ lam θ)
    (hp : ∀ x, ∀ θ ∈ Icc a b, HasDerivAt (fun t => p t x) (p' θ x) θ)
    (hlam : ∀ θ ∈ Icc a b, HasDerivAt lam (lam' θ) θ)
    (hψ : ∀ θ ∈ Icc a b, HasDerivAt ψ (ψ' θ) θ)
    (hlam_a : lam a = 0) (hlam_b : lam b = 0)
    (hp_one : ∀ θ ∈ Icc a b, ∫ x, p θ x ∂μ = 1)
    (hp'_zero : ∀ θ ∈ Icc a b, ∫ x, p' θ x ∂μ = 0)
    (hint_risk : Integrable (fun z : ℝ × X => (T z.2 - ψ z.1) ^ 2 * (p z.1 z.2 * lam z.1))
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_cross : Integrable
      (fun z : ℝ × X => (T z.2 - ψ z.1) * (p' z.1 z.2 * lam z.1 + p z.1 z.2 * lam' z.1))
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_ψ' : Integrable (fun z : ℝ × X => ψ' z.1 * (p z.1 z.2 * lam z.1))
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_I : Integrable (fun z : ℝ × X => p' z.1 z.2 ^ 2 / p z.1 z.2 * lam z.1)
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_mix : Integrable (fun z : ℝ × X => p' z.1 z.2 * lam' z.1)
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_J : Integrable (fun z : ℝ × X => p z.1 z.2 * (lam' z.1 ^ 2 / lam z.1))
      ((volume.restrict (Ioc a b)).prod μ)) :
    (∫ θ in a..b, ψ' θ * lam θ) ^ 2 ≤
      (∫ θ in a..b, sqRisk μ p T ψ θ * lam θ) *
        ((∫ θ in a..b, fisherInfo μ p p' θ * lam θ) + priorInfo lam lam' a b) := by
  set ν := (volume.restrict (Ioc a b)).prod μ with hν
  -- Step 1: integration by parts in `θ`, for each `x`
  have hS1 : ∫ z, (T z.2 - ψ z.1) * (p' z.1 z.2 * lam z.1 + p z.1 z.2 * lam' z.1) ∂ν
      = ∫ z, ψ' z.1 * (p z.1 z.2 * lam z.1) ∂ν := by
    rw [integral_prod_symm _ hint_cross, integral_prod_symm _ hint_ψ']
    refine integral_congr_ae ?_
    filter_upwards [hint_cross.prod_left_ae, hint_ψ'.prod_left_ae] with x h1 h2
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ => (T x - ψ θ) * (p θ x * lam θ))
      (f' := fun θ => (T x - ψ θ) * (p' θ x * lam θ + p θ x * lam' θ) - ψ' θ * (p θ x * lam θ))
      (a := a) (b := b) ?_ ?_
    · have hi1 : IntervalIntegrable
          (fun θ => (T x - ψ θ) * (p' θ x * lam θ + p θ x * lam' θ)) volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h1
      have hi2 : IntervalIntegrable (fun θ => ψ' θ * (p θ x * lam θ)) volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h2
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_of_le hab] at hFTC
      simp only [hlam_a, hlam_b, mul_zero, sub_zero] at hFTC
      exact sub_eq_zero.1 hFTC
    · intro θ hθ
      rw [uIcc_of_le hab] at hθ
      exact (((hasDerivAt_const θ (T x)).sub (hψ θ hθ)).mul
        ((hp x θ hθ).mul (hlam θ hθ))).congr_deriv
        (by simp only [Pi.mul_apply, Pi.sub_apply]; ring)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (h1.sub h2)
  -- Step 2: integrate out `x`
  have hS2 : ∫ z, ψ' z.1 * (p z.1 z.2 * lam z.1) ∂ν = ∫ θ in a..b, ψ' θ * lam θ := by
    rw [integral_prod _ hint_ψ', intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc (fun θ hθ => ?_)
    have : (fun x => ψ' θ * (p θ x * lam θ)) = fun x => (ψ' θ * lam θ) * p θ x := by
      ext; ring
    simp only [this, integral_const_mul, hp_one θ (Ioc_subset_Icc_self hθ), mul_one]
  -- Step 3: Cauchy–Schwarz on the product
  have hG : Integrable (fun z : ℝ × X => p' z.1 z.2 ^ 2 / p z.1 z.2 * lam z.1
      + 2 * (p' z.1 z.2 * lam' z.1) + p z.1 z.2 * (lam' z.1 ^ 2 / lam z.1)) ν :=
    (hint_I.add (hint_mix.const_mul 2)).add hint_J
  have hpt : ∀ᵐ z ∂ν, 0 ≤ p' z.1 z.2 ^ 2 / p z.1 z.2 * lam z.1
      + 2 * (p' z.1 z.2 * lam' z.1) + p z.1 z.2 * (lam' z.1 ^ 2 / lam z.1) ∧
      |(T z.2 - ψ z.1) * (p' z.1 z.2 * lam z.1 + p z.1 z.2 * lam' z.1)| ≤
      Real.sqrt ((T z.2 - ψ z.1) ^ 2 * (p z.1 z.2 * lam z.1)) *
      Real.sqrt (p' z.1 z.2 ^ 2 / p z.1 z.2 * lam z.1
        + 2 * (p' z.1 z.2 * lam' z.1) + p z.1 z.2 * (lam' z.1 ^ 2 / lam z.1)) := by
    filter_upwards [ae_fst_mem_restrict_prod μ (measurableSet_Ioc (a := a) (b := b))] with z hz
    have hz' := Ioc_subset_Icc_self hz
    exact vanTrees_pointwise (hp0 _ _) (hlam0 _)
      (fun h => hasDerivAt_eq_zero_of_nonneg (fun t => hp0 t z.2) (hp z.2 z.1 hz') h)
      (fun h => hasDerivAt_eq_zero_of_nonneg hlam0 (hlam z.1 hz') h)
  have hCS := sq_integral_le_of_abs_le_sqrt_mul_sqrt hint_cross hint_risk hG
    (Eventually.of_forall fun z =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (hp0 _ _) (hlam0 _))) (hpt.mono fun z h => h.1) (hpt.mono fun z h => h.2)
  rw [hS1, hS2] at hCS
  refine hCS.trans_eq ?_
  -- Step 4: identify the two factors
  congr 1
  · rw [integral_prod _ hint_risk, intervalIntegral.integral_of_le hab]
    congr 1; ext θ
    unfold sqRisk
    rw [← integral_mul_const]
    congr 1; ext x; ring
  · have e1 := integral_add (hint_I.add (hint_mix.const_mul 2)) hint_J
    have e2 := integral_add hint_I (hint_mix.const_mul 2)
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2, integral_const_mul]
    have hmix : ∫ z, p' z.1 z.2 * lam' z.1 ∂ν = 0 := by
      rw [integral_prod _ hint_mix]
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℝ)) (fun θ hθ => ?_)]
      · simp
      simp only [integral_mul_const, hp'_zero θ (Ioc_subset_Icc_self hθ), zero_mul]
    rw [hmix, mul_zero, add_zero]
    congr 1
    · rw [integral_prod _ hint_I, intervalIntegral.integral_of_le hab]
      congr 1; ext θ
      unfold fisherInfo
      exact integral_mul_const (lam θ) (fun x => p' θ x ^ 2 / p θ x)
    · rw [integral_prod _ hint_J, priorInfo, intervalIntegral.integral_of_le hab]
      refine setIntegral_congr_fun measurableSet_Ioc (fun θ hθ => ?_)
      simp only [integral_mul_const, hp_one θ (Ioc_subset_Icc_self hθ), one_mul]

/-- **van Trees inequality**, quotient form: `∫ E_θ(T-ψ(θ))² λ(θ)dθ ≥ (∫ψ'λ)² / (∫Iλ + J(λ))`
(same hypotheses as `vanTrees`, plus a positive denominator). -/
theorem vanTrees_div {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {a b : ℝ}
    (hab : a ≤ b) {p p' : ℝ → X → ℝ} {lam lam' ψ ψ' : ℝ → ℝ} {T : X → ℝ}
    (hp0 : ∀ θ x, 0 ≤ p θ x) (hlam0 : ∀ θ, 0 ≤ lam θ)
    (hp : ∀ x, ∀ θ ∈ Icc a b, HasDerivAt (fun t => p t x) (p' θ x) θ)
    (hlam : ∀ θ ∈ Icc a b, HasDerivAt lam (lam' θ) θ)
    (hψ : ∀ θ ∈ Icc a b, HasDerivAt ψ (ψ' θ) θ)
    (hlam_a : lam a = 0) (hlam_b : lam b = 0)
    (hp_one : ∀ θ ∈ Icc a b, ∫ x, p θ x ∂μ = 1)
    (hp'_zero : ∀ θ ∈ Icc a b, ∫ x, p' θ x ∂μ = 0)
    (hint_risk : Integrable (fun z : ℝ × X => (T z.2 - ψ z.1) ^ 2 * (p z.1 z.2 * lam z.1))
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_cross : Integrable
      (fun z : ℝ × X => (T z.2 - ψ z.1) * (p' z.1 z.2 * lam z.1 + p z.1 z.2 * lam' z.1))
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_ψ' : Integrable (fun z : ℝ × X => ψ' z.1 * (p z.1 z.2 * lam z.1))
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_I : Integrable (fun z : ℝ × X => p' z.1 z.2 ^ 2 / p z.1 z.2 * lam z.1)
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_mix : Integrable (fun z : ℝ × X => p' z.1 z.2 * lam' z.1)
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_J : Integrable (fun z : ℝ × X => p z.1 z.2 * (lam' z.1 ^ 2 / lam z.1))
      ((volume.restrict (Ioc a b)).prod μ))
    (hpos : 0 < (∫ θ in a..b, fisherInfo μ p p' θ * lam θ) + priorInfo lam lam' a b) :
    (∫ θ in a..b, ψ' θ * lam θ) ^ 2 /
        ((∫ θ in a..b, fisherInfo μ p p' θ * lam θ) + priorInfo lam lam' a b) ≤
      ∫ θ in a..b, sqRisk μ p T ψ θ * lam θ := by
  rw [div_le_iff₀ hpos]
  exact vanTrees hab hp0 hlam0 hp hlam hψ hlam_a hlam_b hp_one hp'_zero hint_risk hint_cross hint_ψ'
    hint_I hint_mix hint_J

/-! ### Bounded priors: integrability from four natural conditions -/

/-- `|r p'| ≤ r² p + p'²/p` for `p > 0` (AM–GM), used to dominate the cross term. -/
theorem abs_mul_le_sq_mul_add_sq_div {r p p' : ℝ} (hp : 0 < p) :
    |r * p'| ≤ r ^ 2 * p + p' ^ 2 / p := by
  have e : r ^ 2 * p + p' ^ 2 / p - 2 * |r * p'| = (|r| * p - |p'|) ^ 2 / p := by
    rw [abs_mul, ← sq_abs r, ← sq_abs p']; field_simp; ring
  have h1 : 0 ≤ (|r| * p - |p'|) ^ 2 / p := by positivity
  have h2 : 0 ≤ |r * p'| := abs_nonneg _
  linarith

/-- Restricting the `θ`-interval preserves integrability on `(volume|s) ⊗ μ`. -/
theorem Integrable.restrict_prod_mono {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : ℝ × X → ℝ} {s t : Set ℝ} (hf : Integrable f ((volume.restrict s).prod μ)) (hts : t ⊆ s) :
    Integrable f ((volume.restrict t).prod μ) := by
  have e : ∀ u : Set ℝ, (volume.restrict u).prod μ = (volume.prod μ).restrict (u ×ˢ univ) :=
    fun u => by rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e] at hf ⊢
  exact hf.mono_measure (Measure.restrict_mono (prod_mono hts subset_rfl) le_rfl)

/-- The six integrability (domination) hypotheses of `vanTrees` follow, for a prior with bounded
measurable `λ, λ', λ'²/λ`, a bounded measurable `ψ'`, a measurable estimator `T` and measurable `ψ`, from
the integrability on `(volume|(a,b]) ⊗ μ` of `(T-ψ)²p` (risk), `p'²/p` (Fisher information), `p` and `p'`. -/
theorem vanTrees_integrable_of_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {a b : ℝ} {p p' : ℝ → X → ℝ} {lam lam' ψ ψ' : ℝ → ℝ} {T : X → ℝ} {C Cψ : ℝ}
    (hp0 : ∀ θ x, 0 ≤ p θ x)
    (hp : ∀ x, ∀ θ ∈ Icc a b, HasDerivAt (fun t => p t x) (p' θ x) θ)
    (hT : Measurable T) (hψm : Measurable ψ) (hψ'm : Measurable ψ') (hψ'b : ∀ θ, |ψ' θ| ≤ Cψ)
    (hlam_m : Measurable lam) (hlam'_m : Measurable lam')
    (hlam_b : ∀ θ, |lam θ| ≤ C) (hlam'_b : ∀ θ, |lam' θ| ≤ C)
    (hJ_b : ∀ θ, |lam' θ ^ 2 / lam θ| ≤ C)
    (hR : Integrable (fun z : ℝ × X => (T z.2 - ψ z.1) ^ 2 * p z.1 z.2)
      ((volume.restrict (Ioc a b)).prod μ))
    (hI : Integrable (fun z : ℝ × X => p' z.1 z.2 ^ 2 / p z.1 z.2)
      ((volume.restrict (Ioc a b)).prod μ))
    (hP : Integrable (fun z : ℝ × X => p z.1 z.2) ((volume.restrict (Ioc a b)).prod μ))
    (hP' : Integrable (fun z : ℝ × X => p' z.1 z.2) ((volume.restrict (Ioc a b)).prod μ)) :
    Integrable (fun z : ℝ × X => (T z.2 - ψ z.1) ^ 2 * (p z.1 z.2 * lam z.1))
      ((volume.restrict (Ioc a b)).prod μ) ∧
    Integrable (fun z : ℝ × X => (T z.2 - ψ z.1) * (p' z.1 z.2 * lam z.1 + p z.1 z.2 * lam' z.1))
      ((volume.restrict (Ioc a b)).prod μ) ∧
    Integrable (fun z : ℝ × X => ψ' z.1 * (p z.1 z.2 * lam z.1))
      ((volume.restrict (Ioc a b)).prod μ) ∧
    Integrable (fun z : ℝ × X => p' z.1 z.2 ^ 2 / p z.1 z.2 * lam z.1)
      ((volume.restrict (Ioc a b)).prod μ) ∧
    Integrable (fun z : ℝ × X => p' z.1 z.2 * lam' z.1)
      ((volume.restrict (Ioc a b)).prod μ) ∧
    Integrable (fun z : ℝ × X => p z.1 z.2 * (lam' z.1 ^ 2 / lam z.1))
      ((volume.restrict (Ioc a b)).prod μ) := by
  set ν := (volume.restrict (Ioc a b)).prod μ
  have mlam : AEStronglyMeasurable (fun z : ℝ × X => lam z.1) ν :=
    (hlam_m.comp measurable_fst).aestronglyMeasurable
  have mlam' : AEStronglyMeasurable (fun z : ℝ × X => lam' z.1) ν :=
    (hlam'_m.comp measurable_fst).aestronglyMeasurable
  have mJ : AEStronglyMeasurable (fun z : ℝ × X => lam' z.1 ^ 2 / lam z.1) ν :=
    ((show Measurable (fun θ => lam' θ ^ 2 / lam θ) by fun_prop).comp
      measurable_fst).aestronglyMeasurable
  have mr : AEStronglyMeasurable (fun z : ℝ × X => T z.2 - ψ z.1) ν :=
    ((hT.comp measurable_snd).sub (hψm.comp measurable_fst)).aestronglyMeasurable
  have blam : ∀ᵐ z ∂ν, ‖lam z.1‖ ≤ C := ae_of_all _ fun z => hlam_b _
  have blam' : ∀ᵐ z ∂ν, ‖lam' z.1‖ ≤ C := ae_of_all _ fun z => hlam'_b _
  -- `r p` and `r p'` are integrable
  have hrp : Integrable (fun z : ℝ × X => (T z.2 - ψ z.1) * p z.1 z.2) ν := by
    refine Integrable.mono' (hR.add hP) (mr.mul hP.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 z.1 z.2)]
    have h0 := hp0 z.1 z.2
    have : |T z.2 - ψ z.1| ≤ (T z.2 - ψ z.1) ^ 2 + 1 := by
      nlinarith [sq_abs (T z.2 - ψ z.1), abs_nonneg (T z.2 - ψ z.1)]
    nlinarith
  have hrp' : Integrable (fun z : ℝ × X => (T z.2 - ψ z.1) * p' z.1 z.2) ν := by
    refine Integrable.mono' (hR.add hI) (mr.mul hP'.aestronglyMeasurable) ?_
    filter_upwards [ae_fst_mem_restrict_prod μ (measurableSet_Ioc (a := a) (b := b))] with z hz
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases (hp0 z.1 z.2).eq_or_lt with h | h
    · have := hasDerivAt_eq_zero_of_nonneg (fun t => hp0 t z.2) (hp z.2 z.1 (Ioc_subset_Icc_self hz))
        h.symm
      rw [this, ← h]; simp
    · exact abs_mul_le_sq_mul_add_sq_div h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hR.mul_bdd mlam blam).congr (ae_of_all _ fun z => by simp only; ring)
  · exact ((hrp'.mul_bdd mlam blam).add (hrp.mul_bdd mlam' blam')).congr
      (ae_of_all _ fun z => by simp only [Pi.add_apply]; ring)
  · refine (hP.mul_bdd (c := Cψ * C)
      (((hψ'm.comp measurable_fst).mul (hlam_m.comp measurable_fst)).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)).congr (ae_of_all _ fun z => by simp only [Pi.mul_apply, Function.comp_apply]; ring)
    simp only [Pi.mul_apply, Function.comp_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hψ'b _) (hlam_b _) (abs_nonneg _) ((abs_nonneg _).trans (hψ'b z.1))
  · exact hI.mul_bdd mlam blam
  · exact hP'.mul_bdd mlam' blam'
  · exact hP.mul_bdd mJ (ae_of_all _ fun z => hJ_b _)

/-! ### Minimax form -/

/-- **van Trees, minimax form**: if `∫_a^b λ = 1`, the risk is at most `R` and the Fisher information at
most `Imax` on `[a, b]`, then `(∫ψ'λ)² ≤ R (Imax + J(λ))`. Same hypotheses as `vanTrees`. -/
theorem vanTrees_sup {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {a b : ℝ}
    (hab : a ≤ b) {p p' : ℝ → X → ℝ} {lam lam' ψ ψ' : ℝ → ℝ} {T : X → ℝ}
    (hp0 : ∀ θ x, 0 ≤ p θ x) (hlam0 : ∀ θ, 0 ≤ lam θ)
    (hp : ∀ x, ∀ θ ∈ Icc a b, HasDerivAt (fun t => p t x) (p' θ x) θ)
    (hlam : ∀ θ ∈ Icc a b, HasDerivAt lam (lam' θ) θ)
    (hψ : ∀ θ ∈ Icc a b, HasDerivAt ψ (ψ' θ) θ)
    (hlam_a : lam a = 0) (hlam_b : lam b = 0)
    (hp_one : ∀ θ ∈ Icc a b, ∫ x, p θ x ∂μ = 1)
    (hp'_zero : ∀ θ ∈ Icc a b, ∫ x, p' θ x ∂μ = 0)
    (hint_risk : Integrable (fun z : ℝ × X => (T z.2 - ψ z.1) ^ 2 * (p z.1 z.2 * lam z.1))
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_cross : Integrable
      (fun z : ℝ × X => (T z.2 - ψ z.1) * (p' z.1 z.2 * lam z.1 + p z.1 z.2 * lam' z.1))
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_ψ' : Integrable (fun z : ℝ × X => ψ' z.1 * (p z.1 z.2 * lam z.1))
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_I : Integrable (fun z : ℝ × X => p' z.1 z.2 ^ 2 / p z.1 z.2 * lam z.1)
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_mix : Integrable (fun z : ℝ × X => p' z.1 z.2 * lam' z.1)
      ((volume.restrict (Ioc a b)).prod μ))
    (hint_J : Integrable (fun z : ℝ × X => p z.1 z.2 * (lam' z.1 ^ 2 / lam z.1))
      ((volume.restrict (Ioc a b)).prod μ))
    (hlam_one : ∫ θ in a..b, lam θ = 1) {R Imax : ℝ}
    (hR : ∀ θ ∈ Icc a b, sqRisk μ p T ψ θ ≤ R) (hI : ∀ θ ∈ Icc a b, fisherInfo μ p p' θ ≤ Imax) :
    (∫ θ in a..b, ψ' θ * lam θ) ^ 2 ≤ R * (Imax + priorInfo lam lam' a b) := by
  have hVT := vanTrees hab hp0 hlam0 hp hlam hψ hlam_a hlam_b hp_one hp'_zero hint_risk hint_cross
    hint_ψ' hint_I hint_mix hint_J
  -- integrability in `θ` of the two weighted integrals
  have iR : Integrable (fun θ => sqRisk μ p T ψ θ * lam θ) (volume.restrict (Ioc a b)) := by
    refine hint_risk.integral_prod_left.congr (ae_of_all _ fun θ => ?_)
    simp only [sqRisk]
    rw [← integral_mul_const]; congr 1; ext x; ring
  have iI : Integrable (fun θ => fisherInfo μ p p' θ * lam θ) (volume.restrict (Ioc a b)) := by
    refine hint_I.integral_prod_left.congr (ae_of_all _ fun θ => ?_)
    simp only [fisherInfo]
    exact integral_mul_const (lam θ) (fun x => p' θ x ^ 2 / p θ x)
  have ilam : Integrable lam (volume.restrict (Ioc a b)) := by
    by_contra h
    rw [intervalIntegral.integral_of_le hab, integral_undef h] at hlam_one
    exact zero_ne_one hlam_one
  have hRint : ∫ θ in a..b, sqRisk μ p T ψ θ * lam θ ≤ R := by
    rw [intervalIntegral.integral_of_le hab]
    calc ∫ θ in Ioc a b, sqRisk μ p T ψ θ * lam θ ≤ ∫ θ in Ioc a b, R * lam θ :=
          setIntegral_mono_on iR (ilam.const_mul R) measurableSet_Ioc
            (fun θ hθ => mul_le_mul_of_nonneg_right (hR θ (Ioc_subset_Icc_self hθ)) (hlam0 θ))
      _ = R := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hab, hlam_one, mul_one]
  have hIint : ∫ θ in a..b, fisherInfo μ p p' θ * lam θ ≤ Imax := by
    rw [intervalIntegral.integral_of_le hab]
    calc ∫ θ in Ioc a b, fisherInfo μ p p' θ * lam θ ≤ ∫ θ in Ioc a b, Imax * lam θ :=
          setIntegral_mono_on iI (ilam.const_mul Imax) measurableSet_Ioc
            (fun θ hθ => mul_le_mul_of_nonneg_right (hI θ (Ioc_subset_Icc_self hθ)) (hlam0 θ))
      _ = Imax := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hab, hlam_one, mul_one]
  have hR0 : 0 ≤ ∫ θ in a..b, sqRisk μ p T ψ θ * lam θ :=
    intervalIntegral.integral_nonneg hab fun θ _ => mul_nonneg
      (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hp0 _ _)) (hlam0 θ)
  have hD0 : 0 ≤ (∫ θ in a..b, fisherInfo μ p p' θ * lam θ) + priorInfo lam lam' a b := by
    apply add_nonneg
    · exact intervalIntegral.integral_nonneg hab fun θ _ => mul_nonneg
        (integral_nonneg fun x => div_nonneg (sq_nonneg _) (hp0 _ _)) (hlam0 θ)
    · exact intervalIntegral.integral_nonneg hab fun θ _ => div_nonneg (sq_nonneg _) (hlam0 θ)
  calc _ ≤ _ := hVT
    _ ≤ R * ((∫ θ in a..b, fisherInfo μ p p' θ * lam θ) + priorInfo lam lam' a b) :=
        mul_le_mul_of_nonneg_right hRint hD0
    _ ≤ R * (Imax + priorInfo lam lam' a b) :=
        mul_le_mul_of_nonneg_left (by linarith) (hR0.trans hRint)

/-! ### The `cos²` prior on `[c - δ, c + δ]` -/

open Real in
/-- The prior density `δ⁻¹ cos²(π(t - c)/(2δ))`, supported (as a prior) on `[c - δ, c + δ]`. -/
noncomputable def cosSqPrior (c δ t : ℝ) : ℝ :=
  δ⁻¹ * cos (π / (2 * δ) * t - π / (2 * δ) * c) ^ 2

open Real in
/-- The derivative of `cosSqPrior c δ`: `-(π/δ²) sin u cos u`, `u = π(t - c)/(2δ)`. -/
noncomputable def cosSqPrior' (c δ t : ℝ) : ℝ :=
  -(π / δ ^ 2) * sin (π / (2 * δ) * t - π / (2 * δ) * c) * cos (π / (2 * δ) * t - π / (2 * δ) * c)

open Real in
/-- `cosSqPrior'` is the derivative of `cosSqPrior`. -/
theorem hasDerivAt_cosSqPrior (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (cosSqPrior c δ) (cosSqPrior' c δ t) t := by
  have hu : HasDerivAt (fun t => π / (2 * δ) * t - π / (2 * δ) * c) (π / (2 * δ) * 1) t :=
    ((hasDerivAt_id t).const_mul _).sub_const _
  have := ((hu.cos.pow 2).const_mul δ⁻¹)
  refine this.congr_deriv ?_
  unfold cosSqPrior'
  field_simp
  ring

/-- `cosSqPrior ≥ 0`. -/
theorem cosSqPrior_nonneg (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ cosSqPrior c δ t := by
  unfold cosSqPrior; positivity

open Real in
/-- The endpoints of the rescaled argument: `π/(2δ)(c ± δ) - π/(2δ) c = ± π/2`. -/
theorem cosSqPrior_arg_endpoints (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    π / (2 * δ) * (c - δ) - π / (2 * δ) * c = -(π / 2) ∧
    π / (2 * δ) * (c + δ) - π / (2 * δ) * c = π / 2 := by
  constructor <;> field_simp <;> ring

/-- The `cos²` prior vanishes at both endpoints. -/
theorem cosSqPrior_endpoints (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    cosSqPrior c δ (c - δ) = 0 ∧ cosSqPrior c δ (c + δ) = 0 := by
  obtain ⟨h1, h2⟩ := cosSqPrior_arg_endpoints c hδ
  unfold cosSqPrior
  rw [h1, h2, Real.cos_neg, Real.cos_pi_div_two]
  simp

open Real in
/-- The `cos²` prior has total mass one on `[c - δ, c + δ]`. -/
theorem integral_cosSqPrior (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ t in (c - δ)..(c + δ), cosSqPrior c δ t = 1 := by
  have hk : π / (2 * δ) ≠ 0 := by positivity
  obtain ⟨h1, h2⟩ := cosSqPrior_arg_endpoints c hδ
  unfold cosSqPrior
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub (fun x => cos x ^ 2) hk, h1, h2, integral_cos_sq]
  simp only [cos_neg, cos_pi_div_two, smul_eq_mul]
  field_simp
  ring

open Real in
/-- Off the zeros of the cosine, `λ'²/λ = (π²/δ³) sin² u`. -/
theorem cosSqPrior_info_eq (c : ℝ) {δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (h : cos (π / (2 * δ) * t - π / (2 * δ) * c) ≠ 0) :
    cosSqPrior' c δ t ^ 2 / cosSqPrior c δ t
      = π ^ 2 / δ ^ 3 * sin (π / (2 * δ) * t - π / (2 * δ) * c) ^ 2 := by
  unfold cosSqPrior cosSqPrior'
  generalize π / (2 * δ) * t - π / (2 * δ) * c = u at h ⊢
  field_simp

open Real in
/-- `0 ≤ λ'²/λ ≤ π²/δ³` everywhere (with `x/0 = 0`). -/
theorem cosSqPrior_info_le (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |cosSqPrior' c δ t ^ 2 / cosSqPrior c δ t| ≤ π ^ 2 / δ ^ 3 := by
  by_cases h : cos (π / (2 * δ) * t - π / (2 * δ) * c) = 0
  · have : cosSqPrior c δ t = 0 := by unfold cosSqPrior; rw [h]; simp
    rw [this, div_zero, abs_zero]; positivity
  · rw [cosSqPrior_info_eq c hδ h, abs_of_nonneg (by positivity)]
    have := sin_sq_le_one (π / (2 * δ) * t - π / (2 * δ) * c)
    have hp : 0 ≤ π ^ 2 / δ ^ 3 := by positivity
    nlinarith

open Real in
/-- The prior information of the `cos²` prior: `J = π²/δ²`. -/
theorem priorInfo_cosSqPrior (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    priorInfo (cosSqPrior c δ) (cosSqPrior' c δ) (c - δ) (c + δ) = π ^ 2 / δ ^ 2 := by
  have hk : π / (2 * δ) ≠ 0 := by positivity
  have hkpos : 0 < π / (2 * δ) := by positivity
  obtain ⟨h1, h2⟩ := cosSqPrior_arg_endpoints c hδ
  unfold priorInfo
  rw [intervalIntegral.integral_congr_ae (g := fun t => π ^ 2 / δ ^ 3 *
      sin (π / (2 * δ) * t - π / (2 * δ) * c) ^ 2)]
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_sub (fun x => sin x ^ 2) hk, h1, h2, integral_sin_sq]
    simp only [cos_neg, cos_pi_div_two, smul_eq_mul]
    field_simp
    ring
  · filter_upwards [Measure.ae_ne volume (c + δ)] with t hne ht
    rw [uIoc_of_le (by linarith)] at ht
    apply cosSqPrior_info_eq c hδ
    apply (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · have := mul_lt_mul_of_pos_left ht.1 hkpos
      linarith
    · have := mul_lt_mul_of_pos_left (lt_of_le_of_ne ht.2 hne) hkpos
      linarith

open Real in
/-- **van Trees with the `cos²` prior** (estimating `θ` itself): under the regularity hypotheses on
`[c - δ, c + δ]`, if the risk is at most `R` and the Fisher information at most `Imax` there, then
`1 ≤ R (Imax + π²/δ²)`. -/
theorem vanTrees_cosSq {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {c δ : ℝ}
    (hδ : 0 < δ) {p p' : ℝ → X → ℝ} {T : X → ℝ}
    (hp0 : ∀ θ x, 0 ≤ p θ x)
    (hp : ∀ x, ∀ θ ∈ Icc (c - δ) (c + δ), HasDerivAt (fun t => p t x) (p' θ x) θ)
    (hp_one : ∀ θ ∈ Icc (c - δ) (c + δ), ∫ x, p θ x ∂μ = 1)
    (hp'_zero : ∀ θ ∈ Icc (c - δ) (c + δ), ∫ x, p' θ x ∂μ = 0)
    (hT : Measurable T)
    (hR : Integrable (fun z : ℝ × X => (T z.2 - z.1) ^ 2 * p z.1 z.2)
      ((volume.restrict (Ioc (c - δ) (c + δ))).prod μ))
    (hI : Integrable (fun z : ℝ × X => p' z.1 z.2 ^ 2 / p z.1 z.2)
      ((volume.restrict (Ioc (c - δ) (c + δ))).prod μ))
    (hP : Integrable (fun z : ℝ × X => p z.1 z.2) ((volume.restrict (Ioc (c - δ) (c + δ))).prod μ))
    (hP' : Integrable (fun z : ℝ × X => p' z.1 z.2)
      ((volume.restrict (Ioc (c - δ) (c + δ))).prod μ))
    {R Imax : ℝ} (hRb : ∀ θ ∈ Icc (c - δ) (c + δ), sqRisk μ p T (fun θ => θ) θ ≤ R)
    (hIb : ∀ θ ∈ Icc (c - δ) (c + δ), fisherInfo μ p p' θ ≤ Imax) :
    1 ≤ R * (Imax + π ^ 2 / δ ^ 2) := by
  have hab : c - δ ≤ c + δ := by linarith
  set C := δ⁻¹ + π / δ ^ 2 + π ^ 2 / δ ^ 3 with hC
  have hc1 : 0 ≤ π / δ ^ 2 := by positivity
  have hc2 : 0 ≤ π ^ 2 / δ ^ 3 := by positivity
  have hc0 : 0 ≤ δ⁻¹ := by positivity
  have hlam_b : ∀ θ, |cosSqPrior c δ θ| ≤ C := by
    intro θ
    rw [abs_of_nonneg (cosSqPrior_nonneg c hδ θ)]
    unfold cosSqPrior
    have := cos_sq_le_one (π / (2 * δ) * θ - π / (2 * δ) * c)
    nlinarith
  have hlam'_b : ∀ θ, |cosSqPrior' c δ θ| ≤ C := by
    intro θ
    unfold cosSqPrior'
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hc1]
    have hs := abs_sin_le_one (π / (2 * δ) * θ - π / (2 * δ) * c)
    have hc := abs_cos_le_one (π / (2 * δ) * θ - π / (2 * δ) * c)
    have : π / δ ^ 2 * |sin (π / (2 * δ) * θ - π / (2 * δ) * c)| *
        |cos (π / (2 * δ) * θ - π / (2 * δ) * c)| ≤ π / δ ^ 2 := by
      calc _ ≤ π / δ ^ 2 * 1 * 1 := by gcongr
        _ = π / δ ^ 2 := by ring
    linarith
  have hJ_b : ∀ θ, |cosSqPrior' c δ θ ^ 2 / cosSqPrior c δ θ| ≤ C := fun θ =>
    (cosSqPrior_info_le c hδ θ).trans (by linarith)
  have hcont : Continuous (cosSqPrior c δ) := by unfold cosSqPrior; fun_prop
  have hcont' : Continuous (cosSqPrior' c δ) := by unfold cosSqPrior'; fun_prop
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := vanTrees_integrable_of_bounded (ψ := fun θ => θ)
    (ψ' := fun _ => 1) (Cψ := 1) hp0 hp hT measurable_id measurable_const (fun _ => by simp)
    hcont.measurable hcont'.measurable hlam_b hlam'_b hJ_b hR hI hP hP'
  obtain ⟨e1, e2⟩ := cosSqPrior_endpoints c hδ
  have := vanTrees_sup hab hp0 (cosSqPrior_nonneg c hδ) hp
    (fun θ _ => hasDerivAt_cosSqPrior c hδ θ) (fun θ _ => hasDerivAt_id θ) e1 e2 hp_one hp'_zero
    i1 i2 i3 i4 i5 i6 (integral_cosSqPrior c hδ) hRb hIb
  simpa only [one_mul, integral_cosSqPrior c hδ, one_pow, priorInfo_cosSqPrior c hδ] using this

open Real in
/-- **van Trees with the `cos²` prior, sup form**: `sup_{|θ-c|≤δ} E_θ(T-θ)² ≥ 1/(Imax + π²/δ²)` when
`Imax` bounds the Fisher information on `[c - δ, c + δ]`: every `r` below the bound is exceeded by the
risk at some `θ ∈ [c - δ, c + δ]`. -/
theorem exists_sqRisk_gt_of_vanTrees_cosSq {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {c δ : ℝ} (hδ : 0 < δ) {p p' : ℝ → X → ℝ} {T : X → ℝ}
    (hp0 : ∀ θ x, 0 ≤ p θ x)
    (hp : ∀ x, ∀ θ ∈ Icc (c - δ) (c + δ), HasDerivAt (fun t => p t x) (p' θ x) θ)
    (hp_one : ∀ θ ∈ Icc (c - δ) (c + δ), ∫ x, p θ x ∂μ = 1)
    (hp'_zero : ∀ θ ∈ Icc (c - δ) (c + δ), ∫ x, p' θ x ∂μ = 0)
    (hT : Measurable T)
    (hR : Integrable (fun z : ℝ × X => (T z.2 - z.1) ^ 2 * p z.1 z.2)
      ((volume.restrict (Ioc (c - δ) (c + δ))).prod μ))
    (hI : Integrable (fun z : ℝ × X => p' z.1 z.2 ^ 2 / p z.1 z.2)
      ((volume.restrict (Ioc (c - δ) (c + δ))).prod μ))
    (hP : Integrable (fun z : ℝ × X => p z.1 z.2) ((volume.restrict (Ioc (c - δ) (c + δ))).prod μ))
    (hP' : Integrable (fun z : ℝ × X => p' z.1 z.2)
      ((volume.restrict (Ioc (c - δ) (c + δ))).prod μ))
    {Imax : ℝ} (hIb : ∀ θ ∈ Icc (c - δ) (c + δ), fisherInfo μ p p' θ ≤ Imax)
    {r : ℝ} (hr : r < 1 / (Imax + π ^ 2 / δ ^ 2)) :
    ∃ θ ∈ Icc (c - δ) (c + δ), r < sqRisk μ p T (fun θ => θ) θ := by
  by_contra h
  push Not at h
  have hI0 : 0 ≤ Imax := by
    refine le_trans ?_ (hIb c ⟨by linarith, by linarith⟩)
    exact integral_nonneg fun x => div_nonneg (sq_nonneg _) (hp0 _ _)
  have hD : 0 < Imax + π ^ 2 / δ ^ 2 := by positivity
  have h1 := vanTrees_cosSq hδ hp0 hp hp_one hp'_zero hT hR hI hP hP' h hIb
  rw [lt_div_iff₀ hD] at hr
  linarith

end AsymptoticStats
