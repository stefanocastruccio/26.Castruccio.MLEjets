import GaussianLean.FeldmanHajek.PiDensity
/-!
# Hellinger affinity of centred Gaussians (Feldman–Hájek, scalar layer)

The Hellinger affinity of `N(0, σ)` and `N(0, v)` is `∫ √(p_σ p_v) dx = (2√(σv)/(σ + v))^{1/2}`; for `σ = 1` it is
`ρ(λ) = (2√λ/(1 + λ))^{1/2}`, and `1 - ρ(λ)` is comparable with `(λ - 1)²`:
`(λ - 1)² / (2 (√b + 1)² (1 + b)) ≤ 1 - ρ(λ) ≤ (λ - 1)²` for `0 < λ ≤ b`.
For finite products (`Measure.pi` over a finite index type, with density `∏ p_{vᵢ}(xᵢ)` w.r.t. Lebesgue measure)
the affinity is the product of the one-dimensional affinities, and it is at most `exp(-∑ (λᵢ - 1)²/C_b)`.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-- Hellinger affinity `∫ √(p_σ p_v)` of `N(0, σ)` and `N(0, v)` (densities w.r.t. Lebesgue measure). -/
noncomputable def gaussAffinity (σ v : ℝ≥0) : ℝ :=
  ∫ x, Real.sqrt (gaussianPDFReal 0 σ x * gaussianPDFReal 0 v x)

lemma sqrt_gaussianPDFReal_mul {σ v : ℝ≥0} (x : ℝ) :
    Real.sqrt (gaussianPDFReal 0 σ x * gaussianPDFReal 0 v x) =
      Real.sqrt ((Real.sqrt (2 * π * σ))⁻¹ * (Real.sqrt (2 * π * v))⁻¹) *
        Real.exp (-((1 / σ + 1 / v) / 4) * x ^ 2) := by
  simp only [gaussianPDFReal, sub_zero]
  have e : (Real.sqrt (2 * π * σ))⁻¹ * Real.exp (-x ^ 2 / (2 * σ)) *
      ((Real.sqrt (2 * π * v))⁻¹ * Real.exp (-x ^ 2 / (2 * v))) =
      ((Real.sqrt (2 * π * σ))⁻¹ * (Real.sqrt (2 * π * v))⁻¹) *
        Real.exp (-((1 / σ + 1 / v) / 4) * x ^ 2 * 2) := by
    rw [show -((1 / (σ : ℝ) + 1 / v) / 4) * x ^ 2 * 2 = -x ^ 2 / (2 * σ) + -x ^ 2 / (2 * v) by ring,
      Real.exp_add]; ring
  rw [e, Real.sqrt_mul (by positivity), ← Real.exp_half]
  congr 2; ring

/-- **Affinity of two centred Gaussians**: `∫ √(p_σ p_v) = √(2√(σv)/(σ+v))`. -/
theorem gaussAffinity_eq {σ v : ℝ≥0} (hσ : σ ≠ 0) (hv : v ≠ 0) :
    gaussAffinity σ v = Real.sqrt (2 * Real.sqrt (σ * v) / (σ + v)) := by
  have hσ' : (0 : ℝ) < σ := lt_of_le_of_ne σ.2 (by exact_mod_cast hσ.symm)
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  set K := Real.sqrt ((Real.sqrt (2 * π * σ))⁻¹ * (Real.sqrt (2 * π * v))⁻¹) with hK
  set c : ℝ := (1 / σ + 1 / v) / 4 with hc
  have hc0 : 0 < c := by positivity
  unfold gaussAffinity
  simp_rw [sqrt_gaussianPDFReal_mul]
  rw [integral_const_mul, integral_gaussian]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  have h1 : Real.sqrt (2 * π * σ) * Real.sqrt (2 * π * v) = 2 * π * Real.sqrt (σ * v) := by
    rw [← Real.sqrt_mul (by positivity), show 2 * π * (σ : ℝ) * (2 * π * v) = (2 * π) ^ 2 * (σ * v) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hs : 0 < Real.sqrt ((σ : ℝ) * v) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt ((σ : ℝ) * v) ^ 2 = σ * v := Real.sq_sqrt (by positivity)
  rw [← mul_inv, h1]
  field_simp
  rw [hsq]; ring

/-- Standard reference: `ρ(λ) = √(2√λ/(1+λ))`. -/
theorem gaussAffinity_one {v : ℝ≥0} (hv : v ≠ 0) :
    gaussAffinity 1 v = Real.sqrt (2 * Real.sqrt v / (1 + v)) := by
  rw [gaussAffinity_eq one_ne_zero hv]; simp

/-- `ρ(λ) = √(1 - u)` with `u = (λ - 1)² / ((√λ + 1)² (1 + λ))`. -/
lemma two_sqrt_div_eq {l : ℝ} (hl : 0 < l) :
    2 * Real.sqrt l / (1 + l) = 1 - (l - 1) ^ 2 / ((Real.sqrt l + 1) ^ 2 * (1 + l)) := by
  have hs : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  have hsq : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl.le
  set s := Real.sqrt l
  rw [← hsq]
  field_simp
  ring

/-- **Two-sided comparison** `1 - ρ(λ) ≍ (λ - 1)²`, explicit constants:
`(λ - 1)² / (2 (√b + 1)² (1 + b)) ≤ 1 - ρ(λ) ≤ (λ - 1)²` for `0 < λ ≤ b`. -/
theorem one_sub_gaussAffinity_bounds {v : ℝ≥0} (hv : v ≠ 0) {b : ℝ} (hvb : (v : ℝ) ≤ b) :
    ((v : ℝ) - 1) ^ 2 / (2 * ((Real.sqrt b + 1) ^ 2 * (1 + b))) ≤ 1 - gaussAffinity 1 v ∧
      1 - gaussAffinity 1 v ≤ ((v : ℝ) - 1) ^ 2 := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  rw [gaussAffinity_one hv, two_sqrt_div_eq hv']
  set D := (Real.sqrt v + 1) ^ 2 * (1 + (v : ℝ)) with hD
  set u := ((v : ℝ) - 1) ^ 2 / D with hu
  have hD1 : 1 ≤ D := by
    have : 1 ≤ (Real.sqrt v + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg (v : ℝ)]
    nlinarith
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one (by linarith)]
    have hs := Real.sqrt_nonneg (v : ℝ)
    have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv'.le
    -- `(v-1)² = (√v-1)²(√v+1)² ≤ (√v+1)²(1+v)` since `(√v - 1)² ≤ 1 + v`
    have : ((v : ℝ) - 1) ^ 2 = (Real.sqrt v - 1) ^ 2 * (Real.sqrt v + 1) ^ 2 := by
      nth_rewrite 1 [← hsq]; ring
    rw [this, hD, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith
  have hupper : 1 - Real.sqrt (1 - u) ≤ u := by
    have : 1 - u ≤ Real.sqrt (1 - u) := by
      have h := Real.sqrt_le_sqrt (show (1 - u) * (1 - u) ≤ 1 - u by nlinarith)
      rwa [Real.sqrt_mul_self (by linarith)] at h
    linarith
  have hlower : u / 2 ≤ 1 - Real.sqrt (1 - u) := by
    have : Real.sqrt (1 - u) ≤ 1 - u / 2 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  constructor
  · refine le_trans ?_ hlower
    rw [hu, div_div]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    have hsb : Real.sqrt v ≤ Real.sqrt b := Real.sqrt_le_sqrt hvb
    have : (Real.sqrt v + 1) ^ 2 ≤ (Real.sqrt b + 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (v : ℝ)]
    have : D ≤ (Real.sqrt b + 1) ^ 2 * (1 + b) := by
      rw [hD]; apply mul_le_mul this (by linarith) (by positivity) (by positivity)
    linarith
  · refine le_trans hupper ?_
    rw [hu]; exact div_le_self (sq_nonneg _) hD1

/-- Density of a finite product of centred Gaussians w.r.t. Lebesgue measure. -/
theorem pi_gaussianReal_eq_withDensity {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Measure.pi (fun i => gaussianReal 0 (v i)) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ∏ i, ENNReal.ofReal (gaussianPDFReal 0 (v i) (x i))) := by
  have : (fun i => gaussianReal 0 (v i)) = fun i => (volume : Measure ℝ).withDensity (gaussianPDF 0 (v i)) :=
    funext fun i => gaussianReal_of_var_ne_zero 0 (hv i)
  have hsf : ∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 (v i))) := fun i => by
    rw [← gaussianReal_of_var_ne_zero 0 (hv i)]; infer_instance
  rw [this, pi_withDensity _ _ (fun i => measurable_gaussianPDF _ _), volume_pi]
  rfl

/-- **Affinity of finite products** is the product of the one-dimensional affinities. -/
theorem pi_gaussAffinity {ι : Type*} [Fintype ι] (σ v : ι → ℝ≥0) :
    ∫ x : ι → ℝ, Real.sqrt ((∏ i, gaussianPDFReal 0 (σ i) (x i)) * ∏ i, gaussianPDFReal 0 (v i) (x i)) =
      ∏ i, gaussAffinity (σ i) (v i) := by
  have hpt : ∀ x : ι → ℝ, Real.sqrt ((∏ i, gaussianPDFReal 0 (σ i) (x i)) * ∏ i, gaussianPDFReal 0 (v i) (x i)) =
      ∏ i, Real.sqrt (gaussianPDFReal 0 (σ i) (x i) * gaussianPDFReal 0 (v i) (x i)) := by
    intro x
    rw [← Finset.prod_mul_distrib]
    exact Real.sqrt_prod _ fun i _ => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  simp_rw [hpt]
  rw [volume_pi]
  exact integral_fintype_prod_eq_prod (fun i y => Real.sqrt (gaussianPDFReal 0 (σ i) y * gaussianPDFReal 0 (v i) y))

/-- The affinity of `N(0,1)^{⊗n}` and `⊗ N(0, λᵢ)` (`0 < λᵢ ≤ b`) is at most `exp(-∑ (λᵢ - 1)²/C_b)`,
`C_b = 2 (√b + 1)² (1 + b)`; so it tends to `0` when `∑ (λᵢ - 1)² = ∞`. -/
theorem prod_gaussAffinity_le_exp {ι : Type*} (s : Finset ι) (lam : ι → ℝ≥0) (hlam : ∀ i, lam i ≠ 0)
    {b : ℝ} (hb : ∀ i, (lam i : ℝ) ≤ b) :
    ∏ i ∈ s, gaussAffinity 1 (lam i) ≤
      Real.exp (-(∑ i ∈ s, ((lam i : ℝ) - 1) ^ 2) / (2 * ((Real.sqrt b + 1) ^ 2 * (1 + b)))) := by
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · rw [gaussAffinity_one (hlam i)]; exact Real.sqrt_nonneg _
  · have h := (one_sub_gaussAffinity_bounds (hlam i) (hb i)).1
    have := Real.add_one_le_exp (-(((lam i : ℝ) - 1) ^ 2 / (2 * ((Real.sqrt b + 1) ^ 2 * (1 + b)))))
    linarith

end GaussianLean
