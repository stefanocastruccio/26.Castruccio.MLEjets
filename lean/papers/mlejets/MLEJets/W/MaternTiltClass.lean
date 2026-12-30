import MLEJets.MaternTiltClass
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.MaternNlSparseClass

/-!
# The smoothed upper brackets `f̃⁺_p = f_p e^{C₄ρX̃}` are in the class of `lem:nlsparse`, uniformly in `p`

Paper: `supp/tool_far.tex`, (FR2) of `cor:far`(c), item (iii): `lem:nlsparse`(a) at the upper brackets. The bracket
`f⁺_p = f_p e^{C₄ρX}`, `X = 1 + log(1+|ω|)`, is not differentiable at `0`; with the smooth weight
`X̃ = 2 + ½log(1+|ω|²) ≥ X` the bracket `f̃⁺_p = e^{2C₄ρ} f_p (1+|ω|²)^{C₄ρ/2}` is a product of two Matérn-type
factors. General (any `d`, explicit constants, uniform in the exponents):

* `peetre_sq`: `a + |η|² ≤ 2max(1,1/a)(1+|ω-η|)²(a+|ω|²)`.
* **`densityRatio_maternDens_any`**: `DensityRatio (c(a+|·|²)^{-ν}) ((2max(1,1/a))^{|ν|}) (2|ν|)` for every real `ν`
  (explicit constant: uniform for `ν` in a compact set, unlike `maternDens_ratio_unif`).
* `densityRatio_mul`, `logGrad_mul`: the class is closed under products (constants multiply/add).
* **`tilt_class`**: `DensityRatio`, `LogGrad` (constants explicit in `ν, γ, a`), evenness and the two power bounds
  `c max(a,1)^{-ν}(1+|ω|)^{-2ν} ≤ c(a+|ω|²)^{-ν}(1+|ω|²)^γ ≤ c(2/min(a,1))^ν(1+|ω|)^{-2ν+2γ}` (`ν, γ ≥ 0`).
* `X_le_Xs`, `exp_mul_Xs`: `1 + log(1+r) ≤ 2 + ½log(1+r²)` and `e^{C X̃} = e^{2C}(1+r²)^{C/2}`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open scoped InnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Peetre-type inequality: `a + |η|² ≤ 2max(1,1/a)(1+|ω-η|)²(a+|ω|²)`. -/
theorem peetre_sq {a : ℝ} (ha : 0 < a) (ω η : E) :
    a + ‖η‖ ^ 2 ≤ 2 * max 1 (1 / a) * (1 + ‖ω - η‖) ^ 2 * (a + ‖ω‖ ^ 2) := by
  set M := max 1 (1 / a)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMa : 1 ≤ M * a := by
    have : 1 / a ≤ M := le_max_right _ _
    have := mul_le_mul_of_nonneg_right this ha.le
    rwa [one_div, inv_mul_cancel₀ ha.ne'] at this
  set s := ‖ω - η‖
  set r := ‖ω‖
  have hs : 0 ≤ s := norm_nonneg _
  have hr : 0 ≤ r := norm_nonneg _
  have hη : ‖η‖ ≤ r + s := by
    have : η = ω - (ω - η) := by abel
    calc ‖η‖ = ‖ω - (ω - η)‖ := by rw [← this]
      _ ≤ ‖ω‖ + ‖ω - η‖ := norm_sub_le _ _
  have hη2 : ‖η‖ ^ 2 ≤ 2 * r ^ 2 + 2 * s ^ 2 := by
    have h0 : 0 ≤ ‖η‖ := norm_nonneg _
    nlinarith [sq_nonneg (r - s)]
  have h1 : (1 + s ^ 2) ≤ (1 + s) ^ 2 := by nlinarith
  have hP : 0 ≤ a + r ^ 2 := by positivity
  have h2 : 2 * M * (1 + s ^ 2) * (a + r ^ 2) ≤ 2 * M * (1 + s) ^ 2 * (a + r ^ 2) := by
    have : 0 ≤ 2 * M := by linarith
    gcongr
  have h3 : a + 2 * r ^ 2 + 2 * s ^ 2 ≤ 2 * M * (1 + s ^ 2) * (a + r ^ 2) := by
    have e : 2 * M * (1 + s ^ 2) * (a + r ^ 2) =
        2 * M * a + 2 * M * r ^ 2 + 2 * (M * a) * s ^ 2 + 2 * M * s ^ 2 * r ^ 2 := by ring
    rw [e]
    have : 0 ≤ 2 * M * s ^ 2 * r ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hMa (sq_nonneg s), mul_le_mul_of_nonneg_right hM1 (sq_nonneg r),
      mul_le_mul_of_nonneg_right hM1 ha.le]
  linarith

/-- **`ass:tr-density`(i) for `c(a+|ω|²)^{-ν}`, any real `ν`, explicit constant** `(2max(1,1/a))^{|ν|}`. -/
theorem densityRatio_maternDens_any {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (ν : ℝ) :
    DensityRatio (fun ω : E => c * Part1Lower.maternDens a ν ω) ((2 * max 1 (1 / a)) ^ |ν|) (2 * |ν|) where
  pos ω := mul_pos hc (Part1Lower.maternDens_pos ha ν ω)
  meas := (Part1Lower.maternDens_differentiable ha ν).continuous.measurable.const_mul c
  Mf_nonneg := by positivity
  ratio ω η := by
    set M := max 1 (1 / a)
    have hM : 0 < 2 * M := by have : 1 ≤ M := le_max_left _ _
                              linarith
    set s := ‖ω - η‖
    have hs : 0 ≤ s := norm_nonneg _
    set P := a + ‖ω‖ ^ 2
    set Q := a + ‖η‖ ^ 2
    have hP : 0 < P := by positivity
    have hQ : 0 < Q := by positivity
    set T := 2 * M * (1 + s) ^ 2
    have hT : 0 < T := by positivity
    have hTpow : (2 * M) ^ |ν| * (1 + s) ^ (2 * |ν|) = T ^ |ν| := by
      rw [Real.mul_rpow hM.le (by positivity), ← Real.rpow_natCast (1 + s) 2, ← Real.rpow_mul (by positivity)]
      congr 2
    have hQP : Q ≤ T * P := peetre_sq ha ω η
    have hPQ : P ≤ T * Q := by
      have := peetre_sq (d := d) ha η ω
      rwa [show ‖η - ω‖ = s by rw [norm_sub_rev]] at this
    unfold Part1Lower.maternDens
    show c * P ^ (-ν) ≤ (2 * M) ^ |ν| * (1 + s) ^ (2 * |ν|) * (c * Q ^ (-ν))
    rw [hTpow]
    rcases le_or_gt 0 ν with hν | hν
    · rw [abs_of_nonneg hν, Real.rpow_neg hP.le, Real.rpow_neg hQ.le]
      have h1 : Q ^ ν ≤ T ^ ν * P ^ ν := by
        rw [← Real.mul_rpow hT.le hP.le]; exact Real.rpow_le_rpow hQ.le hQP hν
      have hPν : 0 < P ^ ν := Real.rpow_pos_of_pos hP ν
      have hQν : 0 < Q ^ ν := Real.rpow_pos_of_pos hQ ν
      rw [show T ^ ν * (c * (Q ^ ν)⁻¹) = c * (T ^ ν / Q ^ ν) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      rw [le_div_iff₀ hQν, inv_mul_eq_div, div_le_iff₀ hPν]
      linarith
    · rw [abs_of_neg hν]
      have h1 : P ^ (-ν) ≤ T ^ (-ν) * Q ^ (-ν) := by
        rw [← Real.mul_rpow hT.le hQ.le]; exact Real.rpow_le_rpow hP.le hPQ (by linarith)
      have := mul_le_mul_of_nonneg_left h1 hc.le
      linarith

/-- The class is closed under products: `DensityRatio (fg) (C₁C₂) (M₁+M₂)`. -/
theorem densityRatio_mul {f g : E → ℝ} {C₁ M₁ C₂ M₂ : ℝ} (hf : DensityRatio f C₁ M₁) (hg : DensityRatio g C₂ M₂) :
    DensityRatio (fun ω => f ω * g ω) (C₁ * C₂) (M₁ + M₂) where
  pos ω := mul_pos (hf.pos ω) (hg.pos ω)
  meas := hf.meas.mul hg.meas
  Mf_nonneg := add_nonneg hf.Mf_nonneg hg.Mf_nonneg
  ratio ω η := by
    have h1 := hf.ratio ω η
    have h2 := hg.ratio ω η
    have hs : 0 < 1 + ‖ω - η‖ := by positivity
    rw [Real.rpow_add hs]
    have hC₁ : 0 ≤ C₁ * (1 + ‖ω - η‖) ^ M₁ * f η := (hf.pos ω).le.trans h1
    calc f ω * g ω ≤ (C₁ * (1 + ‖ω - η‖) ^ M₁ * f η) * (C₂ * (1 + ‖ω - η‖) ^ M₂ * g η) :=
          mul_le_mul h1 h2 (hg.pos ω).le hC₁
      _ = _ := by ring

/-- The class is closed under products: `LogGrad (fg) (C₁+C₂)` for positive `f, g`. -/
theorem logGrad_mul {f g : E → ℝ} {C₁ C₂ : ℝ} (hf : LogGrad f C₁) (hg : LogGrad g C₂) (hfp : ∀ ω, 0 < f ω)
    (hgp : ∀ ω, 0 < g ω) : LogGrad (fun ω => f ω * g ω) (C₁ + C₂) where
  diff := hf.diff.mul hg.diff
  grad ω := by
    have e : (fun x => Real.log (f x * g x)) = fun x => Real.log (f x) + Real.log (g x) :=
      funext fun x => Real.log_mul (hfp x).ne' (hgp x).ne'
    rw [e]
    show ‖fderiv ℝ ((fun x => Real.log (f x)) + fun x => Real.log (g x)) ω‖ ≤ _
    rw [fderiv_add ((hf.diff ω).log (hfp ω).ne') ((hg.diff ω).log (hgp ω).ne')]
    refine (norm_add_le _ _).trans ?_
    have := hf.grad ω
    have := hg.grad ω
    rw [add_mul]
    linarith

/-- **The smoothed bracket `c(a+|ω|²)^{-ν}(1+|ω|²)^γ` is in the class of `lem:nlsparse`**, with explicit constants
(uniform for `(ν, γ)` in a compact set): ratio `(2max(1,1/a))^ν 2^γ`, exponent `2ν + 2γ`, gradient
`2ν(3/2 + 1/(2a)) + 4γ`, evenness, and the power bounds with lower exponent `2ν` and upper exponent `2ν - 2γ`. -/
theorem tilt_class {a c ν γ : ℝ} (ha : 0 < a) (hc : 0 < c) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    DensityRatio (fun ω : E => c * Part1Lower.maternDens a ν ω * Part1Lower.maternDens 1 (-γ) ω)
        ((2 * max 1 (1 / a)) ^ ν * (2 * max 1 (1 / 1)) ^ γ) (2 * ν + 2 * γ) ∧
      LogGrad (fun ω : E => c * Part1Lower.maternDens a ν ω * Part1Lower.maternDens 1 (-γ) ω)
        (2 * ν * (3 / 2 + 1 / (2 * a)) + 2 * γ * (3 / 2 + 1 / (2 * 1))) ∧
      (∀ ω : E, c * Part1Lower.maternDens a ν (-ω) * Part1Lower.maternDens 1 (-γ) (-ω) =
        c * Part1Lower.maternDens a ν ω * Part1Lower.maternDens 1 (-γ) ω) ∧
      (∀ ω : E, c * (max a 1) ^ (-ν) * (1 + ‖ω‖) ^ (-(2 * ν)) ≤
        c * Part1Lower.maternDens a ν ω * Part1Lower.maternDens 1 (-γ) ω) ∧
      (∀ ω : E, c * Part1Lower.maternDens a ν ω * Part1Lower.maternDens 1 (-γ) ω ≤
        c * (2 / min a 1) ^ ν * (1 + ‖ω‖) ^ (-(2 * ν) + 2 * γ)) := by
  have hD1 := densityRatio_maternDens_any (d := d) ha hc ν
  have hD2 := densityRatio_maternDens_any (d := d) one_pos one_pos (-γ)
  rw [abs_of_nonneg hν] at hD1
  rw [abs_neg, abs_of_nonneg hγ] at hD2
  have hL1 := logGrad_const_mul_maternDens (d := d) (ν := ν) ha hc
  have hL2 := logGrad_const_mul_maternDens (d := d) (ν := -γ) one_pos one_pos
  rw [abs_of_nonneg hν] at hL1
  rw [abs_neg, abs_of_nonneg hγ] at hL2
  have hgrow : ∀ ω : E, 1 ≤ Part1Lower.maternDens 1 (-γ) ω ∧
      Part1Lower.maternDens 1 (-γ) ω ≤ (1 + ‖ω‖) ^ (2 * γ) := by
    intro ω
    unfold Part1Lower.maternDens
    rw [neg_neg]
    have h0 : 0 ≤ ‖ω‖ := norm_nonneg _
    refine ⟨Real.one_le_rpow (by nlinarith) hγ, ?_⟩
    rw [show (1 + ‖ω‖) ^ (2 * γ) = ((1 + ‖ω‖) ^ 2) ^ γ by
      rw [← Real.rpow_natCast (1 + ‖ω‖) 2, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) hγ
  refine ⟨?_, ?_, fun ω => ?_, fun ω => ?_, fun ω => ?_⟩
  · have := densityRatio_mul hD1 (by simpa using hD2)
    simpa [mul_assoc] using this
  · have := logGrad_mul hL1 (by simpa using hL2) (fun ω => mul_pos hc (Part1Lower.maternDens_pos ha ν ω))
      (fun ω => by simpa using Part1Lower.maternDens_pos (d := d) one_pos (-γ) ω)
    simpa [mul_assoc] using this
  · rw [Part1Lower.maternDens_even, Part1Lower.maternDens_even]
  · have h1 := maternDens_ge_pow (d := d) ha hν ω
    have h2 := (hgrow ω).1
    have hm0 : 0 ≤ c * Part1Lower.maternDens a ν ω := (mul_pos hc (Part1Lower.maternDens_pos ha ν ω)).le
    calc c * (max a 1) ^ (-ν) * (1 + ‖ω‖) ^ (-(2 * ν)) ≤ c * Part1Lower.maternDens a ν ω := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hc.le
      _ ≤ c * Part1Lower.maternDens a ν ω * Part1Lower.maternDens 1 (-γ) ω := le_mul_of_one_le_right hm0 h2
  · have h1 := maternDens_le_pow (d := d) ha hν ω
    have h2 := (hgrow ω).2
    have hs : 0 < 1 + ‖ω‖ := by positivity
    have hq0 : 0 ≤ c * (2 / min a 1) ^ ν * (1 + ‖ω‖) ^ (-(2 * ν)) := by
      have : 0 < min a 1 := lt_min ha one_pos
      positivity
    rw [Real.rpow_add hs]
    calc c * Part1Lower.maternDens a ν ω * Part1Lower.maternDens 1 (-γ) ω
        ≤ c * (2 / min a 1) ^ ν * (1 + ‖ω‖) ^ (-(2 * ν)) * Part1Lower.maternDens 1 (-γ) ω := by
          refine mul_le_mul_of_nonneg_right ?_ (Part1Lower.maternDens_pos one_pos _ ω).le
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hc.le
      _ ≤ c * (2 / min a 1) ^ ν * (1 + ‖ω‖) ^ (-(2 * ν)) * (1 + ‖ω‖) ^ (2 * γ) :=
          mul_le_mul_of_nonneg_left h2 hq0
      _ = _ := by ring

/-- The smooth weight dominates the bracket weight: `1 + log(1+r) ≤ 2 + ½log(1+r²)`, `r ≥ 0`. -/
theorem X_le_Xs {r : ℝ} (hr : 0 ≤ r) : 1 + Real.log (1 + r) ≤ 2 + Real.log (1 + r ^ 2) / 2 := by
  have h1 : (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
  have h2 : 2 * Real.log (1 + r) ≤ Real.log 2 + Real.log (1 + r ^ 2) := by
    rw [← Real.log_rpow (by positivity), ← Real.log_mul (by norm_num) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [show (1 + r) ^ (2 : ℝ) = (1 + r) ^ 2 by norm_cast]
    exact h1
  have h3 : Real.log 2 < 2 := by
    have := Real.log_two_lt_d9
    linarith
  linarith

/-- `e^{C X̃(ω)} = e^{2C}(1+|ω|²)^{C/2}`, `X̃ = 2 + ½log(1+|ω|²)`: the smoothed bracket factor is a Matérn-type
factor `e^{2C} maternDens 1 (-C/2)`. -/
theorem exp_mul_Xs (C : ℝ) (ω : E) :
    Real.exp (C * (2 + Real.log (1 + ‖ω‖ ^ 2) / 2)) =
      Real.exp (2 * C) * Part1Lower.maternDens 1 (-(C / 2)) ω := by
  unfold Part1Lower.maternDens
  rw [neg_neg, Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
  congr 1
  ring

end MLEJets.NlBetaW
