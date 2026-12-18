import AsymptoticStats.QuadFormCLT

/-!
# Moments of the second Gaussian chaos

For `X ~ N(0,S)` (`multivariateGaussian 0 S`, `S` PSD) and `M` symmetric, every absolute moment of the centred
quadratic form is controlled by its standard deviation:
`E|XᵀMX - tr(MS)|ᵖ ≤ K(p) (2 tr(MSMS))^{p/2}` for every `p > 0`, with the explicit `K(p) = 6 · 4ᵖ · (1 + ⌈p⌉!)`.

Route: the law of `XᵀMX - tr(MS)` is that of `Q = ∑ τᵢ(ζᵢ² - 1)` (`exists_weights_quadForm`); the exponential moment
`E e^{a(ζ²-1)} = e^{-a}(1-2a)^{-1/2} ≤ e^{4a²}` for `|a| ≤ 1/4` gives `E e^{±λQ} ≤ e^{4λ²∑τ²}`, and
`xᵖ ≤ (1 + ⌈p⌉!) eˣ` with `λ = 1/(4√(2∑τ²))` concludes.

## Main results

* `lintegral_exp_mul_sq_sub_one`: `∫ e^{a(x²-1)} dN(0,1) = e^{-a}/√(1-2a)` for `a < 1/2`.
* `exp_neg_div_sqrt_le`: `e^{-a}/√(1-2a) ≤ e^{4a²}` for `|a| ≤ 1/4`.
* `lintegral_exp_weightedChiSq_le`: `E exp(t ∑ τᵢ(ζᵢ²-1)) ≤ exp(4t² ∑ τᵢ²)` when `|tτᵢ| ≤ 1/4`.
* `rpow_le_mul_exp`: `xᵖ ≤ (1 + ⌈p⌉!) eˣ` for `x, p ≥ 0`.
* `lintegral_enorm_weightedChiSq_rpow_le`: `E|∑ τᵢ(ζᵢ²-1)|ᵖ ≤ K(p) (2∑τᵢ²)^{p/2}`.
* `lintegral_enorm_quadForm_sub_rpow_le`: `E|XᵀMX - tr(MS)|ᵖ ≤ K(p) (2 tr(MSMS))^{p/2}` (`chaosConst p = K(p)`).
-/

open MeasureTheory ProbabilityTheory Real Matrix GaussianLean

namespace AsymptoticStats

/-- **Exponential moment of `ζ² - 1`**: for `ζ ~ N(0,1)` and `a < 1/2`, `E e^{a(ζ²-1)} = e^{-a}/√(1-2a)`. -/
lemma lintegral_exp_mul_sq_sub_one {a : ℝ} (ha : a < 1 / 2) :
    ∫⁻ x, ENNReal.ofReal (exp (a * (x ^ 2 - 1))) ∂gaussianReal 0 1 =
      ENNReal.ofReal (exp (-a) / √(1 - 2 * a)) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have hb : 0 < 1 / 2 - a := by linarith
  have hfun : ∀ x : ℝ, (gaussianPDF 0 1 * fun x => ENNReal.ofReal (exp (a * (x ^ 2 - 1)))) x =
      ENNReal.ofReal ((√(2 * π))⁻¹ * exp (-a) * exp (-(1 / 2 - a) * x ^ 2)) := by
    intro x
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add, mul_assoc _ (rexp (-a)), ← exp_add]
    congr 3
    · simp
    · push_cast; ring
  simp_rw [hfun]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hb).const_mul _)
    (Filter.Eventually.of_forall fun x => by positivity), integral_const_mul, integral_gaussian]
  congr 1
  have h1 : π / (1 / 2 - a) = (2 * π) / (1 - 2 * a) := by field_simp
  have h2 : 0 < 1 - 2 * a := by linarith
  rw [h1, Real.sqrt_div' _ h2.le]
  have : 0 < √(2 * π) := by positivity
  field_simp

/-- `e^{-y-2y²} ≤ 1 - y` for `|y| ≤ 1/2` (from the Taylor bound on `log(1-y)`). -/
lemma exp_neg_le_one_sub {y : ℝ} (hy : |y| ≤ 1 / 2) : exp (-y - 2 * y ^ 2) ≤ 1 - y := by
  have h := abs_log_sub_add_sum_range_le (x := y) (by linarith) 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one] at h
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have h2 : |y| ^ 2 / (1 - |y|) ≤ 2 * y ^ 2 := by
    rw [div_le_iff₀ (by linarith), sq_abs]; nlinarith [sq_nonneg y]
  have hlog : -y - 2 * y ^ 2 ≤ log (1 - y) := by
    have := (abs_le.1 (h.trans h2)).1; linarith
  have hpos : 0 < 1 - y := by linarith [le_abs_self y]
  calc exp (-y - 2 * y ^ 2) ≤ exp (log (1 - y)) := exp_le_exp.2 hlog
    _ = 1 - y := exp_log hpos

/-- `e^{-a}/√(1-2a) ≤ e^{4a²}` for `|a| ≤ 1/4`. -/
lemma exp_neg_div_sqrt_le {a : ℝ} (ha : |a| ≤ 1 / 4) : exp (-a) / √(1 - 2 * a) ≤ exp (4 * a ^ 2) := by
  have h := exp_neg_le_one_sub (y := 2 * a) (by rw [abs_mul, abs_two]; linarith)
  have hs : exp (-a - 4 * a ^ 2) ≤ √(1 - 2 * a) := by
    rw [← Real.sqrt_sq (exp_pos _).le, ← exp_natCast_mul]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) h)
    congr 1; push_cast; ring
  have hp : 0 < exp (-a - 4 * a ^ 2) := exp_pos _
  rw [div_le_iff₀ (hp.trans_le hs)]
  calc exp (-a) = exp (4 * a ^ 2) * exp (-a - 4 * a ^ 2) := by rw [← exp_add]; ring_nf
    _ ≤ exp (4 * a ^ 2) * √(1 - 2 * a) := by gcongr

/-- **Exponential moment of a weighted chi-square**: if `|tτᵢ| ≤ 1/4` for all `i`, then
`E exp(t ∑ τᵢ(ζᵢ²-1)) ≤ exp(4t² ∑ τᵢ²)` for i.i.d. `ζᵢ ~ N(0,1)`. -/
lemma lintegral_exp_weightedChiSq_le {m : ℕ} (τ : Fin m → ℝ) {t : ℝ} (ht : ∀ i, |t * τ i| ≤ 1 / 4) :
    ∫⁻ z, ENNReal.ofReal (exp (t * ∑ i, τ i * (z i ^ 2 - 1)))
        ∂Measure.pi (fun _ : Fin m => gaussianReal 0 1) ≤
      ENNReal.ofReal (exp (4 * t ^ 2 * ∑ i, τ i ^ 2)) := by
  set X : Fin m → ℝ → ENNReal := fun i x => ENNReal.ofReal (exp ((t * τ i) * (x ^ 2 - 1))) with hX
  have hfun : ∀ z : Fin m → ℝ, ENNReal.ofReal (exp (t * ∑ i, τ i * (z i ^ 2 - 1))) = ∏ i, X i (z i) := by
    intro z
    rw [Finset.mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le]
    exact Finset.prod_congr rfl fun i _ => by simp only [hX, mul_assoc]
  have hmeas : ∀ i, Measurable (X i) := fun i => by fun_prop
  have hind : iIndepFun (fun i (z : Fin m → ℝ) => X i (z i)) (Measure.pi fun _ => gaussianReal 0 1) :=
    iIndepFun_pi fun i => (hmeas i).aemeasurable
  simp_rw [hfun]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind fun i => (hmeas i).comp (measurable_pi_apply i)]
  have hone : ∀ i, ∫⁻ z, X i (z i) ∂Measure.pi (fun _ : Fin m => gaussianReal 0 1) ≤
      ENNReal.ofReal (exp (4 * (t * τ i) ^ 2)) := by
    intro i
    rw [(measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i).lintegral_comp (hmeas i), hX,
      lintegral_exp_mul_sq_sub_one (by linarith [(abs_le.1 (ht i)).2])]
    exact ENNReal.ofReal_le_ofReal (exp_neg_div_sqrt_le (ht i))
  calc ∏ i, ∫⁻ z, X i (z i) ∂Measure.pi (fun _ : Fin m => gaussianReal 0 1)
      ≤ ∏ i, ENNReal.ofReal (exp (4 * (t * τ i) ^ 2)) := Finset.prod_le_prod fun i _ => hone i
    _ = ENNReal.ofReal (exp (4 * t ^ 2 * ∑ i, τ i ^ 2)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← exp_sum, Finset.mul_sum]
      congr 2; exact Finset.sum_congr rfl fun i _ => by ring

/-- `xᵖ ≤ (1 + ⌈p⌉!) eˣ` for `x ≥ 0`, `p ≥ 0`. -/
lemma rpow_le_mul_exp {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    x ^ p ≤ (1 + (⌈p⌉₊).factorial) * exp x := by
  have hf : (0 : ℝ) ≤ (⌈p⌉₊).factorial := by positivity
  rcases le_total x 1 with hx1 | hx1
  · calc x ^ p ≤ 1 := Real.rpow_le_one hx hx1 hp
      _ ≤ (1 + (⌈p⌉₊).factorial) * 1 := by linarith
      _ ≤ (1 + (⌈p⌉₊).factorial) * exp x := by gcongr; exact one_le_exp hx
  · have h1 : x ^ p ≤ x ^ ⌈p⌉₊ := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil p)
    have h2 := pow_div_factorial_le_exp _ hx ⌈p⌉₊
    rw [div_le_iff₀ (by positivity)] at h2
    nlinarith [exp_pos x]

/-- The explicit constant `K(p) = 6 · 4ᵖ · (1 + ⌈p⌉!)` of the chaos moment bound. -/
noncomputable def chaosConst (p : ℝ) : ℝ := 6 * 4 ^ p * (1 + (⌈p⌉₊).factorial)

/-- **Moments of a weighted chi-square**: for `p > 0`, `E|∑ τᵢ(ζᵢ²-1)|ᵖ ≤ K(p) (2∑τᵢ²)^{p/2}`. -/
theorem lintegral_enorm_weightedChiSq_rpow_le {m : ℕ} (τ : Fin m → ℝ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ z, ‖∑ i, τ i * (z i ^ 2 - 1)‖ₑ ^ p ∂Measure.pi (fun _ : Fin m => gaussianReal 0 1) ≤
      ENNReal.ofReal (chaosConst p) * ENNReal.ofReal (√(2 * ∑ i, τ i ^ 2)) ^ p := by
  set s := √(2 * ∑ i, τ i ^ 2) with hs
  have hsum : 0 ≤ ∑ i, τ i ^ 2 := by positivity
  rcases (Real.sqrt_nonneg (2 * ∑ i, τ i ^ 2)).eq_or_lt with h0 | hpos
  · -- degenerate case: all weights vanish
    have hz : ∑ i, τ i ^ 2 = 0 := by
      have := Real.sqrt_eq_zero'.1 h0.symm; linarith
    have hτ : ∀ i, τ i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (τ j))).1 hz i (Finset.mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    simp [hτ, ENNReal.zero_rpow_of_pos hp]
  set l := 1 / (4 * s) with hl
  have hl0 : 0 < l := by positivity
  have hτs : ∀ i, |τ i| ≤ s := fun i => Real.abs_le_sqrt (by
    have := Finset.single_le_sum (f := fun j => τ j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith)
  have hlτ : ∀ i, |l * τ i| ≤ 1 / 4 := fun i => by
    rw [abs_mul, abs_of_pos hl0, hl]
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hτs i]
  have hlτ' : ∀ i, |-l * τ i| ≤ 1 / 4 := fun i => by rw [neg_mul, abs_neg]; exact hlτ i
  have hexp : exp (4 * l ^ 2 * ∑ i, τ i ^ 2) ≤ 3 := by
    have hs2 : s ^ 2 = 2 * ∑ i, τ i ^ 2 := Real.sq_sqrt (by positivity)
    have hsum0 : (∑ i, τ i ^ 2) ≠ 0 := fun h => by simp [h] at hpos
    have : 4 * l ^ 2 * ∑ i, τ i ^ 2 = 1 / 8 := by
      rw [hl, div_pow, mul_pow, hs2]; field_simp; ring
    rw [this]
    calc exp (1 / 8) ≤ exp 1 := exp_le_exp.2 (by norm_num)
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  set c : ℝ := 1 + (⌈p⌉₊).factorial with hc
  have hpt : ∀ q : ℝ, ‖q‖ₑ ^ p ≤ ENNReal.ofReal ((4 * s) ^ p * c) *
      (ENNReal.ofReal (exp (l * q)) + ENNReal.ofReal (exp (-l * q))) := by
    intro q
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq : |q| = 4 * s * (l * |q|) := by have : s ≠ 0 := hpos.ne'; rw [hl]; field_simp
    have h1 := rpow_le_mul_exp (mul_nonneg hl0.le (abs_nonneg q)) hp.le
    have h2 : exp (l * |q|) ≤ exp (l * q) + exp (-l * q) := by
      rcases abs_choice q with h | h <;> rw [h] <;> [skip; rw [mul_neg, ← neg_mul]] <;>
        linarith [exp_pos (l * q), exp_pos (-l * q)]
    rw [hq, Real.mul_rpow (by positivity) (by positivity), mul_assoc]
    gcongr
    calc (l * |q|) ^ p ≤ c * exp (l * |q|) := h1
      _ ≤ c * (exp (l * q) + exp (-l * q)) := by gcongr
  calc ∫⁻ z, ‖∑ i, τ i * (z i ^ 2 - 1)‖ₑ ^ p ∂Measure.pi (fun _ : Fin m => gaussianReal 0 1)
      ≤ ∫⁻ z, ENNReal.ofReal ((4 * s) ^ p * c) *
          (ENNReal.ofReal (exp (l * ∑ i, τ i * (z i ^ 2 - 1))) +
            ENNReal.ofReal (exp (-l * ∑ i, τ i * (z i ^ 2 - 1)))) ∂Measure.pi (fun _ : Fin m => gaussianReal 0 1) :=
        lintegral_mono fun z => hpt _
    _ = ENNReal.ofReal ((4 * s) ^ p * c) *
          (∫⁻ z, ENNReal.ofReal (exp (l * ∑ i, τ i * (z i ^ 2 - 1))) ∂Measure.pi (fun _ : Fin m => gaussianReal 0 1) +
            ∫⁻ z, ENNReal.ofReal (exp (-l * ∑ i, τ i * (z i ^ 2 - 1))) ∂Measure.pi (fun _ : Fin m => gaussianReal 0 1)) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
    _ ≤ ENNReal.ofReal ((4 * s) ^ p * c) * (ENNReal.ofReal 3 + ENNReal.ofReal 3) := by
        gcongr
        · exact (lintegral_exp_weightedChiSq_le τ hlτ).trans (ENNReal.ofReal_le_ofReal hexp)
        · refine (lintegral_exp_weightedChiSq_le τ hlτ').trans (ENNReal.ofReal_le_ofReal ?_)
          rwa [neg_sq]
    _ = ENNReal.ofReal (chaosConst p) * ENNReal.ofReal s ^ p := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hpos.le hp.le, ← ENNReal.ofReal_mul (by unfold chaosConst; positivity)]
        congr 1
        rw [chaosConst, Real.mul_rpow (by norm_num) hpos.le]; ring

/-- **Moments of the second Gaussian chaos**: for `X ~ N(0,S)`, `S` PSD, `M` symmetric and `p > 0`,
`E|XᵀMX - tr(MS)|ᵖ ≤ K(p) (√(2 tr(MSMS)))ᵖ` with `K(p) = chaosConst p = 6 · 4ᵖ · (1 + ⌈p⌉!)`. -/
theorem lintegral_enorm_quadForm_sub_rpow_le {n : ℕ} (S M : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (hM : Mᵀ = M) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖quadForm M x - (M * S).trace‖ₑ ^ p ∂multivariateGaussian 0 S ≤
      ENNReal.ofReal (chaosConst p) * ENNReal.ofReal (√(2 * (M * S * M * S).trace)) ^ p := by
  obtain ⟨τ, hlaw, -, -, -, hsq⟩ := exists_weights_quadForm S M hS hM
  have hf : Measurable fun y : ℝ => ‖y‖ₑ ^ p := by fun_prop
  have htr : (M * S * M * S).trace = ∑ i, τ i ^ 2 := by rw [hsq, sq]; simp only [Matrix.mul_assoc]
  rw [htr, ← lintegral_map (f := fun y : ℝ => ‖y‖ₑ ^ p) hf (by fun_prop), hlaw, lintegral_map hf (by fun_prop)]
  exact lintegral_enorm_weightedChiSq_rpow_le τ hp

/-- Form of `lintegral_enorm_quadForm_sub_rpow_le` quantified over dimension, covariance and matrix (the shape of a
`ChaosMoment p K` hypothesis, with `K = chaosConst p`). -/
theorem chaosMoment_bound {p : ℝ} (hp : 0 < p) :
    ∀ (k : ℕ) (S M : Matrix (Fin k) (Fin k) ℝ), S.PosSemidef → Mᵀ = M →
      ∫⁻ x, ‖quadForm M x - (M * S).trace‖ₑ ^ p ∂multivariateGaussian 0 S ≤
        ENNReal.ofReal (chaosConst p) * ENNReal.ofReal (√(2 * (M * S * M * S).trace)) ^ p :=
  fun _ S M hS hM => lintegral_enorm_quadForm_sub_rpow_le S M hS hM hp

end AsymptoticStats
