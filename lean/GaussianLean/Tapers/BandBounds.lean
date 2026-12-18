import GaussianLean.Tapers.Decay

/-!
# Band bounds for local-polynomial-reproduction trigonometric sums

General library (namespace `GaussianLean.Taper`) for `gd-lem:high`, `gd-eq:low` and `lem:quL2` of the supplement
(`sec:tv-lpr`, `sec:tv-band`). Ambient space: a finite-dimensional real inner product space `V`, `d = finrank ℝ V`.

Main results:
* `schur_test_lintegral`, `schur_test`: **Schur's test** for integral kernels on σ-finite measure spaces,
  `‖∫ K(·,y) g(y) dν(y)‖₂² ≤ A B ‖g‖₂²` when `sup_x ∫|K(x,·)| ≤ A`, `sup_y ∫|K(·,y)| ≤ B`.
* `integral_sq_angFT_mul_exp`: `∫ |𝓕ψ|² e^{i⟨y,ω⟩} dω = (2π)^d ∫ conj ψ(x) ψ(x-y) dx`, vanishing for `|y| > 2r`
  when `ψ` vanishes outside `B(0,r)` (`autocorr_eq_zero`).
* `exists_bump_angFT_ge`: a taper `η` vanishing outside `B(0,1/2)` with `|𝓕η|² ≥ c₀ > 0` on `B̄(0,b)`.
* `trigSum_band_le` (**local large sieve**): `∫_{|ω|≤ϱ} |∑_j a_j e^{i⟨t_j,ω⟩}|² ≤ C₁ ϱ^d N ∑|a_j|²` when every
  `t_j` has at most `N` neighbours within `C₂/ϱ`.
* `IsLPRWeights`: conditions (W1)–(W4); `lprM` is `𝓜g`; `lprM_band_le`: `gd-lem:high`(a),
  `∫_{|ω|≤ϱ} |𝓜g|² ≤ C C_W (1+ϱh)^d ‖g‖₂²`.
* `lintegral_tail_le_tsum`, `lintegral_tail_le_dyadic`, `lintegral_tail_le_dyadic_any`: dyadic shell summation
  (`gd-lem:high`(b)), with `dyadicSum d β = ∑ (i+1)² 2^{i(d-2β)} < ∞` for `2β > d` (`summable_dyadic`);
  `tail_case_i`, `tail_case_ii`, `tail_case_iii`, `tail_case_iv`: the four cases of `gd-lem:high`(b) for any
  continuous `F` with the band bound of (a) (in `ℝ≥0∞`-valued lintegrals).
* `norm_exp_sub_taylor_le`: `|e^{iθ} - ∑_{k<n} (iθ)^k/k!| ≤ (n+2)|θ|^n`;
  `IsLPRWeights.norm_sum_exp_sub_le` (pointwise) and `IsLPRWeights.norm_lprM_sub_angFT_le` (**`gd-eq:low`**):
  `|𝓜g(ω) - 𝓕g(ω)| ≤ ‖g‖₁ min{C_W+1, C_W(m+3)(C_W h|ω|)^{m+1}}`.
* `integral_angFT_mul_exp_neg` (angular Fourier inversion), `lprErr_eq_integral`, `IsLPRWeights.norm_lprErr_le`,
  `IsLPRWeights.lprErr_eq_zero` (the kernel `E(x,y)`), `IsCTaper.angFT_conv`, `IsLPRWeights.angFT_lprF`
  (`𝓕(ψ * ν) = 𝓕ψ (𝓜g - 𝓕g)`), and **`lprM_sub_angFT_band_le`** (`lem:quL2`):
  `∫_{|ω|≤Ω} |𝓜g - 𝓕g|² ≤ C (hΩ)^{2m+2} ‖g‖₂²` for `Ωh ≤ 1`, `K₁` compact, `g ∈ L¹ ∩ L²` vanishing off `K₁`.

Formulation choices: (W3) is stated as reproduction of `x`-centred homogeneous polynomials `A(t-x,…,t-x)`
(continuous multilinear `A`, degree `≤ m`), equivalent to reproduction of all polynomials of degree `≤ m`.
Constants are explicit or existential but uniform over the weight family (depending only on `d`, `C_W`, `m`).
-/

noncomputable section
universe u
open MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace ENNReal
set_option linter.unusedSectionVars false
namespace GaussianLean.Taper

section Schur
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- Pointwise Cauchy–Schwarz: `(∫ k f)^2 ≤ (∫ k)(∫ k f^2)` for nonnegative extended reals. -/
theorem lintegral_mul_sq_le (k f : Y → ℝ≥0∞) (hk : AEMeasurable k ν) (hf : AEMeasurable f ν) :
    (∫⁻ y, k y * f y ∂ν) ^ 2 ≤ (∫⁻ y, k y ∂ν) * ∫⁻ y, k y * f y ^ 2 ∂ν := by
  have hpq : (2:ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq (f := fun y => k y ^ (1/2:ℝ))
    (g := fun y => k y ^ (1/2:ℝ) * f y) (hk.pow_const _) ((hk.pow_const _).mul hf)
  have e1 : ∀ y, (k y ^ (1/2:ℝ)) ^ (2:ℝ) = k y := fun y => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e2 : ∀ y, (k y ^ (1/2:ℝ) * f y) ^ (2:ℝ) = k y * f y ^ 2 := fun y => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e1, ← ENNReal.rpow_natCast]; norm_num
  have e3 : ∀ y, ((fun y => k y ^ (1/2:ℝ)) * fun y => k y ^ (1/2:ℝ) * f y) y = k y * f y := fun y => by
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  simp only [e1, e2, e3] at h
  calc (∫⁻ y, k y * f y ∂ν) ^ 2
      ≤ ((∫⁻ y, k y ∂ν) ^ (1/2:ℝ) * (∫⁻ y, k y * f y ^ 2 ∂ν) ^ (1/2:ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]; norm_num

/-- **Schur's test**, `ℝ≥0∞` form. -/
theorem schur_test_lintegral [SFinite μ] [SFinite ν] (K : X → Y → ℝ≥0∞) (g : Y → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K))
    (hg : AEMeasurable g ν) {A B : ℝ≥0∞}
    (hA : ∀ x, ∫⁻ y, K x y ∂ν ≤ A) (hB : ∀ y, ∫⁻ x, K x y ∂μ ≤ B) :
    ∫⁻ x, (∫⁻ y, K x y * g y ∂ν) ^ 2 ∂μ ≤ A * B * ∫⁻ y, g y ^ 2 ∂ν := by
  calc ∫⁻ x, (∫⁻ y, K x y * g y ∂ν) ^ 2 ∂μ
      ≤ ∫⁻ x, A * ∫⁻ y, K x y * g y ^ 2 ∂ν ∂μ := by
        refine lintegral_mono fun x => (lintegral_mul_sq_le _ _ (hK.of_uncurry_left).aemeasurable hg).trans ?_
        gcongr; exact hA x
    _ = A * ∫⁻ y, (∫⁻ x, K x y ∂μ) * g y ^ 2 ∂ν := by
        have hm : AEMeasurable (Function.uncurry fun x y => K x y * g y ^ 2) (μ.prod ν) :=
          hK.aemeasurable.mul ((hg.pow_const 2).comp_snd)
        have hm2 : AEMeasurable (fun x => ∫⁻ y, K x y * g y ^ 2 ∂ν) μ := hm.lintegral_prod_right'
        rw [lintegral_const_mul'' _ hm2, lintegral_lintegral_swap hm]
        congr 1
        refine lintegral_congr fun y => ?_
        exact lintegral_mul_const _ hK.of_uncurry_right
    _ ≤ A * ∫⁻ y, B * g y ^ 2 ∂ν := by gcongr with y; exact hB y
    _ = A * B * ∫⁻ y, g y ^ 2 ∂ν := by rw [lintegral_const_mul'' _ (hg.pow_const 2), mul_assoc]


/-- **Schur's test** for integral operators: if `∫ |K(x,y)| dν(y) ≤ A` for every `x` and
`∫ |K(x,y)| dμ(x) ≤ B` for every `y`, then `‖∫ K(·,y) g(y) dν(y)‖₂² ≤ A B ‖g‖₂²`. -/
theorem schur_test [SFinite μ] [SFinite ν] (K : X → Y → ℂ) (g : Y → ℂ)
    (hK : Measurable (Function.uncurry K)) (hg : MemLp g 2 ν) {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ x, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ ENNReal.ofReal A) (hB : ∀ y, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ ENNReal.ofReal B) :
    ∫ x, ‖∫ y, K x y * g y ∂ν‖ ^ 2 ∂μ ≤ A * B * ∫ y, ‖g y‖ ^ 2 ∂ν := by
  have hL := schur_test_lintegral (μ := μ) (ν := ν) (fun x y => ‖K x y‖ₑ) (fun y => ‖g y‖ₑ)
    (by exact hK.eNorm) hg.aestronglyMeasurable.eNorm hA hB
  have hg2 : Integrable (fun y => ‖g y‖ ^ 2) ν := hg.integrable_norm_pow (by norm_num)
  have hgL : ∫ y, ‖g y‖ ^ 2 ∂ν = (∫⁻ y, ‖g y‖ₑ ^ 2 ∂ν).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => by positivity)
      hg2.1]
    congr 1; refine lintegral_congr fun y => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hgfin : ∫⁻ y, ‖g y‖ₑ ^ 2 ∂ν ≠ ⊤ := by
    have := hg2.2; rw [hasFiniteIntegral_iff_eNorm] at this
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) this)
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  by_cases hi : Integrable (fun x => ‖∫ y, K x y * g y ∂ν‖ ^ 2) μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => by positivity) hi.1,
      hgL]
    calc (∫⁻ x, ENNReal.ofReal (‖∫ y, K x y * g y ∂ν‖ ^ 2) ∂μ).toReal
        ≤ (ENNReal.ofReal A * ENNReal.ofReal B * ∫⁻ y, ‖g y‖ₑ ^ 2 ∂ν).toReal := by
          refine ENNReal.toReal_mono (by finiteness) (le_trans ?_ hL)
          refine lintegral_mono fun x => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          gcongr
          refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
          simp [eNorm_mul]
      _ = A * B * (∫⁻ y, ‖g y‖ₑ ^ 2 ∂ν).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0,
            ENNReal.toReal_ofReal hB0]
  · rw [integral_undef hi]
    exact mul_nonneg (mul_nonneg hA0 hB0) (integral_nonneg fun _ => by positivity)

end Schur

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Translation: `𝓕(ψ(· - y))(ω) = e^{i⟨y,ω⟩} 𝓕ψ(ω)`. -/
theorem angFT_translate (ψ : V → ℂ) (y ω : V) :
    angFT (fun x => ψ (x - y)) ω = Complex.exp (((⟪y, ω⟫ : ℝ) : ℂ) * I) * angFT ψ ω := by
  unfold angFT
  rw [← integral_const_mul]
  rw [← integral_sub_right_eq_self (fun x => Complex.exp (((⟪y, ω⟫ : ℝ) : ℂ) * I) *
    (Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * ψ x)) y]
  congr 1; ext x
  rw [← mul_assoc, ← Complex.exp_add, inner_sub_left]
  congr 2; push_cast; ring

theorem IsCTaper.translate {ψ : V → ℂ} (hψ : IsCTaper ψ) (y : V) : IsCTaper (fun x => ψ (x - y)) where
  smooth := hψ.smooth.comp (contDiff_id.sub contDiff_const)
  compact := hψ.compact.comp_homeomorph (Homeomorph.subRight y)

/-- `‖𝓕ψ‖²` is integrable for a taper. -/
theorem IsCTaper.integrable_sq_angFT {ψ : V → ℂ} (hψ : IsCTaper ψ) :
    Integrable (fun ω => ‖angFT ψ ω‖ ^ 2) := by
  simpa using hψ.rapidDecay.integrable_weight_sq hψ.continuous_angFT 0

/-- **The autocorrelation identity**: `∫ |𝓕ψ(ω)|² e^{i⟨y,ω⟩} dω = (2π)^d ∫ conj ψ(x) ψ(x-y) dx`. -/
theorem integral_sq_angFT_mul_exp {ψ : V → ℂ} (hψ : IsCTaper ψ) (y : V) :
    ∫ ω, ((‖angFT ψ ω‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((⟪y, ω⟫ : ℝ) : ℂ) * I) =
      ((2 * Real.pi) ^ Module.finrank ℝ V : ℝ) * ∫ x, (starRingEnd ℂ) (ψ x) * ψ (x - y) := by
  have h := angFT_plancherel hψ.toSchwartz (hψ.translate y).toSchwartz
  simp only [IsCTaper.coe_toSchwartz, angFT_translate] at h
  rw [← h]
  congr 1; ext ω
  push_cast
  rw [← Complex.conj_mul']
  ring

/-- `|∫ conj ψ(x) ψ(x-y) dx| ≤ ∫ |ψ|²`. -/
theorem norm_autocorr_le {ψ : V → ℂ} (hψ : IsCTaper ψ) (y : V) :
    ‖∫ x, (starRingEnd ℂ) (ψ x) * ψ (x - y)‖ ≤ ∫ x, ‖ψ x‖ ^ 2 := by
  have hc : Continuous ψ := hψ.smooth.continuous
  have hi : Integrable (fun x => ‖ψ x‖ ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hψ.compact.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp))
  have hi' : Integrable (fun x => ‖ψ (x - y)‖ ^ 2) := hi.comp_sub_right y
  calc ‖∫ x, (starRingEnd ℂ) (ψ x) * ψ (x - y)‖ ≤ ∫ x, ‖(starRingEnd ℂ) (ψ x) * ψ (x - y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, (‖ψ x‖ ^ 2 + ‖ψ (x - y)‖ ^ 2) / 2 := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((hi.add hi').div_const 2) (Filter.Eventually.of_forall fun x => ?_)
        simp only [norm_mul, Complex.norm_conj]
        nlinarith [sq_nonneg (‖ψ x‖ - ‖ψ (x - y)‖)]
    _ = ∫ x, ‖ψ x‖ ^ 2 := by
        rw [integral_div, integral_add hi hi', integral_sub_right_eq_self (fun x => ‖ψ x‖ ^ 2) y]
        ring

/-- The autocorrelation vanishes beyond twice the support radius. -/
theorem autocorr_eq_zero {ψ : V → ℂ} {r : ℝ} (hsupp : ∀ x, r < ‖x‖ → ψ x = 0) {y : V}
    (hy : 2 * r < ‖y‖) : ∫ x, (starRingEnd ℂ) (ψ x) * ψ (x - y) = 0 := by
  have : ∀ x, (starRingEnd ℂ) (ψ x) * ψ (x - y) = 0 := by
    intro x
    by_cases hx : r < ‖x‖
    · simp [hsupp x hx]
    · have : r < ‖x - y‖ := by
        have := norm_sub_norm_le y x
        rw [← norm_neg (x - y), neg_sub]; linarith
      simp [hsupp _ this]
  simp [this]


section TrigSum
variable {ι : Type*}

/-- A trigonometric sum `p(ω) = ∑_{j ∈ S} a_j e^{i⟨t_j, ω⟩}`. -/
def trigSum (S : Finset ι) (a : ι → ℂ) (t : ι → V) (ω : V) : ℂ :=
  ∑ j ∈ S, a j * Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I)

theorem norm_exp_inner_I (x ω : V) : ‖Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem continuous_trigSum (S : Finset ι) (a : ι → ℂ) (t : ι → V) : Continuous (trigSum S a t) := by
  unfold trigSum
  fun_prop

theorem norm_trigSum_le (S : Finset ι) (a : ι → ℂ) (t : ι → V) (ω : V) :
    ‖trigSum S a t ω‖ ≤ ∑ j ∈ S, ‖a j‖ := by
  unfold trigSum
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [norm_mul, norm_exp_inner_I, mul_one]

/-- Expansion of `|p(ω)|²` as a double sum. -/
theorem sq_norm_trigSum (S : Finset ι) (a : ι → ℂ) (t : ι → V) (ω : V) :
    ((‖trigSum S a t ω‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ S, ∑ j' ∈ S,
      a j * (starRingEnd ℂ) (a j') * Complex.exp (((⟪t j - t j', ω⟫ : ℝ) : ℂ) * I) := by
  push_cast
  rw [← Complex.mul_conj']
  unfold trigSum
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [map_mul, ← Complex.exp_conj]
  have : Complex.exp (((⟪t j - t j', ω⟫ : ℝ) : ℂ) * I) = Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I) *
      Complex.exp ((starRingEnd ℂ) (((⟪t j', ω⟫ : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I, inner_sub_left]
    congr 1; push_cast; ring
  rw [this]; ring

/-- **Weighted trigonometric-sum bound**: `∫ |𝓕ψ|² |p|² ≤ (2π)^d ‖ψ‖₂² ∑_{|t_j - t_j'| ≤ 2r} |a_j||a_j'|`
for a taper `ψ` vanishing outside the ball of radius `r`. -/
theorem integral_sq_angFT_mul_sq_trigSum_le {ψ : V → ℂ} (hψ : IsCTaper ψ) {r : ℝ}
    (hsupp : ∀ x, r < ‖x‖ → ψ x = 0) (S : Finset ι) (a : ι → ℂ) (t : ι → V) :
    ∫ ω, ‖angFT ψ ω‖ ^ 2 * ‖trigSum S a t ω‖ ^ 2 ≤
      (2 * Real.pi) ^ Module.finrank ℝ V * (∫ x, ‖ψ x‖ ^ 2) *
        ∑ j ∈ S, ∑ j' ∈ S, if ‖t j - t j'‖ ≤ 2 * r then ‖a j‖ * ‖a j'‖ else 0 := by
  have hF := hψ.integrable_sq_angFT
  have hint : ∀ y : V, Integrable (fun ω => ((‖angFT ψ ω‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (((⟪y, ω⟫ : ℝ) : ℂ) * I)) := fun y =>
    hF.ofReal.mul_bdd (c := 1) (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)).mul continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => (norm_exp_inner_I y ω).le)
  have hL : ((∫ ω, ‖angFT ψ ω‖ ^ 2 * ‖trigSum S a t ω‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ S, ∑ j' ∈ S, a j * (starRingEnd ℂ) (a j') *
      (((2 * Real.pi) ^ Module.finrank ℝ V : ℝ) * ∫ x, (starRingEnd ℂ) (ψ x) * ψ (x - (t j - t j'))) := by
    rw [← integral_complex_ofReal]
    have : ∀ ω, (((‖angFT ψ ω‖ ^ 2 * ‖trigSum S a t ω‖ ^ 2 : ℝ)) : ℂ) = ∑ j ∈ S, ∑ j' ∈ S,
        a j * (starRingEnd ℂ) (a j') * (((‖angFT ψ ω‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (((⟪t j - t j', ω⟫ : ℝ) : ℂ) * I)) := fun ω => by
      rw [Complex.ofReal_mul, sq_norm_trigSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      ring
    simp_rw [this]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => (hint _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun j' _ => (hint _).const_mul _]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [integral_const_mul, integral_sq_angFT_mul_exp hψ]
  have hLn : (∫ ω, ‖angFT ψ ω‖ ^ 2 * ‖trigSum S a t ω‖ ^ 2) ≤
      ‖((∫ ω, ‖angFT ψ ω‖ ^ 2 * ‖trigSum S a t ω‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]; exact Real.le_norm_self _
  refine hLn.trans ?_
  rw [hL, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j' _ => ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  split_ifs with h
  · have := norm_autocorr_le hψ (t j - t j')
    have : 0 ≤ ‖a j‖ * ‖a j'‖ := by positivity
    calc ‖a j‖ * ‖a j'‖ * ((2 * Real.pi) ^ Module.finrank ℝ V *
          ‖∫ x, (starRingEnd ℂ) (ψ x) * ψ (x - (t j - t j'))‖)
        ≤ ‖a j‖ * ‖a j'‖ * ((2 * Real.pi) ^ Module.finrank ℝ V * ∫ x, ‖ψ x‖ ^ 2) := by gcongr
      _ = _ := by ring
  · rw [autocorr_eq_zero hsupp (not_le.1 h)]; simp

/-- **Combinatorial step**: `∑_{j,j' close} |a_j||a_j'| ≤ N ∑ |a_j|²` if every `j` has at most `N`
close neighbours (closeness `‖t_j - t_j'‖ ≤ δ`). -/
theorem sum_close_le (S : Finset ι) (a : ι → ℂ) (t : ι → V) (δ N : ℝ)
    (hN : ∀ j ∈ S, ((S.filter fun j' => ‖t j - t j'‖ ≤ δ).card : ℝ) ≤ N) :
    ∑ j ∈ S, ∑ j' ∈ S, (if ‖t j - t j'‖ ≤ δ then ‖a j‖ * ‖a j'‖ else 0) ≤ N * ∑ j ∈ S, ‖a j‖ ^ 2 := by
  have key : ∀ j j', (if ‖t j - t j'‖ ≤ δ then ‖a j‖ * ‖a j'‖ else 0) ≤
      (if ‖t j - t j'‖ ≤ δ then ‖a j‖ ^ 2 / 2 else 0) + (if ‖t j' - t j‖ ≤ δ then ‖a j'‖ ^ 2 / 2 else 0) := by
    intro j j'
    rw [norm_sub_rev (t j') (t j)]
    split_ifs
    · nlinarith [sq_nonneg (‖a j‖ - ‖a j'‖)]
    · simp
  have hcount : ∀ j ∈ S, ∑ j' ∈ S, (if ‖t j - t j'‖ ≤ δ then ‖a j‖ ^ 2 / 2 else 0) ≤
      N * (‖a j‖ ^ 2 / 2) := by
    intro j hj
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    gcongr; exact hN j hj
  calc _ ≤ ∑ j ∈ S, ∑ j' ∈ S, ((if ‖t j - t j'‖ ≤ δ then ‖a j‖ ^ 2 / 2 else 0) +
        (if ‖t j' - t j‖ ≤ δ then ‖a j'‖ ^ 2 / 2 else 0)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => key j j'
    _ = ∑ j ∈ S, ∑ j' ∈ S, (if ‖t j - t j'‖ ≤ δ then ‖a j‖ ^ 2 / 2 else 0) +
        ∑ j' ∈ S, ∑ j ∈ S, (if ‖t j' - t j‖ ≤ δ then ‖a j'‖ ^ 2 / 2 else 0) := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
    _ ≤ ∑ j ∈ S, N * (‖a j‖ ^ 2 / 2) + ∑ j ∈ S, N * (‖a j‖ ^ 2 / 2) := by
        gcongr with j hj j hj <;> exact hcount j hj
    _ = N * ∑ j ∈ S, ‖a j‖ ^ 2 := by rw [← Finset.mul_sum, ← Finset.sum_div]; ring

/-- **Local `L²` bound for trigonometric sums** (the core of `gd-lem:high`(a)): for a taper `ψ`
vanishing outside `B(0,r)` with `|𝓕ψ|² ≥ c₀` on `B̄(0,B)`, and at most `N` points `t_{j'}` within
`2r` of each `t_j`, `c₀ ∫_{|ω| ≤ B} |p|² ≤ (2π)^d ‖ψ‖₂² N ∑ |a_j|²`. -/
theorem trigSum_closedBall_le {ψ : V → ℂ} (hψ : IsCTaper ψ) {r : ℝ}
    (hsupp : ∀ x, r < ‖x‖ → ψ x = 0) {c₀ B : ℝ} (hlow : ∀ ω, ‖ω‖ ≤ B → c₀ ≤ ‖angFT ψ ω‖ ^ 2)
    (S : Finset ι) (a : ι → ℂ) (t : ι → V) (N : ℝ)
    (hN : ∀ j ∈ S, ((S.filter fun j' => ‖t j - t j'‖ ≤ 2 * r).card : ℝ) ≤ N) :
    c₀ * ∫ ω in Metric.closedBall (0 : V) B, ‖trigSum S a t ω‖ ^ 2 ≤
      (2 * Real.pi) ^ Module.finrank ℝ V * (∫ x, ‖ψ x‖ ^ 2) * N * ∑ j ∈ S, ‖a j‖ ^ 2 := by
  have hc := continuous_trigSum S a t
  have hF := hψ.integrable_sq_angFT
  have hi2 : Integrable (fun ω => ‖angFT ψ ω‖ ^ 2 * ‖trigSum S a t ω‖ ^ 2) :=
    hF.mul_bdd (c := (∑ j ∈ S, ‖a j‖) ^ 2) (by fun_prop) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_trigSum_le S a t ω) 2)
  have hball : IntegrableOn (fun ω => ‖trigSum S a t ω‖ ^ 2) (Metric.closedBall (0 : V) B) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall 0 B)
      (by fun_prop : Continuous fun ω => ‖trigSum S a t ω‖ ^ 2).continuousOn
  calc c₀ * ∫ ω in Metric.closedBall (0 : V) B, ‖trigSum S a t ω‖ ^ 2
      = ∫ ω in Metric.closedBall (0 : V) B, c₀ * ‖trigSum S a t ω‖ ^ 2 := (integral_const_mul _ _).symm
    _ ≤ ∫ ω in Metric.closedBall (0 : V) B, ‖angFT ψ ω‖ ^ 2 * ‖trigSum S a t ω‖ ^ 2 := by
        refine setIntegral_mono_on (hball.const_mul _) hi2.integrableOn measurableSet_closedBall
          fun ω hω => ?_
        gcongr
        exact hlow ω (by simpa using hω)
    _ ≤ ∫ ω, ‖angFT ψ ω‖ ^ 2 * ‖trigSum S a t ω‖ ^ 2 :=
        setIntegral_le_integral hi2 (Filter.Eventually.of_forall fun _ => by positivity)
    _ ≤ (2 * Real.pi) ^ Module.finrank ℝ V * (∫ x, ‖ψ x‖ ^ 2) *
        ∑ j ∈ S, ∑ j' ∈ S, (if ‖t j - t j'‖ ≤ 2 * r then ‖a j‖ * ‖a j'‖ else 0) :=
        integral_sq_angFT_mul_sq_trigSum_le hψ hsupp S a t
    _ ≤ (2 * Real.pi) ^ Module.finrank ℝ V * (∫ x, ‖ψ x‖ ^ 2) * (N * ∑ j ∈ S, ‖a j‖ ^ 2) := by
        exact mul_le_mul_of_nonneg_left (sum_close_le S a t _ N hN)
          (mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity))
    _ = _ := by ring

end TrigSum


section Scaling

/-- The `L¹`-normalized dilation `ψ_s(x) = s^d ψ(s x)`. -/
def dilate (s : ℝ) (ψ : V → ℂ) : V → ℂ := fun x => ((s ^ Module.finrank ℝ V : ℝ) : ℂ) * ψ (s • x)

theorem IsCTaper.dilate {ψ : V → ℂ} (hψ : IsCTaper ψ) {s : ℝ} (hs : s ≠ 0) : IsCTaper (dilate s ψ) where
  smooth := contDiff_const.mul (hψ.smooth.comp (contDiff_const_smul s))
  compact := (hψ.compact.comp_smul hs).mul_left

theorem angFT_dilate (ψ : V → ℂ) {s : ℝ} (hs : 0 < s) (ω : V) :
    angFT (dilate s ψ) ω = angFT ψ (s⁻¹ • ω) := by
  unfold angFT dilate
  have h := Measure.integral_comp_smul (μ := (volume : Measure V))
    (fun z => Complex.exp (((⟪z, s⁻¹ • ω⟫ : ℝ) : ℂ) * I) * ψ z) s
  have hs' : (s ^ Module.finrank ℝ V) ≠ 0 := pow_ne_zero _ hs.ne'
  rw [abs_of_pos (inv_pos.2 (pow_pos hs _))] at h
  calc ∫ x, Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * (((s ^ Module.finrank ℝ V : ℝ) : ℂ) * ψ (s • x))
      = ∫ x, ((s ^ Module.finrank ℝ V : ℝ) : ℂ) *
          (Complex.exp (((⟪s • x, s⁻¹ • ω⟫ : ℝ) : ℂ) * I) * ψ (s • x)) := by
        congr 1; ext x
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc s, mul_inv_cancel₀ hs.ne', one_mul]
        ring
    _ = ((s ^ Module.finrank ℝ V : ℝ) : ℂ) * ((s ^ Module.finrank ℝ V)⁻¹ •
          ∫ x, Complex.exp (((⟪x, s⁻¹ • ω⟫ : ℝ) : ℂ) * I) * ψ x) := by rw [integral_const_mul, h]
    _ = _ := by
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs',
          Complex.ofReal_one, one_mul]

theorem integral_sq_dilate (ψ : V → ℂ) {s : ℝ} (hs : 0 < s) :
    ∫ x, ‖dilate s ψ x‖ ^ 2 = s ^ Module.finrank ℝ V * ∫ x, ‖ψ x‖ ^ 2 := by
  unfold dilate
  have h := Measure.integral_comp_smul (μ := (volume : Measure V)) (fun z => ‖ψ z‖ ^ 2) s
  rw [abs_of_pos (inv_pos.2 (pow_pos hs _)), smul_eq_mul] at h
  have hs' : (s ^ Module.finrank ℝ V) ≠ 0 := pow_ne_zero _ hs.ne'
  simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hs.le _), mul_pow]
  rw [integral_const_mul, h]
  field_simp

theorem dilate_eq_zero {ψ : V → ℂ} {r : ℝ} (hsupp : ∀ x, r < ‖x‖ → ψ x = 0) {s : ℝ} (hs : 0 < s)
    (x : V) (hx : r / s < ‖x‖) : dilate s ψ x = 0 := by
  unfold dilate
  rw [hsupp (s • x) (by rw [norm_smul, Real.norm_of_nonneg hs.le]; rwa [div_lt_iff₀' hs] at hx),
    mul_zero]

/-- **A bump with Fourier transform bounded below near `0`**: a taper `η` vanishing outside
`B(0,1/2)` with `|𝓕η|² ≥ c₀ > 0` on `B̄(0,b)`, `b > 0`. -/
theorem exists_bump_angFT_ge :
    ∃ η : V → ℂ, IsCTaper η ∧ (∀ x, (1 / 2 : ℝ) < ‖x‖ → η x = 0) ∧
      ∃ b > 0, ∃ c₀ > 0, ∀ ω : V, ‖ω‖ ≤ b → c₀ ≤ ‖angFT η ω‖ ^ 2 := by
  obtain ⟨χ, hχ, hsupp, -, -, hint⟩ := exists_taper (0 : V) (r := 1 / 2) (by norm_num)
  have hc := hχ.cplx
  refine ⟨cplx χ, hc, fun x hx => ?_, ?_⟩
  · have : x ∉ tsupport χ := fun h => by
      have := hsupp h; rw [Metric.mem_ball, dist_zero_right] at this; linarith
    simp [cplx, image_eq_zero_of_notMem_tsupport this]
  have h0 : angFT (cplx χ) 0 = ((∫ x, χ x : ℝ) : ℂ) := by
    unfold angFT cplx; simp [integral_complex_ofReal]
  have hpos : 0 < ‖angFT (cplx χ) 0‖ := by
    rw [h0, Complex.norm_real, Real.norm_of_nonneg hint.le]; exact hint
  have hev : ∀ᶠ ζ in nhds (0 : V), ‖angFT (cplx χ) 0‖ / 2 < ‖angFT (cplx χ) ζ‖ :=
    continuousAt_const.eventually_lt hc.continuous_angFT.norm.continuousAt (by linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r / 2, by positivity, (‖angFT (cplx χ) 0‖ / 2) ^ 2, by positivity, fun ω hω => ?_⟩
  have : ω ∈ Metric.ball (0 : V) r := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  exact pow_le_pow_left₀ (by positivity) (hball ω this).le 2

/-- **Local `L²` bound for trigonometric sums (local large sieve)**: there are `C₁ ≥ 0`, `C₂ > 0`
depending only on the space such that, for every `ϱ > 0`, if each `t_j` has at most `N` points `t_{j'}`
(`j' ∈ S`) within distance `C₂/ϱ`, then `∫_{|ω| ≤ ϱ} |∑_{j∈S} a_j e^{i⟨t_j,ω⟩}|² ≤ C₁ ϱ^d N ∑ |a_j|²`. -/
theorem trigSum_band_le : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ {ι : Type u} (S : Finset ι) (a : ι → ℂ) (t : ι → V) {ϱ : ℝ}, 0 < ϱ → ∀ N : ℝ,
      (∀ j ∈ S, ((S.filter fun j' => ‖t j - t j'‖ ≤ C₂ / ϱ).card : ℝ) ≤ N) →
      ∫ ω in Metric.closedBall (0 : V) ϱ, ‖trigSum S a t ω‖ ^ 2 ≤
        C₁ * ϱ ^ Module.finrank ℝ V * N * ∑ j ∈ S, ‖a j‖ ^ 2 := by
  obtain ⟨η, hη, hsupp, b, hb, c₀, hc₀, hlow⟩ := exists_bump_angFT_ge (V := V)
  set d := Module.finrank ℝ V
  have hI : 0 ≤ ∫ x, ‖η x‖ ^ 2 := integral_nonneg fun _ => by positivity
  refine ⟨(2 * Real.pi) ^ d * (∫ x, ‖η x‖ ^ 2) / (c₀ * b ^ d), by positivity, b, hb,
    fun S a t ϱ hϱ N hN => ?_⟩
  set s := ϱ / b with hs_def
  have hs : 0 < s := div_pos hϱ hb
  have hψ := hη.dilate hs.ne'
  have hsupp' : ∀ x, (1 / 2) / s < ‖x‖ → dilate s η x = 0 := fun x hx => dilate_eq_zero hsupp hs x hx
  have hlow' : ∀ ω : V, ‖ω‖ ≤ ϱ → c₀ ≤ ‖angFT (dilate s η) ω‖ ^ 2 := by
    intro ω hω
    rw [angFT_dilate η hs]
    refine hlow _ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), hs_def, inv_div]
    calc b / ϱ * ‖ω‖ ≤ b / ϱ * ϱ := by gcongr
      _ = b := by field_simp
  have h2r : 2 * ((1 / 2) / s) = b / ϱ := by rw [hs_def]; field_simp
  have key := trigSum_closedBall_le hψ hsupp' hlow' S a t N (by rw [h2r]; exact hN)
  rw [integral_sq_dilate η hs] at key
  have hsd : s ^ d = ϱ ^ d / b ^ d := by rw [hs_def, div_pow]
  rw [hsd] at key
  rw [← mul_le_mul_iff_of_pos_left hc₀]
  calc c₀ * ∫ ω in Metric.closedBall (0 : V) ϱ, ‖trigSum S a t ω‖ ^ 2 ≤ _ := key
    _ = c₀ * ((2 * Real.pi) ^ d * (∫ x, ‖η x‖ ^ 2) / (c₀ * b ^ d) * ϱ ^ d * N *
          ∑ j ∈ S, ‖a j‖ ^ 2) := by
        field_simp
        ring

end Scaling

section Weights
open scoped Classical
variable {ι : Type*} [Fintype ι]

/-- The coefficients `a_j(g) = ∫ u_j g`. -/
def lprCoef (u : ι → V → ℝ) (g : V → ℂ) (j : ι) : ℂ := ∫ x, (u j x : ℂ) * g x

/-- The trigonometric polynomial `𝓜g(ω) = ∑_j a_j(g) e^{i⟨t_j, ω⟩}`. -/
def lprM (t : ι → V) (u : ι → V → ℝ) (g : V → ℂ) (ω : V) : ℂ :=
  ∑ j, lprCoef u g j * Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I)

/-- A weight `u_j` is active if it does not vanish identically on `K₁`. -/
def LprActive (K₁ : Set V) (u : ι → V → ℝ) (j : ι) : Prop := ∃ x ∈ K₁, u j x ≠ 0

/-- **Local polynomial reproduction weights**, conditions (W1)–(W4) of `sec:tv-lpr`, at scale `h`,
degree `m`, with constants `C_W` and `κ`, on the set `K₁`.
(W3) is stated for homogeneous polynomials centred at `x`, `P(t) = A(t-x,…,t-x)` with `A` a
continuous `k`-linear form, `k ≤ m`: `∑_j u_j(x) P(t_j) = P(x)`; these span the polynomials of degree
`≤ m`, so this is reproduction of all polynomials of degree at most `m`. -/
structure IsLPRWeights (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (h CW κ : ℝ) (m : ℕ) : Prop where
  /-- (W1) measurability. -/
  measurable : ∀ j, Measurable (u j)
  /-- (W1) localization: `u_j(x) = 0` if `|t_j - x| > C_W h`. -/
  support : ∀ j, ∀ x ∈ K₁, CW * h < ‖t j - x‖ → u j x = 0
  /-- (W2) `∑_j |u_j(x)| ≤ C_W`. -/
  sum_abs_le : ∀ x ∈ K₁, ∑ j, |u j x| ≤ CW
  /-- (W3) polynomial reproduction up to degree `m`. -/
  reproduces : ∀ x ∈ K₁, ∀ k ≤ m, ∀ A : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) ℝ,
    ∑ j, u j x * A (fun _ => t j - x) = A (fun _ => 0)
  CW_nonneg : 0 ≤ CW
  h_nonneg : 0 ≤ h
  kappa_nonneg : 0 ≤ κ
  /-- (W4) Bessel-type bound `∑_j |a_j(g)|² ≤ κ ‖g‖₂²` for `g ∈ L²` supported in `K₁`. -/
  bessel : ∀ g : V → ℂ, MemLp g 2 → (∀ x, x ∉ K₁ → g x = 0) →
    ∑ j, ‖lprCoef u g j‖ ^ 2 ≤ κ * ∫ x, ‖g x‖ ^ 2
  /-- (W4) counting: `κ · #{j' active : |t_{j'} - t_j| ≤ ϱ} ≤ C_W (h^d + ϱ^d)` for active `j`. -/
  count : ∀ ϱ : ℝ, 0 < ϱ → ∀ j, LprActive K₁ u j →
    κ * ((Finset.univ.filter fun j' => LprActive K₁ u j' ∧ ‖t j' - t j‖ ≤ ϱ).card : ℝ) ≤
      CW * (h ^ Module.finrank ℝ V + ϱ ^ Module.finrank ℝ V)

theorem lprCoef_eq_zero {K₁ : Set V} {u : ι → V → ℝ} {g : V → ℂ} (hg : ∀ x, x ∉ K₁ → g x = 0)
    {j : ι} (hj : ¬ LprActive K₁ u j) : lprCoef u g j = 0 := by
  unfold lprCoef
  have : ∀ x, (u j x : ℂ) * g x = 0 := by
    intro x
    by_cases hx : x ∈ K₁
    · have : u j x = 0 := by by_contra h; exact hj ⟨x, hx, h⟩
      simp [this]
    · simp [hg x hx]
  simp [this]

theorem lprM_eq_trigSum {K₁ : Set V} (t : ι → V) (u : ι → V → ℝ) {g : V → ℂ}
    (hg : ∀ x, x ∉ K₁ → g x = 0) :
    lprM t u g = trigSum (Finset.univ.filter fun j => LprActive K₁ u j) (lprCoef u g) t := by
  ext ω
  unfold lprM trigSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · simp [lprCoef_eq_zero hg h]

/-- **`gd-lem:high`(a)**: under (W1)–(W4), `∫_{|ω| ≤ ϱ} |𝓜g|² ≤ C C_W (1+ϱh)^d ‖g‖₂²`, with `C` depending
only on the space (so on `d`). Only (W4) is used. -/
theorem lprM_band_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ)
    (K₁ : Set V) (h CW κ : ℝ) (m : ℕ), IsLPRWeights t u K₁ h CW κ m →
    ∀ {ϱ : ℝ}, 0 < ϱ → ∀ g : V → ℂ, MemLp g 2 → (∀ x, x ∉ K₁ → g x = 0) →
      ∫ ω in Metric.closedBall (0 : V) ϱ, ‖lprM t u g ω‖ ^ 2 ≤
        C * CW * (1 + ϱ * h) ^ Module.finrank ℝ V * ∫ x, ‖g x‖ ^ 2 := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hband⟩ := trigSum_band_le.{u} (V := V)
  set d := Module.finrank ℝ V
  refine ⟨C₁ * (1 + C₂ ^ d), by positivity, fun {ι} _ t u K₁ h CW κ m hW ϱ hϱ g hg hgs => ?_⟩
  have hI : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hCW := hW.CW_nonneg
  have hh := hW.h_nonneg
  have hpow : 1 ≤ (1 + ϱ * h) ^ d := one_le_pow₀ (by nlinarith)
  set S := Finset.univ.filter fun j => LprActive K₁ u j
  rw [lprM_eq_trigSum t u hgs]
  have hbes := hW.bessel g hg hgs
  have hbesS : ∑ j ∈ S, ‖lprCoef u g j‖ ^ 2 ≤ κ * ∫ x, ‖g x‖ ^ 2 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => by positivity) hbes
  rcases hW.kappa_nonneg.lt_or_eq with hκ | hκ
  · set N := CW * (h ^ d + (C₂ / ϱ) ^ d) / κ
    have hN : ∀ j ∈ S, ((S.filter fun j' => ‖t j - t j'‖ ≤ C₂ / ϱ).card : ℝ) ≤ N := by
      intro j hj
      have hc := hW.count (C₂ / ϱ) (div_pos hC₂ hϱ) j (Finset.mem_filter.1 hj).2
      rw [le_div_iff₀ hκ, mul_comm]
      convert hc using 4
      ext j'
      simp [S, norm_sub_rev (t j) (t j')]
    have hN0 : 0 ≤ N := by positivity
    calc ∫ ω in Metric.closedBall (0 : V) ϱ, ‖trigSum S (lprCoef u g) t ω‖ ^ 2
        ≤ C₁ * ϱ ^ d * N * ∑ j ∈ S, ‖lprCoef u g j‖ ^ 2 := hband S _ t hϱ N hN
      _ ≤ C₁ * ϱ ^ d * N * (κ * ∫ x, ‖g x‖ ^ 2) := by gcongr
      _ = C₁ * CW * ((ϱ * h) ^ d + C₂ ^ d) * ∫ x, ‖g x‖ ^ 2 := by
          simp only [N, mul_pow, div_pow]
          field_simp
      _ ≤ C₁ * CW * ((1 + C₂ ^ d) * (1 + ϱ * h) ^ d) * ∫ x, ‖g x‖ ^ 2 := by
          gcongr
          have h1 : (ϱ * h) ^ d ≤ (1 + ϱ * h) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
          have h2 : C₂ ^ d ≤ C₂ ^ d * (1 + ϱ * h) ^ d := le_mul_of_one_le_right (by positivity) hpow
          nlinarith
      _ = _ := by ring
  · subst hκ
    have hz : ∀ j ∈ S, lprCoef u g j = 0 := by
      have h0 : ∑ j ∈ S, ‖lprCoef u g j‖ ^ 2 ≤ 0 := by simpa using hbesS
      intro j hj
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1
        (le_antisymm h0 (Finset.sum_nonneg fun _ _ => by positivity)) j hj
      simpa using this
    have : ∀ ω, trigSum S (lprCoef u g) t ω = 0 := fun ω => by
      unfold trigSum; exact Finset.sum_eq_zero fun j hj => by simp [hz j hj]
    rw [show (fun ω => ‖trigSum S (lprCoef u g) t ω‖ ^ 2) = fun _ => (0:ℝ) from
      funext fun ω => by rw [this]; simp]
    simp only [integral_zero]
    positivity

end Weights

section Dyadic
/-- Summability of `∑ (i+1)² r^i` for `0 ≤ r < 1`. -/
theorem summable_sq_mul_geometric {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun i : ℕ => ((i : ℝ) + 1) ^ 2 * r ^ i) := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 2 (r := r)
    (by rw [Real.norm_of_nonneg hr0]; exact hr1)
  have h2 := summable_geometric_of_lt_one hr0 hr1
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) ((h1.mul_left 2).add (h2.mul_left 2))
  have : 0 ≤ r ^ i := pow_nonneg hr0 i
  have hi : ((i : ℝ) + 1) ^ 2 ≤ 2 * (i : ℝ) ^ 2 + 2 := by nlinarith [sq_nonneg ((i:ℝ) - 1)]
  calc ((i : ℝ) + 1) ^ 2 * r ^ i ≤ (2 * (i : ℝ) ^ 2 + 2) * r ^ i := by gcongr
    _ = _ := by ring

/-- The dyadic constant `S(d, β) = ∑_i (i+1)² 2^{i(d-2β)}`, finite for `2β > d`. -/
def dyadicSum (d : ℕ) (β : ℝ) : ℝ := ∑' i : ℕ, ((i : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ ((d : ℝ) - 2 * β)) ^ i

theorem two_rpow_lt_one {x : ℝ} (hx : x < 0) : (2 : ℝ) ^ x < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hx

theorem summable_dyadic {d : ℕ} {β : ℝ} (hβ : (d : ℝ) < 2 * β) :
    Summable (fun i : ℕ => ((i : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ ((d : ℝ) - 2 * β)) ^ i) :=
  summable_sq_mul_geometric (by positivity) (two_rpow_lt_one (by linarith))

theorem dyadicSum_nonneg (d : ℕ) (β : ℝ) : 0 ≤ dyadicSum d β :=
  tsum_nonneg fun i => by positivity


/-- The dyadic shells `2^i Ω ≤ |ω| < 2^{i+1} Ω` cover `|ω| ≥ Ω`. -/
theorem subset_iUnion_shells {Ω : ℝ} (hΩ : 0 < Ω) :
    {ω : V | Ω ≤ ‖ω‖} ⊆ ⋃ i : ℕ, {ω : V | 2 ^ i * Ω ≤ ‖ω‖ ∧ ‖ω‖ < 2 ^ (i + 1) * Ω} := by
  intro ω hω
  have h1 : 1 ≤ ‖ω‖ / Ω := by rw [le_div_iff₀ hΩ]; simpa using hω
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
  refine Set.mem_iUnion.2 ⟨n, ?_, ?_⟩
  · rwa [le_div_iff₀ hΩ] at hn1
  · rwa [div_lt_iff₀ hΩ] at hn2

/-- **Dyadic shell summation**: if `w ≤ c_i` on the `i`-th shell and the mass of `G` on the ball of
radius `2^{i+1} Ω` is at most `M_i`, then `∫_{|ω| ≥ Ω} w G ≤ ∑_i c_i M_i`. -/
theorem lintegral_tail_le_tsum (G w : V → ℝ≥0∞) (hG : Measurable G) {Ω : ℝ} (hΩ : 0 < Ω)
    (c M : ℕ → ℝ≥0∞)
    (hw : ∀ i : ℕ, ∀ ω : V, 2 ^ i * Ω ≤ ‖ω‖ → ‖ω‖ < 2 ^ (i + 1) * Ω → w ω ≤ c i)
    (hM : ∀ i : ℕ, ∫⁻ ω in Metric.closedBall (0 : V) (2 ^ (i + 1) * Ω), G ω ≤ M i) :
    ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, w ω * G ω ≤ ∑' i, c i * M i := by
  set sh : ℕ → Set V := fun i => {ω : V | 2 ^ i * Ω ≤ ‖ω‖ ∧ ‖ω‖ < 2 ^ (i + 1) * Ω}
  have hsh : ∀ i, MeasurableSet (sh i) := fun i =>
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  calc ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, w ω * G ω ≤ ∫⁻ ω in ⋃ i, sh i, w ω * G ω :=
        lintegral_mono_set (subset_iUnion_shells hΩ)
    _ ≤ ∑' i, ∫⁻ ω in sh i, w ω * G ω := lintegral_iUnion_le _ _
    _ ≤ ∑' i, c i * M i := by
        refine tsum_le_tsum fun i => ?_
        calc ∫⁻ ω in sh i, w ω * G ω ≤ ∫⁻ ω in sh i, c i * G ω :=
              setLIntegral_mono' (hsh i) fun ω hω => by gcongr; exact hw i ω hω.1 hω.2
          _ = c i * ∫⁻ ω in sh i, G ω := lintegral_const_mul _ hG
          _ ≤ c i * ∫⁻ ω in Metric.closedBall (0 : V) (2 ^ (i + 1) * Ω), G ω := by
              gcongr
              intro ω hω
              rw [Metric.mem_closedBall, dist_zero_right]; exact hω.2.le
          _ ≤ c i * M i := by gcongr; exact hM i

theorem two_pow_mul_rpow (i : ℕ) {Ω : ℝ} (hΩ : 0 < Ω) (x : ℝ) :
    ((2 : ℝ) ^ i * Ω) ^ x = ((2 : ℝ) ^ x) ^ i * Ω ^ x := by
  rw [Real.mul_rpow (by positivity) hΩ.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (i : ℝ) x]

/-- `1 + 2^{i+1} Ω h ≤ 3 · 2^i` when `Ω h ≤ 1`. -/
theorem one_add_shell_le {Ω h : ℝ} (hΩh : Ω * h ≤ 1) (i : ℕ) :
    1 + 2 ^ (i + 1) * Ω * h ≤ 3 * 2 ^ i := by
  have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have : 2 ^ (i + 1) * Ω * h = 2 * 2 ^ i * (Ω * h) := by ring
  rw [this]; nlinarith

/-- **Dyadic tail bound, case (iv) of `gd-lem:high`(b)**: if the `G`-mass of the ball of radius `R`
is at most `M₀ (1+Rh)^d` and `w ≤ (i+1)² W_* (2^iΩ)^{-2β}` on the `i`-th shell, `2β > d`, `Ωh ≤ 1`, then
`∫_{|ω| ≥ Ω} w G ≤ 3^d S(d,β) W_* Ω^{-2β} M₀`. -/
theorem lintegral_tail_le_dyadic (G w : V → ℝ≥0∞) (hG : Measurable G) {Ω h M₀ β Wst : ℝ}
    (hΩ : 0 < Ω) (hh : 0 ≤ h) (hΩh : Ω * h ≤ 1) (hM₀ : 0 ≤ M₀) (hWst : 0 ≤ Wst)
    (hβ : (Module.finrank ℝ V : ℝ) < 2 * β)
    (hball : ∀ i : ℕ, ∫⁻ ω in Metric.closedBall (0 : V) (2 ^ (i + 1) * Ω), G ω ≤
      ENNReal.ofReal (M₀ * (1 + 2 ^ (i + 1) * Ω * h) ^ Module.finrank ℝ V))
    (hw : ∀ i : ℕ, ∀ ω : V, 2 ^ i * Ω ≤ ‖ω‖ → ‖ω‖ < 2 ^ (i + 1) * Ω →
      w ω ≤ ENNReal.ofReal (((i : ℝ) + 1) ^ 2 * Wst * (2 ^ i * Ω) ^ (-(2 * β)))) :
    ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, w ω * G ω ≤
      ENNReal.ofReal (3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β * Wst *
        Ω ^ (-(2 * β)) * M₀) := by
  set d := Module.finrank ℝ V
  refine (lintegral_tail_le_tsum G w hG hΩ _ _ hw hball).trans ?_
  set K := 3 ^ d * Wst * Ω ^ (-(2 * β)) * M₀
  have hK : 0 ≤ K := by positivity
  have hsum := summable_dyadic (d := d) hβ
  have heq : 3 ^ d * dyadicSum d β * Wst * Ω ^ (-(2 * β)) * M₀ =
      ∑' i : ℕ, K * (((i : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ ((d : ℝ) - 2 * β)) ^ i) := by
    rw [tsum_mul_left, dyadicSum]; ring
  rw [heq, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (hsum.mul_left K)]
  refine tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (1 + 2 ^ (i + 1) * Ω * h) ^ d ≤ (3 * 2 ^ i) ^ d :=
    pow_le_pow_left₀ (by positivity) (one_add_shell_le hΩh i) d
  have hr : ((2 : ℝ) ^ ((d : ℝ) - 2 * β)) ^ i = ((2 : ℝ) ^ (-(2 * β))) ^ i * ((2 : ℝ) ^ d) ^ i := by
    rw [← mul_pow, ← Real.rpow_natCast 2 d, ← Real.rpow_add (by norm_num)]; ring_nf
  rw [two_pow_mul_rpow i hΩ, hr]
  calc ((i : ℝ) + 1) ^ 2 * Wst * (((2 : ℝ) ^ (-(2 * β))) ^ i * Ω ^ (-(2 * β))) *
        (M₀ * (1 + 2 ^ (i + 1) * Ω * h) ^ d)
      ≤ ((i : ℝ) + 1) ^ 2 * Wst * (((2 : ℝ) ^ (-(2 * β))) ^ i * Ω ^ (-(2 * β))) *
        (M₀ * (3 * 2 ^ i) ^ d) := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i d, pow_mul]; ring

/-- `1 + 2^{i+1} Ω h ≤ 2^{i+1} (1 + Ω h)`. -/
theorem one_add_shell_le' {Ω h : ℝ} (_hΩh : 0 ≤ Ω * h) (i : ℕ) :
    1 + 2 ^ (i + 1) * Ω * h ≤ 2 * 2 ^ i * (1 + Ω * h) := by
  have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have : 2 ^ (i + 1) * Ω * h = 2 * 2 ^ i * (Ω * h) := by ring
  rw [this]; nlinarith [_hΩh]

/-- **Dyadic tail bound, case (iii) of `gd-lem:high`(b)** (no restriction on `Ω h`): if the
`G`-mass of the ball of radius `R` is at most `M₀ (1+Rh)^d`, `w ≤ W_* (2^iΩ)^α` on the `i`-th shell and
`α + d ≤ -ε₀ < 0`, then `∫_{|ω| ≥ Ω} w G ≤ 2^d (1+Ωh)^d W_* Ω^α M₀ / (1 - 2^{-ε₀})`. -/
theorem lintegral_tail_le_dyadic_any (G w : V → ℝ≥0∞) (hG : Measurable G) {Ω h M₀ α ε₀ Wst : ℝ}
    (hΩ : 0 < Ω) (hh : 0 ≤ h) (hM₀ : 0 ≤ M₀) (hWst : 0 ≤ Wst) (hε₀ : 0 < ε₀)
    (hα : α + (Module.finrank ℝ V : ℝ) ≤ -ε₀)
    (hball : ∀ i : ℕ, ∫⁻ ω in Metric.closedBall (0 : V) (2 ^ (i + 1) * Ω), G ω ≤
      ENNReal.ofReal (M₀ * (1 + 2 ^ (i + 1) * Ω * h) ^ Module.finrank ℝ V))
    (hw : ∀ i : ℕ, ∀ ω : V, 2 ^ i * Ω ≤ ‖ω‖ → ‖ω‖ < 2 ^ (i + 1) * Ω →
      w ω ≤ ENNReal.ofReal (Wst * (2 ^ i * Ω) ^ α)) :
    ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, w ω * G ω ≤
      ENNReal.ofReal (2 ^ Module.finrank ℝ V * (1 + Ω * h) ^ Module.finrank ℝ V * Wst * Ω ^ α * M₀ /
        (1 - (2 : ℝ) ^ (-ε₀))) := by
  set d := Module.finrank ℝ V
  refine (lintegral_tail_le_tsum G w hG hΩ _ _ hw hball).trans ?_
  set K := 2 ^ d * (1 + Ω * h) ^ d * Wst * Ω ^ α * M₀
  have hK : 0 ≤ K := by positivity
  have hr0 : 0 ≤ (2 : ℝ) ^ (-ε₀) := by positivity
  have hr1 : (2 : ℝ) ^ (-ε₀) < 1 := two_rpow_lt_one (by linarith)
  have hsum := summable_geometric_of_lt_one hr0 hr1
  have heq : K / (1 - (2 : ℝ) ^ (-ε₀)) = ∑' i : ℕ, K * ((2 : ℝ) ^ (-ε₀)) ^ i := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring
  rw [heq, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (hsum.mul_left K)]
  refine tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hΩh : 0 ≤ Ω * h := by positivity
  have h3 : (1 + 2 ^ (i + 1) * Ω * h) ^ d ≤ (2 * 2 ^ i * (1 + Ω * h)) ^ d :=
    pow_le_pow_left₀ (by positivity) (one_add_shell_le' hΩh i) d
  have hr : ((2 : ℝ) ^ α) ^ i * ((2 : ℝ) ^ d) ^ i ≤ ((2 : ℝ) ^ (-ε₀)) ^ i := by
    rw [← mul_pow, ← Real.rpow_natCast 2 d, ← Real.rpow_add (by norm_num)]
    exact pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα) i
  rw [two_pow_mul_rpow i hΩ]
  calc Wst * (((2 : ℝ) ^ α) ^ i * Ω ^ α) * (M₀ * (1 + 2 ^ (i + 1) * Ω * h) ^ d)
      ≤ Wst * (((2 : ℝ) ^ α) ^ i * Ω ^ α) * (M₀ * (2 * 2 ^ i * (1 + Ω * h)) ^ d) := by gcongr
    _ = K * (((2 : ℝ) ^ α) ^ i * ((2 : ℝ) ^ d) ^ i) := by
        simp only [K, mul_pow, ← pow_mul, mul_comm i d]; ring
    _ ≤ K * ((2 : ℝ) ^ (-ε₀)) ^ i := by gcongr

end Dyadic

section Low
open scoped Classical
variable {ι : Type*} [Fintype ι]

/-- **Taylor bound for `e^{iθ}`**: `|e^{iθ} - ∑_{k<n} (iθ)^k/k!| ≤ (n+2) |θ|^n`. -/
theorem norm_exp_sub_taylor_le (θ : ℝ) (n : ℕ) :
    ‖Complex.exp (θ * I) - ∑ k ∈ Finset.range n, (θ * I) ^ k / (k.factorial : ℂ)‖ ≤
      ((n : ℝ) + 2) * |θ| ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Complex.norm_exp_ofReal_mul_I]
  have hnorm : ‖(θ : ℂ) * I‖ = |θ| := by simp
  by_cases hθ : |θ| ≤ 1
  · have h := Complex.exp_bound (x := (θ : ℂ) * I) (by rw [hnorm]; exact hθ) hn
    rw [hnorm] at h
    refine h.trans ?_
    rw [mul_comm]
    gcongr
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    rw [Nat.cast_succ, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h3 : (1 : ℝ) ≤ n.factorial * n := by nlinarith
    nlinarith
  · have hθ1 : 1 ≤ |θ| := (not_le.1 hθ).le
    calc ‖Complex.exp (θ * I) - ∑ k ∈ Finset.range n, (θ * I) ^ k / (k.factorial : ℂ)‖
        ≤ ‖Complex.exp (θ * I)‖ + ‖∑ k ∈ Finset.range n, (θ * I) ^ k / (k.factorial : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.range n, |θ| ^ n := by
          rw [Complex.norm_exp_ofReal_mul_I]
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [norm_div, norm_pow, hnorm, Complex.norm_natCast]
          have hf : (1 : ℝ) ≤ k.factorial := by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
          calc |θ| ^ k / k.factorial ≤ |θ| ^ k := div_le_self (by positivity) hf
            _ ≤ |θ| ^ n := pow_le_pow_right₀ hθ1 (Finset.mem_range.1 hk).le
      _ = 1 + n * |θ| ^ n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 2) * |θ| ^ n := by
          have : 1 ≤ |θ| ^ n := one_le_pow₀ hθ1
          nlinarith

/-- (W3) for powers of a linear form: `∑_j u_j(x) ⟨t_j - x, ω⟩^k = 0^k` for `k ≤ m`. -/
theorem IsLPRWeights.sum_inner_pow {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) {x : V} (hx : x ∈ K₁) (ω : V) {k : ℕ} (hk : k ≤ m) :
    ∑ j, u j x * ⟪t j - x, ω⟫ ^ k = (0 : ℝ) ^ k := by
  have h := hW.reproduces x hx k hk ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
    (fun _ => innerSL ℝ ω))
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, innerSL_apply_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inner_zero_right] at h
  simpa [real_inner_comm] using h

/-- **Pointwise low-frequency bound** (before `gd-eq:low`): for `x ∈ K₁`,
`|∑_j u_j(x) e^{i⟨t_j,ω⟩} - e^{i⟨x,ω⟩}| ≤ C_W (m+3) (C_W h |ω|)^{m+1}`. -/
theorem IsLPRWeights.norm_sum_exp_sub_le {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ}
    {m : ℕ} (hW : IsLPRWeights t u K₁ h CW κ m) {x : V} (hx : x ∈ K₁) (ω : V) :
    ‖∑ j, (u j x : ℂ) * Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I) - Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I)‖ ≤
      CW * (((m : ℝ) + 3) * (CW * h * ‖ω‖) ^ (m + 1)) := by
  set θ : ι → ℝ := fun j => ⟪t j - x, ω⟫
  set T : ℝ → ℂ := fun s => ∑ k ∈ Finset.range (m + 1), ((s : ℂ) * I) ^ k / (k.factorial : ℂ)
  have hT : ∑ j, (u j x : ℂ) * T (θ j) = 1 := by
    simp only [T, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ k ∈ Finset.range (m + 1), ∑ j, (u j x : ℂ) * ((((θ j : ℝ) : ℂ) * I) ^ k / (k.factorial : ℂ)) =
        I ^ k / (k.factorial : ℂ) * (((0 : ℝ) ^ k : ℝ) : ℂ) := by
      intro k hk
      rw [← hW.sum_inner_pow hx ω (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), Complex.ofReal_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_range_succ']
    simp
  have hexp : ∀ j, Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I) =
      Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * Complex.exp (((θ j : ℝ) : ℂ) * I) := fun j => by
    rw [← Complex.exp_add]; congr 1; simp only [θ, inner_sub_left]; push_cast; ring
  have hrep : ∑ j, (u j x : ℂ) * Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I) - Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) =
      Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) *
        ∑ j, (u j x : ℂ) * (Complex.exp (((θ j : ℝ) : ℂ) * I) - T (θ j)) := by
    have h1 : ∑ j, (u j x : ℂ) * (Complex.exp (((θ j : ℝ) : ℂ) * I) - T (θ j)) =
        ∑ j, (u j x : ℂ) * Complex.exp (((θ j : ℝ) : ℂ) * I) - 1 := by
      rw [← hT, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, mul_sub, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hexp]; ring
  rw [hrep, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖(u j x : ℂ) * (Complex.exp (((θ j : ℝ) : ℂ) * I) - T (θ j))‖
      ≤ ∑ j, |u j x| * (((m : ℝ) + 3) * (CW * h * ‖ω‖) ^ (m + 1)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        by_cases hu : u j x = 0
        · simp [hu]
        have hdist : ‖t j - x‖ ≤ CW * h := by
          by_contra hc; exact hu (hW.support j x hx (not_le.1 hc))
        gcongr
        refine (norm_exp_sub_taylor_le (θ j) (m + 1)).trans ?_
        have hθ : |θ j| ≤ CW * h * ‖ω‖ := by
          calc |θ j| ≤ ‖t j - x‖ * ‖ω‖ := abs_real_inner_le_norm _ _
            _ ≤ CW * h * ‖ω‖ := by gcongr
        calc (((m + 1 : ℕ) : ℝ) + 2) * |θ j| ^ (m + 1) = ((m : ℝ) + 3) * |θ j| ^ (m + 1) := by
              push_cast; ring
          _ ≤ ((m : ℝ) + 3) * (CW * h * ‖ω‖) ^ (m + 1) := by gcongr
    _ = (∑ j, |u j x|) * (((m : ℝ) + 3) * (CW * h * ‖ω‖) ^ (m + 1)) := by rw [Finset.sum_mul]
    _ ≤ CW * (((m : ℝ) + 3) * (CW * h * ‖ω‖) ^ (m + 1)) := by
        gcongr
        · have := hW.CW_nonneg; have := hW.h_nonneg; positivity
        · exact hW.sum_abs_le x hx

/-- `|u_j(x) g(x)| ≤ C_W |g(x)|` for `g` vanishing off `K₁`. -/
theorem IsLPRWeights.norm_mul_le {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) {g : V → ℂ} (hgs : ∀ x, x ∉ K₁ → g x = 0) (j : ι) (x : V) :
    ‖(u j x : ℂ) * g x‖ ≤ CW * ‖g x‖ := by
  by_cases hx : x ∈ K₁
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (u j x)) (Finset.mem_univ j)).trans
      (hW.sum_abs_le x hx)
  · simp [hgs x hx]

theorem IsLPRWeights.integrable_mul {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) {g : V → ℂ} (hg : Integrable g) (hgs : ∀ x, x ∉ K₁ → g x = 0)
    (j : ι) : Integrable (fun x => (u j x : ℂ) * g x) :=
  (hg.norm.const_mul CW).mono' (((Complex.measurable_ofReal.comp (hW.measurable j)).aestronglyMeasurable).mul
    hg.1) (Filter.Eventually.of_forall fun x => hW.norm_mul_le hgs j x)

/-- `𝓜g(ω) = ∫ g(x) ∑_j u_j(x) e^{i⟨t_j,ω⟩} dx`. -/
theorem IsLPRWeights.lprM_eq_integral {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) {g : V → ℂ} (hg : Integrable g) (hgs : ∀ x, x ∉ K₁ → g x = 0)
    (ω : V) : lprM t u g ω =
      ∫ x, (∑ j, (u j x : ℂ) * Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I)) * g x := by
  unfold lprM lprCoef
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_mul_const]
    congr 1; ext x; ring
  · have := (hW.integrable_mul hg hgs j).mul_const (Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I))
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring

/-- **`gd-eq:low`**: `|𝓜g(ω) - 𝓕g(ω)| ≤ ‖g‖₁ min{C_W + 1, C_W (m+3) (C_W h |ω|)^{m+1}}`
for integrable `g` vanishing off `K₁`. -/
theorem IsLPRWeights.norm_lprM_sub_angFT_le {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ}
    {m : ℕ} (hW : IsLPRWeights t u K₁ h CW κ m) {g : V → ℂ} (hg : Integrable g)
    (hgs : ∀ x, x ∉ K₁ → g x = 0) (ω : V) :
    ‖lprM t u g ω - angFT g ω‖ ≤
      (∫ x, ‖g x‖) * min (CW + 1) (CW * (((m : ℝ) + 3) * (CW * h * ‖ω‖) ^ (m + 1))) := by
  set c := min (CW + 1) (CW * (((m : ℝ) + 3) * (CW * h * ‖ω‖) ^ (m + 1)))
  have hA : Integrable (fun x => (∑ j, (u j x : ℂ) * Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I)) * g x) := by
    simp_rw [Finset.sum_mul]
    refine integrable_finsetSum _ fun j _ => ?_
    refine ((hW.integrable_mul hg hgs j).mul_const (Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I))).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring
  have hB : Integrable (fun x => Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * g x) :=
    hg.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun x =>
      (Complex.norm_exp_ofReal_mul_I _).le)
  rw [hW.lprM_eq_integral hg hgs, angFT, ← integral_sub hA hB, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hg.norm.mul_const c) (Filter.Eventually.of_forall fun x => ?_)
  rw [← sub_mul, norm_mul, mul_comm]
  by_cases hx : x ∈ K₁
  · gcongr
    refine le_min ?_ (hW.norm_sum_exp_sub_le hx ω)
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I]
    gcongr
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans (hW.sum_abs_le x hx))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · simp [hgs x hx]

end Low

section HighB

/-- Band bound in `ℝ≥0∞` form for a continuous function. -/
theorem lintegral_closedBall_sq_le {F : V → ℂ} (hF : Continuous F) {R X : ℝ}
    (hb : ∫ ω in Metric.closedBall (0 : V) R, ‖F ω‖ ^ 2 ≤ X) :
    ∫⁻ ω in Metric.closedBall (0 : V) R, ‖F ω‖ₑ ^ 2 ≤ ENNReal.ofReal X := by
  have hi : IntegrableOn (fun ω => ‖F ω‖ ^ 2) (Metric.closedBall (0 : V) R) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall 0 R) (by fun_prop : Continuous fun ω => ‖F ω‖ ^ 2).continuousOn
  have := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => by positivity)
  calc ∫⁻ ω in Metric.closedBall (0 : V) R, ‖F ω‖ₑ ^ 2
      = ∫⁻ ω in Metric.closedBall (0 : V) R, ENNReal.ofReal (‖F ω‖ ^ 2) := by
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal (∫ ω in Metric.closedBall (0 : V) R, ‖F ω‖ ^ 2) := this.symm
    _ ≤ ENNReal.ofReal X := ENNReal.ofReal_le_ofReal hb

/-- On the `i`-th shell, `f ≤ C_f (1+|ω|)^{-2β}` gives `f ≤ C_f (2^iΩ)^{-2β}`. -/
theorem le_shell_of_le_rpow {f : V → ℝ} {Cf β Ω : ℝ} (hCf : 0 ≤ Cf) (hβ : 0 ≤ β) (hΩ : 0 < Ω)
    (hf : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) (i : ℕ) {ω : V} (hω : 2 ^ i * Ω ≤ ‖ω‖) :
    f ω ≤ Cf * (2 ^ i * Ω) ^ (-(2 * β)) := by
  refine (hf ω).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
    (by linarith)) hCf

/-- On the `i`-th shell, `log²(2+|ω|) ≤ 4 (i+1)² log²(2+Ω)`. -/
theorem log_sq_le_shell {Ω : ℝ} (hΩ : 0 < Ω) (i : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 2 ^ (i + 1) * Ω) :
    Real.log (2 + x) ^ 2 ≤ 4 * ((i : ℝ) + 1) ^ 2 * Real.log (2 + Ω) ^ 2 := by
  have hl2 : Real.log 2 ≤ Real.log (2 + Ω) := Real.log_le_log (by norm_num) (by linarith)
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : Real.log (2 + x) ≤ ((i : ℝ) + 1) * Real.log 2 + Real.log (2 + Ω) := by
    have hle : 2 + x ≤ 2 ^ (i + 1) * (2 + Ω) := by
      have : (1 : ℝ) ≤ 2 ^ (i + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    calc Real.log (2 + x) ≤ Real.log (2 ^ (i + 1) * (2 + Ω)) := Real.log_le_log (by linarith) hle
      _ = _ := by
        rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]; push_cast; ring
  have h2 : Real.log (2 + x) ≤ 2 * ((i : ℝ) + 1) * Real.log (2 + Ω) := by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  have h3 : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
  calc Real.log (2 + x) ^ 2 ≤ (2 * ((i : ℝ) + 1) * Real.log (2 + Ω)) ^ 2 := pow_le_pow_left₀ h3 h2 2
    _ = _ := by ring

variable {F : V → ℂ}

/-- **`gd-lem:high`(b)(iv)** for any continuous `F` satisfying the band bound of (a):
if `∫_{|ω|≤R} |F|² ≤ M₀ (1+Rh)^d` for all `R > 0`, `f ≤ C_f (1+|ω|)^{-2β}`, `2β > d`, `Ωh ≤ 1`, and
`W ≤ (i+1)² W_*` on the `i`-th dyadic shell, then `∫_{|ω|≥Ω} W f |F|² ≤ 3^d S(d,β) C_f W_* Ω^{-2β} M₀`. -/
theorem tail_case_iv (hF : Continuous F) {Ω h M₀ β Cf Wst : ℝ} (hΩ : 0 < Ω) (hh : 0 ≤ h)
    (hΩh : Ω * h ≤ 1) (hM₀ : 0 ≤ M₀) (hCf : 0 ≤ Cf) (hWst : 0 ≤ Wst)
    (hβ : (Module.finrank ℝ V : ℝ) < 2 * β)
    (hband : ∀ R : ℝ, 0 < R → ∫ ω in Metric.closedBall (0 : V) R, ‖F ω‖ ^ 2 ≤
      M₀ * (1 + R * h) ^ Module.finrank ℝ V)
    {f W : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β)))
    (hW : ∀ i : ℕ, ∀ ω : V, 2 ^ i * Ω ≤ ‖ω‖ → ‖ω‖ < 2 ^ (i + 1) * Ω → W ω ≤ ((i : ℝ) + 1) ^ 2 * Wst) :
    ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (W ω * f ω) * ‖F ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β * (Wst * Cf) *
        Ω ^ (-(2 * β)) * M₀) := by
  have hβ0 : 0 ≤ β := by have : (0 : ℝ) ≤ Module.finrank ℝ V := Nat.cast_nonneg _; linarith
  refine lintegral_tail_le_dyadic (fun ω => ‖F ω‖ₑ ^ 2) _ (by fun_prop) hΩ hh hΩh hM₀
    (by positivity) hβ (fun i => lintegral_closedBall_sq_le hF ?_) (fun i ω h1 h2 => ?_)
  · have := hband (2 ^ (i + 1) * Ω) (by positivity)
    exact this
  · refine ENNReal.ofReal_le_ofReal ?_
    calc W ω * f ω ≤ ((i : ℝ) + 1) ^ 2 * Wst * f ω := mul_le_mul_of_nonneg_right (hW i ω h1 h2) (hf0 ω)
      _ ≤ ((i : ℝ) + 1) ^ 2 * Wst * (Cf * (2 ^ i * Ω) ^ (-(2 * β))) := by
          gcongr; exact le_shell_of_le_rpow hCf hβ0 hΩ hf i h1
      _ = _ := by ring

/-- **`gd-lem:high`(b)(i)**: `W = (1+|ω|)^{-2γ}`, `γ ≥ 0`: `Ψ = W(Ω) Ω^{-2β}`. -/
theorem tail_case_i (hF : Continuous F) {Ω h M₀ β Cf γ : ℝ} (hΩ : 0 < Ω) (hh : 0 ≤ h)
    (hΩh : Ω * h ≤ 1) (hM₀ : 0 ≤ M₀) (hCf : 0 ≤ Cf) (hγ : 0 ≤ γ)
    (hβ : (Module.finrank ℝ V : ℝ) < 2 * β)
    (hband : ∀ R : ℝ, 0 < R → ∫ ω in Metric.closedBall (0 : V) R, ‖F ω‖ ^ 2 ≤
      M₀ * (1 + R * h) ^ Module.finrank ℝ V)
    {f : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) :
    ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) * ‖F ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β *
        ((1 + Ω) ^ (-(2 * γ)) * Cf) * Ω ^ (-(2 * β)) * M₀) := by
  refine tail_case_iv hF hΩ hh hΩh hM₀ hCf (by positivity) hβ hband hf0 hf fun i ω h1 h2 => ?_
  have hi : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
  have hle : (1 + ‖ω‖) ^ (-(2 * γ)) ≤ (1 + Ω) ^ (-(2 * γ)) := by
    have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by nlinarith) (by linarith)
  calc (1 + ‖ω‖) ^ (-(2 * γ)) ≤ (1 + Ω) ^ (-(2 * γ)) := hle
    _ ≤ ((i : ℝ) + 1) ^ 2 * (1 + Ω) ^ (-(2 * γ)) := le_mul_of_one_le_left (by positivity) hi

/-- **`gd-lem:high`(b)(ii)**: `W = log²(2+|ω|)`: `Ψ = log²(2+Ω) Ω^{-2β}` (constant `4·3^d S C_f`). -/
theorem tail_case_ii (hF : Continuous F) {Ω h M₀ β Cf : ℝ} (hΩ : 0 < Ω) (hh : 0 ≤ h)
    (hΩh : Ω * h ≤ 1) (hM₀ : 0 ≤ M₀) (hCf : 0 ≤ Cf)
    (hβ : (Module.finrank ℝ V : ℝ) < 2 * β)
    (hband : ∀ R : ℝ, 0 < R → ∫ ω in Metric.closedBall (0 : V) R, ‖F ω‖ ^ 2 ≤
      M₀ * (1 + R * h) ^ Module.finrank ℝ V)
    {f : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) :
    ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (Real.log (2 + ‖ω‖) ^ 2 * f ω) * ‖F ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β *
        (4 * Real.log (2 + Ω) ^ 2 * Cf) * Ω ^ (-(2 * β)) * M₀) := by
  refine tail_case_iv hF hΩ hh hΩh hM₀ hCf (by positivity) hβ hband hf0 hf fun i ω h1 h2 => ?_
  calc Real.log (2 + ‖ω‖) ^ 2 ≤ 4 * ((i : ℝ) + 1) ^ 2 * Real.log (2 + Ω) ^ 2 :=
        log_sq_le_shell hΩ i (norm_nonneg ω) h2
    _ = _ := by ring

/-- **`gd-lem:high`(b)(iii)**: `W = (1+|ω|)^{2ε}` with `2β - 2ε - d ≥ ε₀ > 0`, any `Ω > 0` (no
restriction on `Ωh`): `∫_{|ω|≥Ω} W f |F|² ≤ 2^d (1+Ωh)^d C_f Ω^{2ε-2β} M₀ / (1 - 2^{-ε₀})`. -/
theorem tail_case_iii (hF : Continuous F) {Ω h M₀ β Cf ε ε₀ : ℝ} (hΩ : 0 < Ω) (hh : 0 ≤ h)
    (hM₀ : 0 ≤ M₀) (hCf : 0 ≤ Cf) (hε₀ : 0 < ε₀)
    (hβ : ε₀ ≤ 2 * β - 2 * ε - (Module.finrank ℝ V : ℝ))
    (hband : ∀ R : ℝ, 0 < R → ∫ ω in Metric.closedBall (0 : V) R, ‖F ω‖ ^ 2 ≤
      M₀ * (1 + R * h) ^ Module.finrank ℝ V)
    {f : V → ℝ} (hf : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) :
    ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal ((1 + ‖ω‖) ^ (2 * ε) * f ω) * ‖F ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 ^ Module.finrank ℝ V * (1 + Ω * h) ^ Module.finrank ℝ V * Cf *
        Ω ^ (2 * ε - 2 * β) * M₀ / (1 - (2 : ℝ) ^ (-ε₀))) := by
  have hd : (0 : ℝ) ≤ Module.finrank ℝ V := Nat.cast_nonneg _
  refine lintegral_tail_le_dyadic_any (fun ω => ‖F ω‖ₑ ^ 2) _ (by fun_prop) hΩ hh hM₀ hCf hε₀
    (α := 2 * ε - 2 * β) (by linarith) (fun i => lintegral_closedBall_sq_le hF
      (hband (2 ^ (i + 1) * Ω) (by positivity))) (fun i ω h1 h2 => ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have hp : 0 < 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  calc (1 + ‖ω‖) ^ (2 * ε) * f ω ≤ (1 + ‖ω‖) ^ (2 * ε) * (Cf * (1 + ‖ω‖) ^ (-(2 * β))) := by
        gcongr; exact hf ω
    _ = Cf * (1 + ‖ω‖) ^ (2 * ε - 2 * β) := by
        rw [sub_eq_add_neg, Real.rpow_add hp]; ring
    _ ≤ Cf * (2 ^ i * Ω) ^ (2 * ε - 2 * β) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
          (by linarith)) hCf

end HighB

section QuL2

/-- **Fourier inversion, angular form**: `∫ 𝓕ψ(ω) e^{-i⟨z,ω⟩} dω = (2π)^d ψ(z)` for a taper `ψ`. -/
theorem integral_angFT_mul_exp_neg {ψ : V → ℂ} (hψ : IsCTaper ψ) (z : V) :
    ∫ ω, angFT ψ ω * Complex.exp (-(((⟪z, ω⟫ : ℝ) : ℂ) * I)) =
      ((2 * Real.pi) ^ Module.finrank ℝ V : ℝ) * ψ z := by
  set φ := hψ.toSchwartz
  have h1 : 𝓕 (𝓕⁻ φ) = φ := FourierTransform.fourier_fourierInv_eq φ
  have hinv : ψ z = 𝓕 (𝓕⁻ (φ : V → ℂ)) z := by
    have := congrArg (fun f : SchwartzMap V ℂ => f z) h1
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe] at this
    rw [this]; rfl
  rw [hinv, Real.fourier_eq']
  have hp : 0 < 2 * Real.pi := by positivity
  have hc := Measure.integral_comp_smul (μ := (volume : Measure V))
    (fun v => Complex.exp ((↑(-2 * Real.pi * ⟪v, z⟫) * Complex.I)) • 𝓕⁻ (φ : V → ℂ) v) ((2 * Real.pi)⁻¹)
  rw [inv_pow, inv_inv, abs_of_pos (by positivity)] at hc
  rw [← Complex.real_smul, ← hc]
  congr 1; ext ω
  rw [angFT_eq_fourierInv, smul_eq_mul, mul_comm]
  congr 2
  rw [real_inner_smul_left, real_inner_comm]
  push_cast
  field_simp

/-- The transform of a taper is integrable, also against `|ω|^k`. -/
theorem IsCTaper.integrable_angFT_mul_pow {ψ : V → ℂ} (hψ : IsCTaper ψ) (k : ℕ) :
    Integrable (fun ω => ‖angFT ψ ω‖ * ‖ω‖ ^ k) := by
  obtain ⟨C, hC0, hC⟩ := hψ.decay ((Module.finrank ℝ V : ℝ) + 1 + k)
  refine (integrable_ref.const_mul C).mono' (by
    exact (hψ.continuous_angFT.norm.mul (continuous_norm.pow k)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  have hp : 0 < 1 + ‖ω‖ := one_add_norm_pos ω
  rw [Real.norm_of_nonneg (by positivity)]
  have hk : ‖ω‖ ^ k ≤ (1 + ‖ω‖) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
  calc ‖angFT ψ ω‖ * ‖ω‖ ^ k ≤ C * (1 + ‖ω‖) ^ (-((Module.finrank ℝ V : ℝ) + 1 + k)) *
        (1 + ‖ω‖) ^ (k : ℝ) := by
        gcongr
        · exact hC ω
    _ = C * (1 + ‖ω‖) ^ (-((Module.finrank ℝ V : ℝ) + 1)) := by
        rw [mul_assoc, ← Real.rpow_add hp]; congr 2; ring

theorem IsCTaper.integrable_angFT {ψ : V → ℂ} (hψ : IsCTaper ψ) : Integrable (angFT ψ) := by
  have := hψ.integrable_angFT_mul_pow 0
  simp only [pow_zero, mul_one] at this
  exact (integrable_norm_iff hψ.continuous_angFT.aestronglyMeasurable).1 this

/-- `J(ψ, k) = ∫ |𝓕ψ(ω)| |ω|^k dω` scales as `s^{d+k}` under `ψ ↦ ψ_s`. -/
theorem integral_angFT_dilate_mul_pow (η : V → ℂ) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ∫ ω, ‖angFT (dilate s η) ω‖ * ‖ω‖ ^ k = s ^ (Module.finrank ℝ V + k) * ∫ ω, ‖angFT η ω‖ * ‖ω‖ ^ k := by
  simp_rw [angFT_dilate η hs]
  have h := Measure.integral_comp_smul (μ := (volume : Measure V))
    (fun ζ => ‖angFT η ζ‖ * ‖s • ζ‖ ^ k) s⁻¹
  rw [inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul] at h
  have e : ∀ ω : V, ‖angFT η (s⁻¹ • ω)‖ * ‖ω‖ ^ k = (fun ζ => ‖angFT η ζ‖ * ‖s • ζ‖ ^ k) (s⁻¹ • ω) := by
    intro ω; simp only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  simp_rw [e]
  rw [h]
  simp_rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
  rw [show (fun ζ => ‖angFT η ζ‖ * (s ^ k * ‖ζ‖ ^ k)) = fun ζ => s ^ k * (‖angFT η ζ‖ * ‖ζ‖ ^ k) from
    funext fun ζ => by ring, integral_const_mul, pow_add]
  ring

section Err
variable {ι : Type*} [Fintype ι]

theorem norm_exp_neg_ofReal_mul_I (a : ℝ) : ‖Complex.exp (-((a : ℂ) * I))‖ = 1 := by
  rw [show -((a : ℂ) * I) = ((-a : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- The kernel `E(x,y) = ∑_j u_j(y) ψ(x - t_j) - ψ(x - y)` of `lem:quL2`. -/
def lprErr (t : ι → V) (u : ι → V → ℝ) (ψ : V → ℂ) (x y : V) : ℂ :=
  ∑ j, (u j y : ℂ) * ψ (x - t j) - ψ (x - y)

theorem exp_neg_inner_sub (x y ω : V) :
    Complex.exp (-(((⟪x - y, ω⟫ : ℝ) : ℂ) * I)) =
      Complex.exp (-(((⟪x, ω⟫ : ℝ) : ℂ) * I)) * Complex.exp (((⟪y, ω⟫ : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_add, inner_sub_left]; congr 1; push_cast; ring

/-- Fourier representation of the kernel: `(2π)^d E(x,y) = ∫ 𝓕ψ(ω) e^{-i⟨x,ω⟩} (∑_j u_j(y) e^{i⟨t_j,ω⟩} - e^{i⟨y,ω⟩}) dω`. -/
theorem lprErr_eq_integral {ψ : V → ℂ} (hψ : IsCTaper ψ) (t : ι → V) (u : ι → V → ℝ) (x y : V) :
    ((2 * Real.pi) ^ Module.finrank ℝ V : ℝ) * lprErr t u ψ x y =
      ∫ ω, angFT ψ ω * Complex.exp (-(((⟪x, ω⟫ : ℝ) : ℂ) * I)) *
        (∑ j, (u j y : ℂ) * Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I) - Complex.exp (((⟪y, ω⟫ : ℝ) : ℂ) * I)) := by
  have hint : ∀ z : V, Integrable (fun ω => angFT ψ ω * Complex.exp (-(((⟪x, ω⟫ : ℝ) : ℂ) * I)) *
      Complex.exp (((⟪z, ω⟫ : ℝ) : ℂ) * I)) := fun z => by
    refine (hψ.integrable_angFT.mul_bdd (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)).mul_bdd
      (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
    · exact (norm_exp_neg_ofReal_mul_I _).le
    · exact (Complex.norm_exp_ofReal_mul_I _).le
  have hz : ∀ z : V, ((2 * Real.pi) ^ Module.finrank ℝ V : ℝ) * ψ (x - z) =
      ∫ ω, angFT ψ ω * Complex.exp (-(((⟪x, ω⟫ : ℝ) : ℂ) * I)) * Complex.exp (((⟪z, ω⟫ : ℝ) : ℂ) * I) := by
    intro z
    rw [← integral_angFT_mul_exp_neg hψ]
    congr 1; ext ω; rw [exp_neg_inner_sub]; ring
  have hj : ∀ j, Integrable (fun ω => (u j y : ℂ) * (angFT ψ ω * Complex.exp (-(((⟪x, ω⟫ : ℝ) : ℂ) * I)) *
      Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I))) := fun j => (hint (t j)).const_mul _
  unfold lprErr
  rw [mul_sub, Finset.mul_sum, hz y]
  calc ∑ j, ((2 * Real.pi) ^ Module.finrank ℝ V : ℝ) * ((u j y : ℂ) * ψ (x - t j)) -
        ∫ ω, angFT ψ ω * Complex.exp (-(((⟪x, ω⟫ : ℝ) : ℂ) * I)) * Complex.exp (((⟪y, ω⟫ : ℝ) : ℂ) * I)
      = ∫ ω, (∑ j, (u j y : ℂ) * (angFT ψ ω * Complex.exp (-(((⟪x, ω⟫ : ℝ) : ℂ) * I)) *
          Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I)) - angFT ψ ω * Complex.exp (-(((⟪x, ω⟫ : ℝ) : ℂ) * I)) *
          Complex.exp (((⟪y, ω⟫ : ℝ) : ℂ) * I)) := by
        rw [integral_sub (integrable_finsetSum _ fun j _ => hj j) (hint y),
          integral_finsetSum _ fun j _ => hj j]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, ← hz (t j)]; ring
    _ = _ := by
        congr 1; ext ω
        rw [mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring

/-- **Pointwise bound on the kernel**: for `y ∈ K₁`,
`(2π)^d |E(x,y)| ≤ C_W (m+3) (C_W h)^{m+1} ∫ |𝓕ψ(ω)| |ω|^{m+1} dω`. -/
theorem IsLPRWeights.norm_lprErr_le {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) {ψ : V → ℂ} (hψ : IsCTaper ψ) (x : V) {y : V} (hy : y ∈ K₁) :
    (2 * Real.pi) ^ Module.finrank ℝ V * ‖lprErr t u ψ x y‖ ≤
      CW * (((m : ℝ) + 3) * (CW * h) ^ (m + 1)) * ∫ ω, ‖angFT ψ ω‖ * ‖ω‖ ^ (m + 1) := by
  have h1 := congrArg norm (lprErr_eq_integral hψ t u x y)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  rw [h1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hψ.integrable_angFT_mul_pow (m + 1)).const_mul _)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [norm_mul, norm_mul]
  have he : ‖Complex.exp (-(((⟪x, ω⟫ : ℝ) : ℂ) * I))‖ = 1 := by
    exact norm_exp_neg_ofReal_mul_I _
  rw [he, mul_one]
  calc ‖angFT ψ ω‖ * ‖∑ j, (u j y : ℂ) * Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I) -
        Complex.exp (((⟪y, ω⟫ : ℝ) : ℂ) * I)‖
      ≤ ‖angFT ψ ω‖ * (CW * (((m : ℝ) + 3) * (CW * h * ‖ω‖) ^ (m + 1))) := by
        gcongr; exact hW.norm_sum_exp_sub_le hy ω
    _ = _ := by rw [mul_pow (CW * h)]; ring

/-- **Support of the kernel**: for `y ∈ K₁` and `ψ` vanishing outside `B(0,r)`, `E(x,y) = 0` as soon as
`|x - y| > r + C_W h`. -/
theorem IsLPRWeights.lprErr_eq_zero {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) {ψ : V → ℂ} {r : ℝ} (hsupp : ∀ x, r < ‖x‖ → ψ x = 0)
    {x y : V} (hy : y ∈ K₁) (hxy : r + CW * h < ‖x - y‖) : lprErr t u ψ x y = 0 := by
  unfold lprErr
  have hCh : 0 ≤ CW * h := mul_nonneg hW.CW_nonneg hW.h_nonneg
  rw [hsupp (x - y) (by linarith), sub_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hu : u j y = 0
  · simp [hu]
  have hd : ‖t j - y‖ ≤ CW * h := by
    by_contra hc; exact hu (hW.support j y hy (not_le.1 hc))
  have : r < ‖x - t j‖ := by
    have := norm_sub_le (x - t j) (y - t j)
    rw [show x - t j - (y - t j) = x - y by abel, norm_sub_rev y] at this
    linarith
  rw [hsupp _ this, mul_zero]

end Err

/-- `∫⁻ |k| ≤ M ρ^d |B(0,1)|` for `|k| ≤ M` supported in a closed ball of radius `ρ`. -/
theorem lintegral_enorm_le_of_closedBall {k : V → ℂ} {x : V} {ρ M : ℝ} (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (hk : ∀ y, ‖k y‖ ≤ M) (hk0 : ∀ y, ρ < dist y x → k y = 0) :
    ∫⁻ y, ‖k y‖ₑ ≤ ENNReal.ofReal (M * ρ ^ Module.finrank ℝ V *
      (volume (Metric.closedBall (0 : V) 1)).toReal) := by
  have hfin : volume (Metric.closedBall (0 : V) 1) ≠ ⊤ := (isCompact_closedBall 0 1).measure_lt_top.ne
  calc ∫⁻ y, ‖k y‖ₑ ≤ ∫⁻ y, (Metric.closedBall x ρ).indicator (fun _ => ENNReal.ofReal M) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Metric.closedBall x ρ
        · rw [Set.indicator_of_mem hy, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hk y)
        · rw [hk0 y (by simpa [Metric.mem_closedBall] using hy)]; simp
    _ = ENNReal.ofReal M * volume (Metric.closedBall x ρ) :=
        lintegral_indicator_const measurableSet_closedBall _
    _ = _ := by
        set V₁ := (volume (Metric.closedBall (0 : V) 1)).toReal
        have hv : volume (Metric.closedBall (0 : V) 1) = ENNReal.ofReal V₁ :=
          (ENNReal.ofReal_toReal hfin).symm
        rw [Measure.addHaar_closedBall' volume x hρ, hv,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM]
        ring_nf

section Kernel
variable {ι : Type*} [Fintype ι]

open scoped Classical in
/-- The kernel restricted to `y ∈ K₁`. -/
def lprKer (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (ψ : V → ℂ) (x y : V) : ℂ :=
  if y ∈ K₁ then lprErr t u ψ x y else 0

theorem IsLPRWeights.measurable_lprKer {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) (hK₁ : MeasurableSet K₁) {ψ : V → ℂ} (hψ : Continuous ψ) :
    Measurable (Function.uncurry (lprKer t u K₁ ψ)) := by
  unfold lprKer lprErr
  refine Measurable.ite (hK₁.preimage measurable_snd) ?_ measurable_const
  refine (Finset.measurable_sum _ fun j _ => ?_).sub ?_
  · exact (Complex.measurable_ofReal.comp ((hW.measurable j).comp measurable_snd)).mul
      (hψ.measurable.comp (measurable_fst.sub_const _))
  · exact hψ.measurable.comp (measurable_fst.sub measurable_snd)

/-- Uniform bound on the kernel. -/
theorem IsLPRWeights.norm_lprKer_le {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) {ψ : V → ℂ} (hψ : IsCTaper ψ) (x y : V) :
    ‖lprKer t u K₁ ψ x y‖ ≤ ((2 * Real.pi) ^ Module.finrank ℝ V)⁻¹ *
      (CW * (((m : ℝ) + 3) * (CW * h) ^ (m + 1)) * ∫ ω, ‖angFT ψ ω‖ * ‖ω‖ ^ (m + 1)) := by
  have hJ : 0 ≤ ∫ ω, ‖angFT ψ ω‖ * ‖ω‖ ^ (m + 1) := integral_nonneg fun _ => by positivity
  have hCW := hW.CW_nonneg; have hh := hW.h_nonneg
  unfold lprKer
  split_ifs with hy
  · rw [le_inv_mul_iff₀ (by positivity)]; exact hW.norm_lprErr_le hψ x hy
  · simp only [norm_zero]; positivity

theorem IsLPRWeights.lprKer_eq_zero {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) {ψ : V → ℂ} {r : ℝ} (hsupp : ∀ x, r < ‖x‖ → ψ x = 0)
    {x y : V} (hxy : r + CW * h < ‖x - y‖) : lprKer t u K₁ ψ x y = 0 := by
  unfold lprKer
  split_ifs with hy
  · exact hW.lprErr_eq_zero hsupp hy hxy
  · rfl

/-- The function `F(x) = ∫ K(x,y) g(y) dy = ∑_j a_j(g) ψ(x - t_j) - (ψ * g)(x)`. -/
theorem IsLPRWeights.integral_lprKer_mul {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) {ψ : V → ℂ} (hψ : IsCTaper ψ) {g : V → ℂ} (hg : Integrable g)
    (hgs : ∀ x, x ∉ K₁ → g x = 0) (x : V) :
    ∫ y, lprKer t u K₁ ψ x y * g y =
      ∑ j, lprCoef u g j * ψ (x - t j) - ∫ y, ψ (x - y) * g y := by
  have hψc : Continuous ψ := hψ.smooth.continuous
  obtain ⟨Cψ, hCψ⟩ := hψc.bounded_above_of_compact_support hψ.compact
  have hb : Integrable (fun y => ψ (x - y) * g y) :=
    hg.bdd_mul (c := Cψ) (by fun_prop) (Filter.Eventually.of_forall fun y => hCψ _)
  have e : ∀ y, lprKer t u K₁ ψ x y * g y =
      ∑ j, ((u j y : ℂ) * g y) * ψ (x - t j) - ψ (x - y) * g y := by
    intro y
    unfold lprKer lprErr
    split_ifs with hy
    · rw [sub_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    · simp [hgs y hy]
  simp_rw [e]
  rw [integral_sub (integrable_finsetSum _ fun j _ => (hW.integrable_mul hg hgs j).mul_const _) hb,
    integral_finsetSum _ fun j _ => (hW.integrable_mul hg hgs j).mul_const _]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [integral_mul_const]; rfl

end Kernel

/-- **Plancherel for a taper, norm form**: `∫ |𝓕F|² = (2π)^d ∫ |F|²`. -/
theorem IsCTaper.integral_sq_angFT {F : V → ℂ} (hF : IsCTaper F) :
    ∫ ω, ‖angFT F ω‖ ^ 2 = (2 * Real.pi) ^ Module.finrank ℝ V * ∫ x, ‖F x‖ ^ 2 := by
  have h := angFT_plancherel hF.toSchwartz hF.toSchwartz
  simp only [IsCTaper.coe_toSchwartz, Complex.conj_mul'] at h
  have e1 : ∫ ω, ((‖angFT F ω‖ : ℂ)) ^ 2 = ((∫ ω, ‖angFT F ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; push_cast; rfl
  have e2 : ∫ x, ((‖F x‖ : ℂ)) ^ 2 = ((∫ x, ‖F x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; push_cast; rfl
  rw [e1, e2, ← Complex.ofReal_mul] at h
  exact_mod_cast h

/-- The convolution `x ↦ ∫ ψ(x-y) g(y) dy` of a taper with an integrable function is smooth. -/
theorem IsCTaper.contDiff_conv {ψ : V → ℂ} (hψ : IsCTaper ψ) {g : V → ℂ} (hg : Integrable g) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∫ y, ψ (x - y) * g y) := by
  have h := hψ.compact.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
    (n := ⊤) hψ.smooth hg.locallyIntegrable
  convert h using 1
  ext x
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  rw [← integral_sub_left_eq_self (fun t => ψ t * g (x - t)) (μ := volume) x]
  simp

/-- The product integrand `(x,y) ↦ e^{i⟨x,ω⟩} ψ(x-y) g(y)` is integrable. -/
theorem IsCTaper.integrable_prod_conv {ψ : V → ℂ} (hψ : IsCTaper ψ) {g : V → ℂ} (hg : Integrable g)
    (ω : V) : Integrable (fun p : V × V => Complex.exp (((⟪p.1, ω⟫ : ℝ) : ℂ) * I) *
      (ψ (p.1 - p.2) * g p.2)) (volume.prod volume) := by
  have hψi : Integrable ψ := hψ.smooth.continuous.integrable_of_hasCompactSupport hψ.compact
  have h := hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hψi (μ := volume) (ν := volume)
  have hc : Continuous fun p : V × V => Complex.exp (((⟪p.1, ω⟫ : ℝ) : ℂ) * I) := by fun_prop
  refine (h.bdd_mul (c := 1) hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p =>
    (Complex.norm_exp_ofReal_mul_I _).le)).congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  ring

/-- **Fourier transform of a convolution** (angular form): `𝓕(ψ * g) = 𝓕ψ · 𝓕g`. -/
theorem IsCTaper.angFT_conv {ψ : V → ℂ} (hψ : IsCTaper ψ) {g : V → ℂ} (hg : Integrable g) (ω : V) :
    angFT (fun x => ∫ y, ψ (x - y) * g y) ω = angFT ψ ω * angFT g ω := by
  unfold angFT
  have hp := hψ.integrable_prod_conv hg ω
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hp]
  congr 1; ext y
  have := angFT_translate ψ y ω
  unfold angFT at this
  calc ∫ x, Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * (ψ (x - y) * g y)
      = (∫ x, Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * ψ (x - y)) * g y := by
        rw [← integral_mul_const]; congr 1; ext x; ring
    _ = _ := by rw [this]; ring

section FFun
variable {ι : Type*} [Fintype ι]

/-- `F = ψ * ν`, `ν = ∑_j a_j(g) δ_{t_j} - g dx`, written as `F(x) = ∫ K(x,y) g(y) dy`. -/
def lprF (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (ψ : V → ℂ) (g : V → ℂ) (x : V) : ℂ :=
  ∫ y, lprKer t u K₁ ψ x y * g y

theorem IsLPRWeights.lprF_eq {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) {ψ : V → ℂ} (hψ : IsCTaper ψ) {g : V → ℂ} (hg : Integrable g)
    (hgs : ∀ x, x ∉ K₁ → g x = 0) :
    lprF t u K₁ ψ g = fun x => ∑ j, lprCoef u g j * ψ (x - t j) - ∫ y, ψ (x - y) * g y :=
  funext fun x => hW.integral_lprKer_mul hψ hg hgs x

/-- `F` is a taper (smooth, compactly supported) when `K₁` is compact. -/
theorem IsLPRWeights.isCTaper_lprF {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) (hK₁ : IsCompact K₁) {ψ : V → ℂ} (hψ : IsCTaper ψ) {r : ℝ}
    (hsupp : ∀ x, r < ‖x‖ → ψ x = 0) {g : V → ℂ} (hg : Integrable g) (hgs : ∀ x, x ∉ K₁ → g x = 0) :
    IsCTaper (lprF t u K₁ ψ g) where
  smooth := by
    rw [hW.lprF_eq hψ hg hgs]
    refine ContDiff.sub (ContDiff.sum fun j _ => contDiff_const.mul
      (hψ.smooth.comp (contDiff_id.sub contDiff_const))) (hψ.contDiff_conv hg)
  compact := by
    refine HasCompactSupport.intro (hK₁.cthickening (r := r + CW * h)) fun x hx => ?_
    unfold lprF
    have : ∀ y, lprKer t u K₁ ψ x y * g y = 0 := by
      intro y
      by_cases hy : y ∈ K₁
      · have hd : r + CW * h < dist x y := by
          by_contra hc; exact hx (Metric.mem_cthickening_of_dist_le x y _ K₁ hy (not_lt.1 hc))
        rw [hW.lprKer_eq_zero hsupp (by rwa [← dist_eq_norm]), zero_mul]
      · rw [hgs y hy, mul_zero]
    simp [this]

/-- **`𝓕F = 𝓕ψ · (𝓜g - 𝓕g)`**. -/
theorem IsLPRWeights.angFT_lprF {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) {ψ : V → ℂ} (hψ : IsCTaper ψ) {g : V → ℂ} (hg : Integrable g)
    (hgs : ∀ x, x ∉ K₁ → g x = 0) (ω : V) :
    angFT (lprF t u K₁ ψ g) ω = angFT ψ ω * (lprM t u g ω - angFT g ω) := by
  rw [hW.lprF_eq hψ hg hgs]
  have hτ : ∀ z : V, Integrable (fun x => Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * ψ (x - z)) := fun z =>
    ((hψ.translate z).smooth.continuous.integrable_of_hasCompactSupport (hψ.translate z).compact).bdd_mul
      (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have hC : Integrable (fun x => Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * ∫ y, ψ (x - y) * g y) := by
    have := (hψ.integrable_prod_conv hg ω).integral_prod_left
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; rw [integral_const_mul]
  have hconv := hψ.angFT_conv hg ω
  unfold angFT at hconv ⊢
  have hj : ∀ j, Integrable (fun x => lprCoef u g j *
      (Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * ψ (x - t j))) := fun j => (hτ (t j)).const_mul _
  calc ∫ x, Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) *
        (∑ j, lprCoef u g j * ψ (x - t j) - ∫ y, ψ (x - y) * g y)
      = ∫ x, (∑ j, lprCoef u g j * (Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * ψ (x - t j)) -
          Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * ∫ y, ψ (x - y) * g y) := by
        congr 1; ext x; rw [mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ j, lprCoef u g j * (∫ x, Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * ψ (x - t j))) -
          ∫ x, Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * ∫ y, ψ (x - y) * g y := by
        rw [integral_sub (integrable_finsetSum _ fun j _ => hj j) hC, integral_finsetSum _ fun j _ => hj j]
        congr 1
        exact Finset.sum_congr rfl fun j _ => integral_const_mul (lprCoef u g j) _
    _ = _ := by
        rw [hconv]
        have ht : ∀ j, ∫ x, Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * ψ (x - t j) =
            Complex.exp (((⟪t j, ω⟫ : ℝ) : ℂ) * I) * ∫ x, Complex.exp (((⟪x, ω⟫ : ℝ) : ℂ) * I) * ψ x := by
          intro j
          have := angFT_translate ψ (t j) ω
          unfold angFT at this
          exact this
        rw [Finset.sum_congr rfl (fun j _ => by rw [ht j])]
        unfold lprM
        rw [mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring

end FFun

/-- **`lem:quL2` (error in `L²` over a band)**: under (W1)–(W4) with `K₁` compact, for `Ω > 0` with
`Ω h ≤ 1` and `g ∈ L¹ ∩ L²` vanishing off `K₁`,
`∫_{|ω| ≤ Ω} |𝓜g - 𝓕g|² ≤ C (hΩ)^{2m+2} ‖g‖₂²`, with `C` depending only on `C_W`, `m` and the space.
Proof as in the paper: the mollifier `ψ = η_{Ω/b}`, Plancherel for `F = ψ * (∑ a_j δ_{t_j} - g)`,
the Fourier representation of the kernel `E(x,y)` with the Taylor bound, and **Schur's test**. -/
theorem lprM_sub_angFT_band_le (CW : ℝ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → ∀ {Ω : ℝ}, 0 < Ω → Ω * h ≤ 1 →
      ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) →
        ∫ ω in Metric.closedBall (0 : V) Ω, ‖lprM t u g ω - angFT g ω‖ ^ 2 ≤
          C * (h * Ω) ^ (2 * m + 2) * ∫ x, ‖g x‖ ^ 2 := by
  obtain ⟨η, hη, hsupp, b, hb, c₀, hc₀, hlow⟩ := exists_bump_angFT_ge (V := V)
  set d := Module.finrank ℝ V
  set Jη := ∫ ζ, ‖angFT η ζ‖ * ‖ζ‖ ^ (m + 1)
  set V₁ := (volume (Metric.closedBall (0 : V) 1)).toReal
  have hJη : 0 ≤ Jη := integral_nonneg fun _ => by positivity
  have hV₁ : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hpi : 0 < (2 * Real.pi) ^ d := by positivity
  set K₀ := ((2 * Real.pi) ^ d)⁻¹ * (|CW| * (((m : ℝ) + 3) * |CW| ^ (m + 1))) * Jη / b ^ (d + (m + 1)) *
    (b / 2 + |CW|) ^ d * V₁
  have hK₀ : 0 ≤ K₀ := by positivity
  refine ⟨(2 * Real.pi) ^ d * K₀ ^ 2 / c₀, by positivity,
    fun {ι} _ t u K₁ h κ hW hK₁ Ω hΩ hΩh g hg2 hg hgs => ?_⟩
  have hCW := hW.CW_nonneg
  have hh := hW.h_nonneg
  have hK₀def : K₀ = ((2 * Real.pi) ^ d)⁻¹ * (CW * (((m : ℝ) + 3) * CW ^ (m + 1))) * Jη /
      b ^ (d + (m + 1)) * (b / 2 + CW) ^ d * V₁ := by simp only [K₀, abs_of_nonneg hCW]
  -- the mollifier
  set s := Ω / b with hs_def
  have hs : 0 < s := div_pos hΩ hb
  set ψ := dilate s η
  have hψ : IsCTaper ψ := hη.dilate hs.ne'
  set r := (1 / 2) / s
  have hsuppψ : ∀ x, r < ‖x‖ → ψ x = 0 := fun x hx => dilate_eq_zero hsupp hs x hx
  have hlowψ : ∀ ω : V, ‖ω‖ ≤ Ω → c₀ ≤ ‖angFT ψ ω‖ ^ 2 := by
    intro ω hω
    rw [angFT_dilate η hs]
    refine hlow _ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), hs_def, inv_div]
    calc b / Ω * ‖ω‖ ≤ b / Ω * Ω := by gcongr
      _ = b := by field_simp
  have hJψ : ∫ ω, ‖angFT ψ ω‖ * ‖ω‖ ^ (m + 1) = s ^ (d + (m + 1)) * Jη :=
    integral_angFT_dilate_mul_pow η hs (m + 1)
  -- Schur constants
  set ρ := r + CW * h
  have hr : r = b / (2 * Ω) := by
    simp only [r, hs_def]
    rw [div_div_eq_mul_div]; ring
  have hρ0 : 0 ≤ ρ := by rw [show ρ = r + CW * h from rfl, hr]; positivity
  have hρ : ρ ≤ (b / 2 + CW) / Ω := by
    rw [show ρ = r + CW * h from rfl, hr]
    have : CW * h ≤ CW / Ω := by
      rw [le_div_iff₀ hΩ]; nlinarith
    calc b / (2 * Ω) + CW * h ≤ b / (2 * Ω) + CW / Ω := by linarith
      _ = (b / 2 + CW) / Ω := by field_simp
  set ME := ((2 * Real.pi) ^ d)⁻¹ * (CW * (((m : ℝ) + 3) * (CW * h) ^ (m + 1)) *
    ∫ ω, ‖angFT ψ ω‖ * ‖ω‖ ^ (m + 1))
  have hME : 0 ≤ ME := by
    have : 0 ≤ ∫ ω, ‖angFT ψ ω‖ * ‖ω‖ ^ (m + 1) := integral_nonneg fun _ => by positivity
    positivity
  set A := ME * ρ ^ d * V₁
  have hA0 : 0 ≤ A := by positivity
  have hAK : A ≤ K₀ * (h * Ω) ^ (m + 1) := by
    have hρd : ρ ^ d ≤ ((b / 2 + CW) / Ω) ^ d := pow_le_pow_left₀ hρ0 hρ d
    calc A = ((2 * Real.pi) ^ d)⁻¹ * (CW * (((m : ℝ) + 3) * (CW * h) ^ (m + 1)) *
          (s ^ (d + (m + 1)) * Jη)) * ρ ^ d * V₁ := by simp only [A, ME, hJψ]
      _ ≤ ((2 * Real.pi) ^ d)⁻¹ * (CW * (((m : ℝ) + 3) * (CW * h) ^ (m + 1)) *
          (s ^ (d + (m + 1)) * Jη)) * ((b / 2 + CW) / Ω) ^ d * V₁ := by gcongr
      _ = K₀ * (h * Ω) ^ (m + 1) := by
          rw [hK₀def, hs_def, div_pow, div_pow, mul_pow, mul_pow, pow_add Ω]
          field_simp
          ring
  -- the kernel and Schur's test
  set K := lprKer t u K₁ ψ
  have hKm : Measurable (Function.uncurry K) :=
    hW.measurable_lprKer hK₁.measurableSet hψ.smooth.continuous
  have hKb : ∀ x y, ‖K x y‖ ≤ ME := fun x y => hW.norm_lprKer_le hψ x y
  have hAx : ∀ x, ∫⁻ y, ‖K x y‖ₑ ≤ ENNReal.ofReal A := fun x =>
    lintegral_enorm_le_of_closedBall hρ0 hME (hKb x) fun y hy =>
      hW.lprKer_eq_zero hsuppψ (by rwa [← dist_eq_norm, dist_comm])
  have hBy : ∀ y, ∫⁻ x, ‖K x y‖ₑ ≤ ENNReal.ofReal A := fun y =>
    lintegral_enorm_le_of_closedBall hρ0 hME (fun x => hKb x y) fun x hx =>
      hW.lprKer_eq_zero hsuppψ (by rwa [← dist_eq_norm])
  have hSchur := schur_test K g hKm hg2 hA0 hA0 hAx hBy
  -- Plancherel
  have hF := hW.isCTaper_lprF hK₁ hψ hsuppψ hg hgs
  have hPl := hF.integral_sq_angFT
  have hFint := hF.integrable_sq_angFT
  have hI : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have key : c₀ * ∫ ω in Metric.closedBall (0 : V) Ω, ‖lprM t u g ω - angFT g ω‖ ^ 2 ≤
      (2 * Real.pi) ^ d * (A * A * ∫ x, ‖g x‖ ^ 2) := by
    calc c₀ * ∫ ω in Metric.closedBall (0 : V) Ω, ‖lprM t u g ω - angFT g ω‖ ^ 2
        = ∫ ω in Metric.closedBall (0 : V) Ω, c₀ * ‖lprM t u g ω - angFT g ω‖ ^ 2 :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ ω in Metric.closedBall (0 : V) Ω, ‖angFT (lprF t u K₁ ψ g) ω‖ ^ 2 := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
            hFint.integrableOn ((ae_restrict_iff' measurableSet_closedBall).2
              (Filter.Eventually.of_forall fun ω hω => ?_))
          dsimp only
          rw [hW.angFT_lprF hψ hg hgs, norm_mul, mul_pow]
          gcongr
          exact hlowψ ω (by simpa using hω)
      _ ≤ ∫ ω, ‖angFT (lprF t u K₁ ψ g) ω‖ ^ 2 :=
          setIntegral_le_integral hFint (Filter.Eventually.of_forall fun _ => by positivity)
      _ = (2 * Real.pi) ^ d * ∫ x, ‖lprF t u K₁ ψ g x‖ ^ 2 := hPl
      _ ≤ (2 * Real.pi) ^ d * (A * A * ∫ x, ‖g x‖ ^ 2) := by
          gcongr
          exact hSchur
  rw [← mul_le_mul_iff_of_pos_left hc₀]
  refine key.trans ?_
  have hAA : A * A ≤ (K₀ * (h * Ω) ^ (m + 1)) ^ 2 := by
    rw [← sq]; exact pow_le_pow_left₀ hA0 hAK 2
  calc (2 * Real.pi) ^ d * (A * A * ∫ x, ‖g x‖ ^ 2)
      ≤ (2 * Real.pi) ^ d * ((K₀ * (h * Ω) ^ (m + 1)) ^ 2 * ∫ x, ‖g x‖ ^ 2) := by gcongr
    _ = c₀ * ((2 * Real.pi) ^ d * K₀ ^ 2 / c₀ * (h * Ω) ^ (2 * m + 2) * ∫ x, ‖g x‖ ^ 2) := by
        field_simp
        ring

end QuL2

section Monotone

/-- `x ↦ 2^x/(1 - 2^x/2^N)` is monotone below `N`. -/
lemma geomRatio_mono {s s' : ℝ} {N : ℕ} (hss : s ≤ s') (hs' : (2 : ℝ) ^ s' < 2 ^ N) :
    (2 : ℝ) ^ s / (1 - 2 ^ s / 2 ^ N) ≤ 2 ^ s' / (1 - 2 ^ s' / 2 ^ N) := by
  have h1 : (2 : ℝ) ^ s ≤ 2 ^ s' := Real.rpow_le_rpow_of_exponent_le (by norm_num) hss
  have h2 : 0 < 1 - (2 : ℝ) ^ s' / 2 ^ N := by
    have : (2 : ℝ) ^ s' / 2 ^ N < 1 := by rw [div_lt_one (by positivity)]; exact hs'
    linarith
  have h3 : 1 - (2 : ℝ) ^ s' / 2 ^ N ≤ 1 - 2 ^ s / 2 ^ N := by
    have : (2 : ℝ) ^ s / 2 ^ N ≤ 2 ^ s' / 2 ^ N := div_le_div_of_nonneg_right h1 (by positivity)
    linarith
  exact div_le_div₀ (by positivity) h1 h2 h3

/-- `S(d, β)` is antitone in `β` on `2β > d`. -/
lemma dyadicSum_anti {d : ℕ} {β β' : ℝ} (hβ : (d : ℝ) < 2 * β) (hββ : β ≤ β') : dyadicSum d β' ≤ dyadicSum d β := by
  refine (summable_dyadic (by linarith)).tsum_le_tsum (fun i => ?_) (summable_dyadic hβ)
  have h : (2 : ℝ) ^ ((d : ℝ) - 2 * β') ≤ 2 ^ ((d : ℝ) - 2 * β) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  gcongr

end Monotone

end GaussianLean.Taper
