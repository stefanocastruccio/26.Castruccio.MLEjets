import GaussianLean.Moments.ArconesCoefficients
/-!
# The mean of a log-periodogram ordinate: Lipschitz dependence on the pseudo-covariance
(from the companion paper, Lemma `gridpilot`, "mean term": `E log|X_{2k}|² - E log|X_k|² = log(v_{2k}/v_k) + O(|Π|/v)`)

For `X = ∑_t w_t y_t`, `y ∼ N(0, S)`, with `v = E|X|²`, `Π = E X²` and `|Π| ≤ v/2`:
`|E log|X|² - log(v/2) - c₀| ≤ 2|Π|/v`, `c₀ = E log(U² + V²)` for independent standard normals `U, V`.

* `abs_log_one_add_le`: `|log(1+x)| ≤ 2|x|` for `|x| ≤ 1/2`.
* `abs_integral_log_dot_sq_sub_le` (real form): `A = a·y`, `B = b·y` uncorrelated with variances `λ₁, λ₂`:
  `|E log(A² + B²) - log((λ₁+λ₂)/2) - c₀| ≤ 2|λ₁-λ₂|/(λ₁+λ₂)` (pointwise bound after standardising; the law of the
  standardised pair is `N(0,1) ⊗ N(0,1)` by Gaussian independence).
* **`abs_integral_logNormSqCoef_sub_le`** (complex form), by rotating `X` so that `Π` becomes real.
-/

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Real Topology ComplexConjugate

noncomputable section

namespace GaussianLean

variable {n : ℕ}

/-- `c₀ = E log(U² + V²)`, `U, V` independent `N(0,1)`. -/
def logChiTwoMean : ℝ :=
  ∫ p : ℝ × ℝ, Real.log (p.1 ^ 2 + p.2 ^ 2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- `|log(1+x)| ≤ 2|x|` for `|x| ≤ 1/2`. -/
lemma abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx' := abs_le.1 hx
  have hpos : 0 < 1 + x := by linarith
  rw [abs_le]
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [this] at h
    have h2 : -(2 * |x|) ≤ x / (1 + x) := by
      rw [le_div_iff₀ hpos]
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0]; nlinarith
      · rw [abs_of_nonpos h0]; nlinarith
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith [le_abs_self x, abs_nonneg x]

lemma bil_smul_left (S : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (a b : Fin n → ℝ) :
    bil S (c • a) b = c * bil S a b := by
  simp only [bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma bil_smul_right (S : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (a b : Fin n → ℝ) :
    bil S a (c • b) = c * bil S a b := by
  simp only [bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Real form.** `A = a·y`, `B = b·y`, `y ∼ N(0,S)`, `Var A = λ₁ > 0`, `Var B = λ₂ > 0`, `Cov(A,B) = 0`,
`|λ₁ - λ₂| ≤ (λ₁+λ₂)/2`: `|E log(A²+B²) - log((λ₁+λ₂)/2) - c₀| ≤ 2|λ₁-λ₂|/(λ₁+λ₂)`. -/
theorem abs_integral_log_dot_sq_sub_le {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (a b : Fin n → ℝ)
    (h1 : 0 < bil S a a) (h2 : 0 < bil S b b) (h12 : bil S a b = 0)
    (ht : |bil S a a - bil S b b| ≤ (bil S a a + bil S b b) / 2) :
    |∫ y, Real.log ((a ⬝ᵥ y.ofLp) ^ 2 + (b ⬝ᵥ y.ofLp) ^ 2) ∂(multivariateGaussian 0 S) -
        Real.log ((bil S a a + bil S b b) / 2) - logChiTwoMean| ≤
      2 * |bil S a a - bil S b b| / (bil S a a + bil S b b) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  set l1 := bil S a a
  set l2 := bil S b b
  set s := l1 + l2
  have hs : 0 < s := by positivity
  set t := (l1 - l2) / s
  have htt : |t| ≤ 1 / 2 := by
    simp only [t]; rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; linarith
  set a' : Fin n → ℝ := (Real.sqrt l1)⁻¹ • a
  set b' : Fin n → ℝ := (Real.sqrt l2)⁻¹ • b
  set U : EuclideanSpace ℝ (Fin n) → ℝ := fun y => a' ⬝ᵥ y.ofLp
  set V : EuclideanSpace ℝ (Fin n) → ℝ := fun y => b' ⬝ᵥ y.ofLp
  have hs1 : 0 < Real.sqrt l1 := Real.sqrt_pos.2 h1
  have hs2 : 0 < Real.sqrt l2 := Real.sqrt_pos.2 h2
  have hA : ∀ y : EuclideanSpace ℝ (Fin n), a ⬝ᵥ y.ofLp = Real.sqrt l1 * U y := fun y => by
    simp only [U, a', smul_dotProduct, smul_eq_mul]; field_simp
  have hB : ∀ y : EuclideanSpace ℝ (Fin n), b ⬝ᵥ y.ofLp = Real.sqrt l2 * V y := fun y => by
    simp only [V, b', smul_dotProduct, smul_eq_mul]; field_simp
  have hU : HasGaussianLaw U μ := hasGaussianLaw_dot S a'
  have hV : HasGaussianLaw V μ := hasGaussianLaw_dot S b'
  -- the standardised pair is `N(0,1) ⊗ N(0,1)`
  have hvar : ∀ (c : Fin n → ℝ) (lc : ℝ), bil S c c = lc → 0 < lc →
      Var[fun y : EuclideanSpace ℝ (Fin n) => ((Real.sqrt lc)⁻¹ • c) ⬝ᵥ y.ofLp; μ] = 1 := by
    intro c lc hc hlc
    rw [← covariance_self (hasGaussianLaw_dot S _).aemeasurable, cov_dot hS, bil_smul_left, bil_smul_right, hc]
    have := Real.sq_sqrt hlc.le
    field_simp; linarith
  have hlaw : ∀ (c : Fin n → ℝ) (lc : ℝ), bil S c c = lc → 0 < lc →
      μ.map (fun y : EuclideanSpace ℝ (Fin n) => ((Real.sqrt lc)⁻¹ • c) ⬝ᵥ y.ofLp) = gaussianReal 0 1 := by
    intro c lc hc hlc
    rw [(hasGaussianLaw_dot S _).map_eq_gaussianReal, integral_dot, hvar c lc hc hlc]
    simp
  have hpair : HasGaussianLaw (fun y => (U y, V y)) μ := by
    have hid := IsGaussian.hasGaussianLaw_id (μ := μ)
    have h := hid.map_fun ((innerSL ℝ (WithLp.toLp 2 a' : EuclideanSpace ℝ (Fin n))).prod
      (innerSL ℝ (WithLp.toLp 2 b' : EuclideanSpace ℝ (Fin n))))
    convert h using 1
    funext y
    simp [U, V, PiLp.inner_apply, dotProduct, mul_comm]
  have hcov : cov[U, V; μ] = 0 := by
    simp only [U, V]
    rw [cov_dot hS, bil_smul_left, bil_smul_right, h12]; ring
  have hind := hpair.indepFun_of_covariance_eq_zero hcov
  have hmap : μ.map (fun y => (U y, V y)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 hind, hlaw a l1 rfl h1,
      hlaw b l2 rfl h2]
  have hg : Measurable fun p : ℝ × ℝ => Real.log (p.1 ^ 2 + p.2 ^ 2) := Real.measurable_log.comp (by fun_prop)
  have hc0 : ∫ y, Real.log (U y ^ 2 + V y ^ 2) ∂μ = logChiTwoMean := by
    rw [logChiTwoMean, ← hmap, integral_map hpair.aemeasurable hg.aestronglyMeasurable]
  -- `U ≠ 0` a.s.
  have hU0 : ∀ᵐ y ∂μ, U y ≠ 0 := by
    have : ∀ᵐ x ∂(gaussianReal 0 1), x ≠ 0 := by
      haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact compl_mem_ae_iff.2 (measure_singleton 0)
    rw [← hlaw a l1 rfl h1] at this
    exact (ae_map_iff hU.aemeasurable (measurableSet_singleton (0 : ℝ)).compl).1 this
  -- the pointwise bound
  have hpt : ∀ᵐ y ∂μ, |Real.log ((a ⬝ᵥ y.ofLp) ^ 2 + (b ⬝ᵥ y.ofLp) ^ 2) - Real.log (s / 2) -
      Real.log (U y ^ 2 + V y ^ 2)| ≤ 2 * |t| := by
    filter_upwards [hU0] with y hy
    set q := U y ^ 2 + V y ^ 2
    have hq : 0 < q := by have := pow_pos (abs_pos.2 hy) 2; rw [sq_abs] at this; positivity
    set x := t * ((U y ^ 2 - V y ^ 2) / q)
    have hx : |x| ≤ |t| := by
      simp only [x]; rw [abs_mul]
      have : |(U y ^ 2 - V y ^ 2) / q| ≤ 1 := by
        rw [abs_div, abs_of_pos hq, div_le_one hq, abs_le]; constructor <;> nlinarith [sq_nonneg (U y), sq_nonneg (V y)]
      nlinarith [abs_nonneg t]
    have hx2 : |x| ≤ 1 / 2 := hx.trans htt
    have h1x : 0 < 1 + x := by linarith [(abs_le.1 hx2).1]
    have heq : (a ⬝ᵥ y.ofLp) ^ 2 + (b ⬝ᵥ y.ofLp) ^ 2 = (s / 2) * q * (1 + x) := by
      rw [hA, hB, mul_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
      simp only [x, t, q, s]; field_simp; ring
    rw [heq, Real.log_mul (by positivity) h1x.ne', Real.log_mul (by positivity) hq.ne']
    have := abs_log_one_add_le hx2
    have e : Real.log (s / 2) + Real.log q + Real.log (1 + x) - Real.log (s / 2) - Real.log q = Real.log (1 + x) := by
      ring
    rw [e]; linarith
  -- integrate
  have hiA : Integrable (fun y => Real.log ((a ⬝ᵥ y.ofLp) ^ 2 + (b ⬝ᵥ y.ofLp) ^ 2)) μ :=
    (memLp_log_sq_add_sq (hasGaussianLaw_dot S a) (hasGaussianLaw_dot S b)).integrable one_le_two
  have hiU : Integrable (fun y => Real.log (U y ^ 2 + V y ^ 2)) μ :=
    (memLp_log_sq_add_sq hU hV).integrable one_le_two
  have hint : ∫ y, (Real.log ((a ⬝ᵥ y.ofLp) ^ 2 + (b ⬝ᵥ y.ofLp) ^ 2) - Real.log (s / 2) -
      Real.log (U y ^ 2 + V y ^ 2)) ∂μ =
      ∫ y, Real.log ((a ⬝ᵥ y.ofLp) ^ 2 + (b ⬝ᵥ y.ofLp) ^ 2) ∂μ - Real.log (s / 2) - logChiTwoMean := by
    have i1 := integral_sub (μ := μ) (f := fun y => Real.log ((a ⬝ᵥ y.ofLp) ^ 2 + (b ⬝ᵥ y.ofLp) ^ 2) -
      Real.log (s / 2)) (g := fun y => Real.log (U y ^ 2 + V y ^ 2)) (hiA.sub (integrable_const _)) hiU
    have i2 := integral_sub (μ := μ) (f := fun y => Real.log ((a ⬝ᵥ y.ofLp) ^ 2 + (b ⬝ᵥ y.ofLp) ^ 2))
      (g := fun _ => Real.log (s / 2)) hiA (integrable_const _)
    simp only at i1 i2
    rw [i1, i2, integral_const, hc0]
    simp
  rw [← hint]
  have hb := norm_integral_le_of_norm_le_const (μ := μ) (C := 2 * |t|) (by
    filter_upwards [hpt] with y hy; rwa [Real.norm_eq_abs])
  simp only [probReal_univ, mul_one, Real.norm_eq_abs] at hb
  refine hb.trans (le_of_eq ?_)
  simp only [t]; rw [abs_div, abs_of_pos hs]; ring

/-- **Complex form.** For `X = ∑ w_t y_t`, `y ∼ N(0,S)`, `v = E|X|² > 0`, `Π = EX²` with `|Π| ≤ v/2`:
`|E log|X|² - log(v/2) - c₀| ≤ 2|Π|/v`. -/
theorem abs_integral_logNormSqCoef_sub_le {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (w : Fin n → ℂ)
    (hv : 0 < (coefCov S w w).re) (hP : ‖coefPCov S w w‖ ≤ (coefCov S w w).re / 2) :
    |∫ y, logNormSqCoef w y ∂(multivariateGaussian 0 S) - Real.log ((coefCov S w w).re / 2) - logChiTwoMean| ≤
      2 * ‖coefPCov S w w‖ / (coefCov S w w).re := by
  set v := (coefCov S w w).re
  set Pi := coefPCov S w w
  -- a rotation `c`, `|c| = 1`, with `c² Π = |Π|`
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c ^ 2 * Pi = (‖Pi‖ : ℂ) := by
    by_cases h0 : Pi = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((‖Pi‖ : ℂ) / Pi) two_pos
      have hn : ‖Pi‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨c, ?_, ?_⟩
      · have : ‖c‖ ^ 2 = 1 := by
          rw [← norm_pow, hc, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hn]
        nlinarith [norm_nonneg c]
      · rw [hc]; field_simp
  set w' : Fin n → ℂ := fun t => c * w t
  have hval : ∀ x : Fin n → ℝ, coefVal w' x = c * coefVal w x := fun x => by
    simp only [coefVal, w', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hcc : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]; simp
  have hcov' : coefCov S w' w' = coefCov S w w := by
    simp only [coefCov, w', map_mul]
    have : ∀ x : ℂ, c * x * (conj c * conj x) = (c * conj c) * (x * conj x) := fun x => by ring
    rw [show (∑ t, ∑ u, c * w t * (conj c * conj (w u)) * (S t u : ℂ)) =
        ∑ t, ∑ u, (c * conj c) * (w t * conj (w u) * (S t u : ℂ)) from
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring, hcc]
    simp
  have hpcov' : coefPCov S w' w' = (‖Pi‖ : ℂ) := by
    rw [← hc2]
    simp only [coefPCov, w', Pi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  set a := reV w'
  set b := imV w'
  have hST : Sᵀ = S := by
    have h := hS.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have e1 : bil S a a + bil S b b = v := by
    have := coefCov_re S w' w'; rw [hcov'] at this; exact this.symm
  have e2 : bil S a a - bil S b b = ‖Pi‖ := by
    have := coefPCov_re S w' w'; rw [hpcov'] at this; simpa using this.symm
  have e3 : bil S a b = 0 := by
    have := coefPCov_im S w' w'; rw [hpcov', bil_comm hST] at this
    simp at this; linarith
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n), logNormSqCoef w y = Real.log ((a ⬝ᵥ y.ofLp) ^ 2 + (b ⬝ᵥ y.ofLp) ^ 2) :=
    fun y => by
      simp only [logNormSqCoef, a, b, ← re_coefVal, ← im_coefVal]
      congr 1
      rw [hval]
      have : (c * coefVal w y.ofLp).re ^ 2 + (c * coefVal w y.ofLp).im ^ 2 = Complex.normSq (c * coefVal w y.ofLp) := by
        rw [Complex.normSq_apply]; ring
      rw [this, Complex.normSq_mul, Complex.normSq_eq_norm_sq c, hc1]; ring
  have hP0 := norm_nonneg Pi
  have h1 : 0 < bil S a a := by linarith
  have h2 : 0 < bil S b b := by linarith
  have H := abs_integral_log_dot_sq_sub_le hS a b h1 h2 e3 (by rw [e2, e1, abs_of_nonneg hP0]; exact hP)
  rw [e1, e2, abs_of_nonneg hP0] at H
  simp_rw [hpt]
  exact H

end GaussianLean
