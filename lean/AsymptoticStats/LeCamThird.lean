import AsymptoticStats.WeakConvergence
import AsymptoticStats.ProbLimits

/-!
# Le Cam's third lemma

Le Cam's third lemma (van der Vaart 1998, Example 6.7) for a real statistic, on a sequence of
probability spaces `(Ω n)` with probability measures `Pₙ`, `Qₙ`, `Qₙ ≪ Pₙ`, likelihood ratio
`Lₙ = (dQₙ/dPₙ).toReal` and statistics `Xₙ : Ω n → ℝ`.

## Treatment of `log 0`

Instead of `log Lₙ` the statements take arbitrary real random variables `Λₙ` with
`Pₙ(Lₙ ≠ exp Λₙ) → 0` (outer measure). This covers `Λₙ` with `Lₙ = exp Λₙ` `Pₙ`-a.e.
(`..._of_ae_eq`), and `Λₙ = Real.log Lₙ` (Lean's convention `log 0 = 0`) as soon as
`Pₙ(Lₙ = 0) → 0` (`..._log`), which is what van der Vaart's convention `log 0 = -∞` amounts to.

## Bivariate Gaussian

The Gaussian limit of `(Xₙ, Λₙ)` is stated with Mathlib's `multivariateGaussian` on
`EuclideanSpace ℝ (Fin 2)`: mean `!₂[μ, -σ²/2]`, covariance `!![τ², c; c, σ²]` (positive
semidefinite), with `τ² = v`, `σ² = s : ℝ≥0`; the pair is `toLp 2 ![Xₙ, Λₙ]` and the limit is any
`W` with `HasLaw W (multivariateGaussian …) P'`.

## Main results

* `integral_cexp_inner_multivariateGaussian`: complex exponential moments of a multivariate
  Gaussian, `E exp(i⟪x,u⟫ + ⟪x,v⟫) = exp(i⟪m,u⟫ + ⟪m,v⟫ + (-uᵀSu + vᵀSv + 2i uᵀSv)/2)`;
* `integral_exp_mul_cexp_bivariateGaussian`: for `(X, Λ) ~ N((μ, -σ²/2), !![τ², c; c, σ²])`,
  `E[e^Λ e^{itX}] = exp(it(μ + c) - τ²t²/2)`;
* `charFun_map_eq_integral_rnDeriv`: `φ_{Xₙ under Qₙ}(t) = E_{Pₙ}[Lₙ e^{itXₙ}]`;
* `norm_integral_sub_trunc_le`: truncation bound `‖E[L e] - E[min(L,M) e]‖ ≤ 1 - E min(L,M)`;
* `tendsto_integral_trunc`, `tendsto_integral_trunc_limit`: the truncated integrals converge as
  `n → ∞` (weak convergence) and as `M → ∞` (dominated convergence);
* `tendsto_charFun_leCamThird`: **general Le Cam third lemma** (characteristic-function form):
  if `(Xₙ, Λₙ) ⇒ W` under `Pₙ` and `E e^{W₂} = 1`, then
  `φ_{Xₙ under Qₙ}(t) → E[e^{W₂} e^{itW₁}]`;
* `tendstoInDistribution_leCamThird_gaussian`: **Le Cam's third lemma**: if under `Pₙ`
  `(Xₙ, Λₙ) ⇒ N((μ, -σ²/2), !![τ², c; c, σ²])` then under `Qₙ`, `Xₙ ⇒ N(μ + c, τ²)`;
* `tendstoInDistribution_leCamThird_gaussian_of_ae_eq`,
  `tendstoInDistribution_leCamThird_gaussian_log`: the variants with `Lₙ = exp Λₙ` a.e., and
  with `Λₙ = log Lₙ` and `Pₙ(Lₙ = 0) → 0`.

The proof uses uniform integrability of `Lₙ` obtained from `E_{Pₙ} Lₙ = 1` and the limit
`E e^{W₂} = 1` (no contiguity argument is needed), and Lévy's continuity theorem.
-/

open MeasureTheory ProbabilityTheory Complex Filter Matrix WithLp
open scoped Topology BoundedContinuousFunction RealInnerProductSpace MatrixOrder

namespace AsymptoticStats

section Gauss
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `S` positive semidefinite and `R = √S` (`CFC.sqrt`), `(uᵀR)·(vᵀR) = uᵀSv`. -/
lemma vecMul_sqrt_dotProduct_vecMul_sqrt (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (u v : ι → ℝ) :
    (u ᵥ* CFC.sqrt S) ⬝ᵥ (v ᵥ* CFC.sqrt S) = u ⬝ᵥ S *ᵥ v := by
  have hR : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    have := (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [← dotProduct_mulVec, ← mulVec_transpose, hR, mulVec_mulVec,
    CFC.sqrt_mul_sqrt_self _ hS.nonneg]

/-- **Complex exponential moments of a multivariate Gaussian**: for `S` positive semidefinite and
real vectors `u, v`, `E exp(i⟪x,u⟫ + ⟪x,v⟫) = exp(i⟪m,u⟫ + ⟪m,v⟫ + (-uᵀSu + vᵀSv + 2i uᵀSv)/2)`
under `multivariateGaussian m S`. (The value of the complex mgf at `v + iu`.) -/
lemma integral_cexp_inner_multivariateGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef)
    (u v : EuclideanSpace ℝ ι) :
    ∫ x, cexp (⟪x, u⟫ * I + ⟪x, v⟫) ∂(multivariateGaussian m S)
      = cexp (⟪m, u⟫ * I + ⟪m, v⟫
          + ((-(u.ofLp ⬝ᵥ S *ᵥ u.ofLp) + v.ofLp ⬝ᵥ S *ᵥ v.ofLp : ℝ)
            + 2 * (u.ofLp ⬝ᵥ S *ᵥ v.ofLp : ℝ) * I) / 2) := by
  have hin : ∀ (y : ι → ℝ) (w : EuclideanSpace ℝ ι),
      ⟪m + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (toLp 2 y), w⟫
        = ⟪m, w⟫ + ∑ k, (w.ofLp ᵥ* CFC.sqrt S) k * y k := by
    intro y w
    rw [inner_add_left, real_inner_comm w (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (toLp 2 y)),
      inner_toEuclideanCLM, dotProduct_mulVec]
    rfl
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_apply, hin]
  set a := u.ofLp ᵥ* CFC.sqrt S
  set b := v.ofLp ᵥ* CFC.sqrt S
  have hpt : ∀ y : ι → ℝ, cexp ((((⟪m, u⟫ + ∑ k, a k * y k : ℝ)) : ℂ) * I
      + ((⟪m, v⟫ + ∑ k, b k * y k : ℝ) : ℂ))
      = cexp (⟪m, u⟫ * I + ⟪m, v⟫) * ∏ k, cexp ((a k * I + b k) * y k) := by
    intro y
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_right_comm _ I]
    ring
  simp only [hpt]
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (f := fun k (x : ℝ) => cexp ((a k * I + b k) * x))]
  have h1 : ∀ k, ∫ x, cexp ((a k * I + b k) * x) ∂(gaussianReal 0 1)
      = cexp ((a k * I + b k) ^ 2 / 2) := by
    intro k
    have := complexMGF_id_gaussianReal (μ := 0) (v := 1) (a k * I + b k)
    simp only [complexMGF, id] at this
    rw [this]; simp
  simp only [h1, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp only [← vecMul_sqrt_dotProduct_vecMul_sqrt S hS]
  simp only [dotProduct, a, b]
  push_cast
  simp only [add_sq, mul_pow, I_sq, Finset.sum_add_distrib, ← Finset.sum_div, Finset.mul_sum,
    Finset.sum_mul]
  ring_nf
  simp only [Finset.sum_neg_distrib]
  ring

end Gauss

/-- Approximation (`ε/3`) lemma: if `‖aₙ - b_{M,n}‖ ≤ r_{M,n}`, `b_{M,n} → B_M` and
`r_{M,n} → R_M` as `n → ∞`, `B_M → A` and `R_M → 0` as `M → ∞`, then `aₙ → A`. -/
lemma tendsto_of_approx {a : ℕ → ℂ} {A : ℂ} {b : ℕ → ℕ → ℂ} {B : ℕ → ℂ} {r : ℕ → ℕ → ℝ}
    {R : ℕ → ℝ} (hab : ∀ M n, ‖a n - b M n‖ ≤ r M n) (hb : ∀ M, Tendsto (b M) atTop (𝓝 (B M)))
    (hr : ∀ M, Tendsto (r M) atTop (𝓝 (R M))) (hB : Tendsto B atTop (𝓝 A))
    (hR : Tendsto R atTop (𝓝 0)) : Tendsto a atTop (𝓝 A) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM1, hM2⟩ := ((Metric.tendsto_nhds.1 hB (ε / 4) (by positivity)).and
    (Metric.tendsto_nhds.1 hR (ε / 4) (by positivity))).exists
  filter_upwards [Metric.tendsto_nhds.1 (hb M) (ε / 4) (by positivity),
    Metric.tendsto_nhds.1 (hr M) (ε / 4) (by positivity)] with n h1 h2
  rw [dist_eq_norm] at h1 hM1 ⊢
  rw [Real.dist_eq] at h2 hM2
  rw [sub_zero] at hM2
  have h3 := hab M n
  have h4 : ‖a n - A‖ ≤ ‖a n - b M n‖ + ‖b M n - B M‖ + ‖B M - A‖ :=
    (norm_sub_le_norm_sub_add_norm_sub _ (B M) _).trans
      (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _) |>.trans_eq (by ring)
  have := (abs_lt.1 h2).2
  have := (abs_lt.1 hM2).2
  linarith

/-- `min x M → x` as `M → ∞` through the naturals. -/
lemma tendsto_min_natCast (x : ℝ) : Tendsto (fun M : ℕ => min x M) atTop (𝓝 x) := by
  obtain ⟨N, hN⟩ := exists_nat_ge x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  exact (min_eq_left (hN.trans (by exact_mod_cast hM))).symm

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Change of measure for characteristic functions**: if `Qₙ ≪ Pₙ` then
`φ_{Xₙ under Qₙ}(t) = E_{Pₙ}[Lₙ e^{itXₙ}]` with `Lₙ = (dQₙ/dPₙ).toReal`. -/
lemma charFun_map_eq_integral_rnDeriv (hQP : ∀ n, Q n ≪ P n) {X : ∀ n, Ω n → ℝ}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (n : ℕ) (t : ℝ) :
    charFun ((Q n).map (X n)) t
      = ∫ ω, (((Q n).rnDeriv (P n) ω).toReal : ℂ) * cexp (t * X n ω * I) ∂(P n) := by
  rw [charFun_apply_real, integral_map ((hX n).mono_ac (hQP n)) (by fun_prop),
    ← integral_rnDeriv_smul (hQP n)]
  simp only [Complex.real_smul]

/-- **Truncation bound** (uniform integrability step): for `L ≥ 0` with `E L = 1`, `‖e‖ ≤ 1` and
`M ≥ 0`, `‖E[L e] - E[min(L, M) e]‖ ≤ 1 - E min(L, M)`. -/
lemma norm_integral_sub_trunc_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {L : α → ℝ} (hLm : Measurable L) (hL0 : ∀ ω, 0 ≤ L ω)
    (hLi : Integrable L μ) (h1 : ∫ ω, L ω ∂μ = 1) {e : α → ℂ} (he : AEStronglyMeasurable e μ)
    (hbd : ∀ ω, ‖e ω‖ ≤ 1) {M : ℝ} (hM : 0 ≤ M) :
    ‖∫ ω, (L ω : ℂ) * e ω ∂μ - ∫ ω, ((min (L ω) M : ℝ) : ℂ) * e ω ∂μ‖
      ≤ 1 - ∫ ω, min (L ω) M ∂μ := by
  have hmi : Integrable (fun ω => min (L ω) M) μ := by
    refine Integrable.of_bound (hLm.min measurable_const).aestronglyMeasurable M
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hL0 ω) hM)]
    exact min_le_right _ _
  have hA : Integrable (fun ω => (L ω : ℂ) * e ω) μ :=
    hLi.ofReal.mul_bdd he (ae_of_all _ hbd)
  have hB : Integrable (fun ω => ((min (L ω) M : ℝ) : ℂ) * e ω) μ :=
    hmi.ofReal.mul_bdd he (ae_of_all _ hbd)
  rw [← integral_sub hA hB]
  have hg : Integrable (fun ω => L ω - min (L ω) M) μ := hLi.sub hmi
  refine (norm_integral_le_of_norm_le hg (ae_of_all _ fun ω => ?_)).trans_eq ?_
  · rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
    exact mul_le_of_le_one_right (sub_nonneg.2 (min_le_left _ _)) (hbd ω)
  · rw [integral_sub hLi hmi, h1]

/-- Truncated integrals converge under weak convergence: if `(Xₙ, Λₙ) ⇒ W` under `Pₙ`, `Lₙ ≥ 0`
is measurable and `Pₙ(Lₙ ≠ exp Λₙ) → 0`, then for `M ≥ 0`,
`E_{Pₙ}[min(Lₙ, M) e^{itXₙ}] → E[min(e^{W₂}, M) e^{itW₁}]`. -/
lemma tendsto_integral_trunc {X Λ L : ∀ n, Ω n → ℝ} {W : Ω' → ℝ × ℝ}
    (hconv : TendstoInDistribution (fun n ω => (X n ω, Λ n ω)) atTop W P P')
    (hLm : ∀ n, Measurable (L n)) (hL0 : ∀ n ω, 0 ≤ L n ω)
    (hΛ : Tendsto (fun n => P n {ω | L n ω ≠ Real.exp (Λ n ω)}) atTop (𝓝 0))
    {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    Tendsto (fun n => ∫ ω, ((min (L n ω) M : ℝ) : ℂ) * cexp (t * X n ω * I) ∂(P n)) atTop
      (𝓝 (∫ ω, ((min (Real.exp (W ω).2) M : ℝ) : ℂ) * cexp (t * (W ω).1 * I) ∂P')) := by
  have hX : ∀ n, AEMeasurable (X n) (P n) := fun n => (hconv.forall_aemeasurable n).fst
  have hΛm : ∀ n, AEMeasurable (Λ n) (P n) := fun n => (hconv.forall_aemeasurable n).snd
  have hnorm : ∀ x : ℝ, ‖cexp (t * x * I)‖ = 1 := fun x => by
    rw [show (t : ℂ) * x * I = ((t * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  -- the bounded continuous test function
  have hcont : Continuous fun p : ℝ × ℝ =>
      ((min (Real.exp p.2) M : ℝ) : ℂ) * cexp (t * p.1 * I) := by
    fun_prop
  let f : ℝ × ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup _ hcont M (fun p => by
    rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_min (Real.exp_pos _).le hM)]
    exact min_le_right _ _)
  have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ hconv.forall_aemeasurable
    hconv.aemeasurable_limit).1 hconv f
  change Tendsto (fun n => ∫ ω, ((min (Real.exp (Λ n ω)) M : ℝ) : ℂ) * cexp (t * X n ω * I) ∂(P n))
    atTop (𝓝 (∫ ω, ((min (Real.exp (W ω).2) M : ℝ) : ℂ) * cexp (t * (W ω).1 * I) ∂P')) at h1
  -- the difference due to the exceptional sets
  have he : ∀ n, AEStronglyMeasurable (fun ω => cexp (t * X n ω * I)) (P n) := fun n =>
    (by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).comp_aestronglyMeasurable
      (hX n).aestronglyMeasurable
  have hi1 : ∀ n, Integrable (fun ω => ((min (L n ω) M : ℝ) : ℂ) * cexp (t * X n ω * I)) (P n) :=
    fun n => by
    refine Integrable.of_bound ?_ M (ae_of_all _ fun ω => ?_)
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((hLm n).min measurable_const).aestronglyMeasurable).mul (he n)
    · rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_min (hL0 n ω) hM)]
      exact min_le_right _ _
  have hi2 : ∀ n, Integrable
      (fun ω => ((min (Real.exp (Λ n ω)) M : ℝ) : ℂ) * cexp (t * X n ω * I)) (P n) := fun n => by
    refine Integrable.of_bound ?_ M (ae_of_all _ fun ω => ?_)
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((hΛm n).exp).min aemeasurable_const).aestronglyMeasurable).mul (he n)
    · rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_min (Real.exp_pos _).le hM)]
      exact min_le_right _ _
  have h2 : Tendsto (fun n => ∫ ω, ((min (L n ω) M : ℝ) : ℂ) * cexp (t * X n ω * I) ∂(P n)
      - ∫ ω, ((min (Real.exp (Λ n ω)) M : ℝ) : ℂ) * cexp (t * X n ω * I) ∂(P n)) atTop (𝓝 0) := by
    set T : ∀ n, Set (Ω n) := fun n => toMeasurable (P n) {ω | L n ω ≠ Real.exp (Λ n ω)}
    have hT : Tendsto (fun n => M * (P n).real (T n)) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hΛ
      simpa [T, measureReal_def, measure_toMeasurable, Function.comp_def] using
        this.const_mul M
    refine squeeze_zero_norm (fun n => ?_) hT
    rw [← integral_sub (hi1 n) (hi2 n)]
    have hTi : Integrable ((T n).indicator fun _ => M) (P n) :=
      (integrable_const M).indicator (measurableSet_toMeasurable _ _)
    refine (norm_integral_le_of_norm_le hTi (ae_of_all _ fun ω => ?_)).trans_eq ?_
    · rw [← sub_mul, norm_mul, hnorm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      by_cases hω : ω ∈ T n
      · rw [Set.indicator_of_mem hω]
        exact abs_sub_le_of_nonneg_of_le (le_min (hL0 n ω) hM) (min_le_right _ _)
          (le_min (Real.exp_pos _).le hM) (min_le_right _ _)
      · rw [Set.indicator_of_notMem hω]
        have : L n ω = Real.exp (Λ n ω) := by
          by_contra h
          exact hω (subset_toMeasurable _ _ h)
        simp [this]
    · rw [integral_indicator_const _ (measurableSet_toMeasurable _ _), smul_eq_mul, mul_comm]
  have := h1.add h2
  rw [add_zero] at this
  exact this.congr fun n => by ring

omit [IsProbabilityMeasure P'] in
/-- Removing the truncation in the limit: if `e^{W₂}` is integrable then
`E[min(e^{W₂}, M) e^{itW₁}] → E[e^{W₂} e^{itW₁}]` as `M → ∞` (dominated convergence). -/
lemma tendsto_integral_trunc_limit {W : Ω' → ℝ × ℝ} (hW : AEMeasurable W P')
    (hint : Integrable (fun ω => Real.exp (W ω).2) P') (t : ℝ) :
    Tendsto (fun M : ℕ => ∫ ω, ((min (Real.exp (W ω).2) M : ℝ) : ℂ) * cexp (t * (W ω).1 * I) ∂P')
      atTop (𝓝 (∫ ω, (Real.exp (W ω).2 : ℂ) * cexp (t * (W ω).1 * I) ∂P')) := by
  have hnorm : ∀ x : ℝ, ‖cexp (t * x * I)‖ = 1 := fun x => by
    rw [show (t : ℂ) * x * I = ((t * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  refine tendsto_integral_of_dominated_convergence (fun ω => Real.exp (W ω).2) (fun M => ?_) hint
    (fun M => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · have hc : Continuous fun p : ℝ × ℝ =>
        ((min (Real.exp p.2) (M : ℝ) : ℝ) : ℂ) * cexp (t * p.1 * I) := by fun_prop
    exact hc.comp_aestronglyMeasurable hW.aestronglyMeasurable
  · rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_min (Real.exp_pos _).le (Nat.cast_nonneg _))]
    exact min_le_left _ _
  · exact ((Complex.continuous_ofReal.tendsto _).comp (tendsto_min_natCast _)).mul_const _

/-- **Le Cam's third lemma, general form** (characteristic functions). Let `Qₙ ≪ Pₙ`,
`Lₙ = (dQₙ/dPₙ).toReal`, and `Λₙ` real with `Pₙ(Lₙ ≠ exp Λₙ) → 0`. If under `Pₙ`
`(Xₙ, Λₙ) ⇒ W = (W₁, W₂)` and `E e^{W₂} = 1`, then under `Qₙ` the characteristic function of `Xₙ`
converges to `t ↦ E[e^{W₂} e^{itW₁}]` (the characteristic function of the law
`B ↦ E[1_B(W₁) e^{W₂}]`). -/
theorem tendsto_charFun_leCamThird (hQP : ∀ n, Q n ≪ P n) {X Λ : ∀ n, Ω n → ℝ}
    {W : Ω' → ℝ × ℝ} (hconv : TendstoInDistribution (fun n ω => (X n ω, Λ n ω)) atTop W P P')
    (hΛ : Tendsto (fun n => P n {ω | ((Q n).rnDeriv (P n) ω).toReal ≠ Real.exp (Λ n ω)}) atTop
      (𝓝 0))
    (hmean : ∫ ω, Real.exp (W ω).2 ∂P' = 1) (t : ℝ) :
    Tendsto (fun n => charFun ((Q n).map (X n)) t) atTop
      (𝓝 (∫ ω, (Real.exp (W ω).2 : ℂ) * cexp (t * (W ω).1 * I) ∂P')) := by
  have hX : ∀ n, AEMeasurable (X n) (P n) := fun n => (hconv.forall_aemeasurable n).fst
  have hW := hconv.aemeasurable_limit
  have hint : Integrable (fun ω => Real.exp (W ω).2) P' :=
    Integrable.of_integral_ne_zero (by rw [hmean]; exact one_ne_zero)
  have hLm : ∀ n, Measurable fun ω => ((Q n).rnDeriv (P n) ω).toReal := fun n =>
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hL0 : ∀ n ω, 0 ≤ ((Q n).rnDeriv (P n) ω).toReal := fun _ _ => ENNReal.toReal_nonneg
  have htr := fun (M : ℕ) (s : ℝ) => tendsto_integral_trunc hconv hLm hL0 hΛ
    (Nat.cast_nonneg M) s
  have hlim := tendsto_integral_trunc_limit hW hint
  refine tendsto_of_approx
    (b := fun M n => ∫ ω, ((min ((Q n).rnDeriv (P n) ω).toReal M : ℝ) : ℂ)
      * cexp (t * X n ω * I) ∂(P n))
    (r := fun M n => 1 - ∫ ω, min ((Q n).rnDeriv (P n) ω).toReal M ∂(P n))
    (R := fun M => 1 - ∫ ω, min (Real.exp (W ω).2) M ∂P')
    (fun M n => ?_) (fun M => htr M t) (fun M => ?_) (hlim t) ?_
  · rw [charFun_map_eq_integral_rnDeriv hQP hX]
    refine norm_integral_sub_trunc_le (hLm n) (hL0 n) Measure.integrable_toReal_rnDeriv
      (by rw [Measure.integral_toReal_rnDeriv (hQP n)]; simp)
      ((by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).comp_aestronglyMeasurable
        (hX n).aestronglyMeasurable) (fun ω => ?_) (Nat.cast_nonneg M)
    rw [show (t : ℂ) * X n ω * I = ((t * X n ω : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · have h := (Complex.continuous_re.tendsto _).comp (htr M 0)
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Function.comp_def,
      integral_complex_ofReal, Complex.ofReal_re] at h
    exact tendsto_const_nhds.sub h
  · have h := (Complex.continuous_re.tendsto _).comp (hlim 0)
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Function.comp_def,
      integral_complex_ofReal, Complex.ofReal_re, hmean] at h
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

omit [IsProbabilityMeasure P'] in
/-- **The Gaussian identity of Le Cam's third lemma**: if
`W ~ N((μ, -σ²/2), !![τ², c; c, σ²])` on `EuclideanSpace ℝ (Fin 2)` then
`E[e^{W₁} e^{itW₀}] = exp(it(μ + c) - τ²t²/2)`, i.e. the characteristic function of
`N(μ + c, τ²)`. (With `t = 0`: `E e^{W₁} = 1`.) -/
lemma integral_exp_mul_cexp_bivariateGaussian {μ c : ℝ} {v s : NNReal}
    (hS : (!![(v : ℝ), c; c, (s : ℝ)]).PosSemidef) {W : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian (toLp 2 ![μ, -(s : ℝ) / 2]) !![(v : ℝ), c; c, (s : ℝ)]) P')
    (t : ℝ) :
    ∫ ω, (Real.exp ((W ω).ofLp 1) : ℂ) * cexp (t * (W ω).ofLp 0 * I) ∂P'
      = cexp (t * (μ + c) * I - v * t ^ 2 / 2) := by
  have h := hW.integral_comp (f := fun x : EuclideanSpace ℝ (Fin 2) =>
    (Real.exp (x.ofLp 1) : ℂ) * cexp (t * x.ofLp 0 * I)) (by fun_prop)
  simp only [Function.comp_def] at h
  rw [h]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2), (Real.exp (x.ofLp 1) : ℂ) * cexp (t * x.ofLp 0 * I)
      = cexp (⟪x, toLp 2 ![t, 0]⟫ * I + ⟪x, toLp 2 ![0, 1]⟫) := by
    intro x
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  simp only [hpt]
  rw [integral_cexp_inner_multivariateGaussian _ hS]
  congr 1
  simp [PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  ring

/-- **Le Cam's third lemma** (van der Vaart 1998, Example 6.7). Let `Qₙ ≪ Pₙ`,
`Lₙ = (dQₙ/dPₙ).toReal` and `Λₙ` real with `Pₙ(Lₙ ≠ exp Λₙ) → 0`. If under `Pₙ`
`(Xₙ, Λₙ) ⇒ N((μ, -σ²/2), !![τ², c; c, σ²])` (with `τ² = v`, `σ² = s`, covariance matrix
positive semidefinite), then under `Qₙ`, `Xₙ ⇒ N(μ + c, τ²)`. -/
theorem tendstoInDistribution_leCamThird_gaussian (hQP : ∀ n, Q n ≪ P n) {X Λ : ∀ n, Ω n → ℝ}
    (hΛ : Tendsto (fun n => P n {ω | ((Q n).rnDeriv (P n) ω).toReal ≠ Real.exp (Λ n ω)}) atTop
      (𝓝 0))
    {μ c : ℝ} {v s : NNReal} (hS : (!![(v : ℝ), c; c, (s : ℝ)]).PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian (toLp 2 ![μ, -(s : ℝ) / 2]) !![(v : ℝ), c; c, (s : ℝ)]) P')
    (hconv : TendstoInDistribution (fun n ω => toLp 2 ![X n ω, Λ n ω]) atTop W P P') :
    TendstoInDistribution X atTop id Q (gaussianReal (μ + c) v) := by
  have hg : Continuous fun x : EuclideanSpace ℝ (Fin 2) => (x.ofLp 0, x.ofLp 1) := by fun_prop
  have hconv' : TendstoInDistribution (fun n ω => (X n ω, Λ n ω)) atTop
      (fun ω => ((W ω).ofLp 0, (W ω).ofLp 1)) P P' := by
    simpa [Function.comp_def] using hconv.continuous_comp hg
  have hmean : ∫ ω, Real.exp ((W ω).ofLp 1) ∂P' = 1 := by
    have h := integral_exp_mul_cexp_bivariateGaussian hS hW 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, integral_complex_ofReal,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, sub_zero] at h
    exact_mod_cast h
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (hconv'.forall_aemeasurable n).fst.mono_ac (hQP n)) aemeasurable_id fun t => ?_
  have h := tendsto_charFun_leCamThird hQP hconv' hΛ hmean t
  rw [Measure.map_id, charFun_gaussianReal]
  rw [integral_exp_mul_cexp_bivariateGaussian hS hW t] at h
  convert h using 2
  push_cast
  ring

/-- Le Cam's third lemma with `Lₙ = exp Λₙ` `Pₙ`-almost everywhere. -/
theorem tendstoInDistribution_leCamThird_gaussian_of_ae_eq (hQP : ∀ n, Q n ≪ P n)
    {X Λ : ∀ n, Ω n → ℝ}
    (hΛ : ∀ n, ∀ᵐ ω ∂(P n), ((Q n).rnDeriv (P n) ω).toReal = Real.exp (Λ n ω))
    {μ c : ℝ} {v s : NNReal} (hS : (!![(v : ℝ), c; c, (s : ℝ)]).PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian (toLp 2 ![μ, -(s : ℝ) / 2]) !![(v : ℝ), c; c, (s : ℝ)]) P')
    (hconv : TendstoInDistribution (fun n ω => toLp 2 ![X n ω, Λ n ω]) atTop W P P') :
    TendstoInDistribution X atTop id Q (gaussianReal (μ + c) v) := by
  refine tendstoInDistribution_leCamThird_gaussian hQP ?_ hS hW hconv
  have h0 : ∀ n, P n {ω | ((Q n).rnDeriv (P n) ω).toReal ≠ Real.exp (Λ n ω)} = 0 := fun n =>
    ae_iff.1 (hΛ n)
  simp [h0]

/-- Le Cam's third lemma with the log-likelihood ratio `Λₙ = Real.log Lₙ` (Lean's `log 0 = 0`),
under `Pₙ(Lₙ = 0) → 0`. -/
theorem tendstoInDistribution_leCamThird_gaussian_log (hQP : ∀ n, Q n ≪ P n)
    {X : ∀ n, Ω n → ℝ}
    (hzero : Tendsto (fun n => P n {ω | ((Q n).rnDeriv (P n) ω).toReal = 0}) atTop (𝓝 0))
    {μ c : ℝ} {v s : NNReal} (hS : (!![(v : ℝ), c; c, (s : ℝ)]).PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hW : HasLaw W (multivariateGaussian (toLp 2 ![μ, -(s : ℝ) / 2]) !![(v : ℝ), c; c, (s : ℝ)]) P')
    (hconv : TendstoInDistribution
      (fun n ω => toLp 2 ![X n ω, Real.log ((Q n).rnDeriv (P n) ω).toReal]) atTop W P P') :
    TendstoInDistribution X atTop id Q (gaussianReal (μ + c) v) := by
  refine tendstoInDistribution_leCamThird_gaussian hQP ?_ hS hW hconv
  convert hzero using 3 with n
  ext ω
  simp only [Set.mem_ofPred_eq]
  rcases (ENNReal.toReal_nonneg (a := (Q n).rnDeriv (P n) ω)).eq_or_lt with h | h
  · rw [← h]; simp
  · rw [Real.exp_log h]; simp [h.ne']

end AsymptoticStats
