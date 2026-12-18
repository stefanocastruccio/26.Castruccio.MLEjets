import AsymptoticStats.ProbLimits
import AsymptoticStats.MatrixExpansions
import GaussianLean.GaussianMeasures.KLMultivariate
import GaussianLean.GaussianMeasures.KLComparison

/-!
# Contiguity from bounded Kullback–Leibler divergence

## Main results

* `klDiv_map_mem_le`: data processing for the indicator of a measurable set: the KL divergence between the Bernoulli
  laws of `ω ∈ A` is at most `KL(μ ‖ ν)`.
* `mul_measureReal_sub_le_toReal_klDiv`, `ofReal_mul_measureReal_sub_le_klDiv` (**one-set variational bound**): for a
  measurable `A` and every real `c`, `c μ(A) - (eᶜ - 1) ν(A) ≤ KL(μ ‖ ν)` (Donsker–Varadhan with the test function
  `c 1_A`; pointwise `c y - (eᶜ - 1) ≤ y log y + 1 - y`).
* `mul_log_inv_le_toReal_klDiv_add_one`, `ofReal_mul_log_inv_le_klDiv_add_one`: for probability measures,
  `μ(A) log(1/ν(A)) ≤ KL(μ ‖ ν) + 1` (take `c = log(1/ν(A))`).
* `contig_of_klDiv_le` (**KL criterion for contiguity**): if `KL(Qₙ ‖ Pₙ) ≤ K < ∞` eventually, then `Qₙ ◁ Pₙ`
  (`Contig P Q`), for arbitrary (non-measurable) sets; `mutContig_of_klDiv_le` for both directions.
* `klDiv_multivariateGaussian_ne_top`: the KL divergence between centred Gaussians with positive definite covariances is
  finite.
* `klDiv_gaussian_one_add_le`, `klDiv_gaussian_one_add_le'`: for symmetric `E` with `‖E‖ ≤ 1/2` (L2 operator norm),
  `KL(N(0,I+E) ‖ N(0,I)) ≤ tr(E²)` and `KL(N(0,I) ‖ N(0,I+E)) ≤ 3 tr(E²)`.
* `mutContig_multivariateGaussian_one_add` (**Gaussian contiguity**): for symmetric `Eₙ` with eventually `‖Eₙ‖ ≤ 1/2`
  and `tr(Eₙ²) ≤ C`, `N(0, I)` and `N(0, I + Eₙ)` are mutually contiguous.

The scalar one-set bound uses the constant `1` instead of `log 2` (the binary-KL route); it is proved directly from the
convex-conjugate inequality for `klFun` rather than by computing the KL divergence of two Bernoulli laws.
-/

open MeasureTheory Filter ProbabilityTheory InformationTheory Matrix
open scoped Topology ENNReal Matrix.Norms.L2Operator

namespace AsymptoticStats

section OneSet

variable {α : Type*} [MeasurableSpace α]

open scoped Classical in
/-- Data processing for the indicator map `ω ↦ (ω ∈ A)` into `Bool`: the KL divergence between the Bernoulli laws of the
event `A` under `μ` and `ν` is at most `KL(μ ‖ ν)`. -/
theorem klDiv_map_mem_le (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {A : Set α}
    (hA : MeasurableSet A) :
    klDiv (μ.map fun ω => decide (ω ∈ A)) (ν.map fun ω => decide (ω ∈ A)) ≤ klDiv μ ν := by
  refine klDiv_map_le μ ν ?_
  refine measurable_to_countable' fun b => ?_
  cases b
  · have : (fun ω => decide (ω ∈ A)) ⁻¹' {false} = Aᶜ := by ext; simp
    rw [this]; exact hA.compl
  · have : (fun ω => decide (ω ∈ A)) ⁻¹' {true} = A := by ext; simp
    rw [this]; exact hA

/-- Pointwise convex-conjugate inequality for `klFun x = x log x + 1 - x`: `c y - (eᶜ - 1) ≤ klFun y` for `y ≥ 0`. -/
theorem mul_sub_exp_sub_one_le_klFun (c : ℝ) {y : ℝ} (hy : 0 ≤ y) : c * y - (Real.exp c - 1) ≤ klFun y := by
  rw [klFun]
  rcases hy.eq_or_lt with rfl | hy
  · simp only [mul_zero, Real.log_zero]; linarith [Real.exp_pos c]
  have h := Real.add_one_le_exp (c - Real.log y)
  rw [Real.exp_sub, Real.exp_log hy, le_div_iff₀ hy] at h
  nlinarith

/-- **One-set variational lower bound** (Donsker–Varadhan with the test function `c 1_A`): if `μ ≪ ν` and the
log-likelihood ratio is integrable, then `c μ(A) - (eᶜ - 1) ν(A) ≤ KL(μ ‖ ν)` for every measurable `A` and real `c`. -/
theorem mul_measureReal_sub_le_toReal_klDiv {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (h_int : Integrable (llr μ ν) μ) {A : Set α} (hA : MeasurableSet A) (c : ℝ) :
    c * μ.real A - (Real.exp c - 1) * ν.real A ≤ (klDiv μ ν).toReal := by
  rw [toReal_klDiv_eq_integral_klFun hμν]
  have hint : Integrable (fun x => klFun (μ.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hμν).2 h_int
  have hf : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have h1 : ∫ x in A, (μ.rnDeriv ν x).toReal ∂ν = μ.real A := Measure.setIntegral_toReal_rnDeriv hμν A
  have hg : Integrable (fun x => c * (μ.rnDeriv ν x).toReal - (Real.exp c - 1)) ν :=
    (hf.const_mul c).sub (integrable_const _)
  calc c * μ.real A - (Real.exp c - 1) * ν.real A
      = ∫ x, A.indicator (fun x => c * (μ.rnDeriv ν x).toReal - (Real.exp c - 1)) x ∂ν := by
        rw [integral_indicator hA, integral_sub (hf.const_mul c).integrableOn (integrable_const _),
          integral_const_mul, h1, setIntegral_const, smul_eq_mul, mul_comm (ν.real A)]
    _ ≤ ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν := by
        refine integral_mono (hg.indicator hA) hint fun x => ?_
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx]
          exact mul_sub_exp_sub_one_le_klFun c ENNReal.toReal_nonneg
        · rw [Set.indicator_of_notMem hx]
          exact klFun_nonneg ENNReal.toReal_nonneg

/-- **One-set variational lower bound**, `ℝ≥0∞` form, without hypotheses: `ofReal(c μ(A) - (eᶜ - 1) ν(A)) ≤ KL(μ ‖ ν)`
(trivial when `KL = ∞`). -/
theorem ofReal_mul_measureReal_sub_le_klDiv (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A : Set α} (hA : MeasurableSet A) (c : ℝ) :
    ENNReal.ofReal (c * μ.real A - (Real.exp c - 1) * ν.real A) ≤ klDiv μ ν := by
  by_cases hμν : μ ≪ ν
  swap; · simp [klDiv_of_not_ac hμν]
  by_cases h_int : Integrable (llr μ ν) μ
  swap; · simp [klDiv_of_not_integrable h_int]
  rw [← ENNReal.ofReal_toReal (klDiv_ne_top hμν h_int)]
  exact ENNReal.ofReal_le_ofReal (mul_measureReal_sub_le_toReal_klDiv hμν h_int hA c)

/-- For a probability measure `ν` and every set, `(ν(A)⁻¹ - 1) ν(A) ≤ 1` (with `0⁻¹ = 0`). -/
private lemma exp_log_inv_sub_one_mul_le (ν : Measure α) [IsProbabilityMeasure ν] (A : Set α) :
    (Real.exp (Real.log (1 / ν.real A)) - 1) * ν.real A ≤ 1 := by
  have h0 : 0 ≤ ν.real A := measureReal_nonneg
  have h1 : ν.real A ≤ 1 := measureReal_le_one
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simp
  rw [Real.exp_log (by positivity), sub_mul, one_div, inv_mul_cancel₀ h.ne']
  linarith

/-- **Scalar one-set bound**: for probability measures with `KL(μ ‖ ν) < ∞` and measurable `A`,
`μ(A) log(1/ν(A)) ≤ KL(μ ‖ ν) + 1`. -/
theorem mul_log_inv_le_toReal_klDiv_add_one {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKL : klDiv μ ν ≠ ∞) {A : Set α} (hA : MeasurableSet A) :
    μ.real A * Real.log (1 / ν.real A) ≤ (klDiv μ ν).toReal + 1 := by
  obtain ⟨hμν, h_int⟩ := klDiv_ne_top_iff.1 hKL
  have h := mul_measureReal_sub_le_toReal_klDiv hμν h_int hA (Real.log (1 / ν.real A))
  have h' := exp_log_inv_sub_one_mul_le ν A
  linarith

/-- **Scalar one-set bound**, `ℝ≥0∞` form, for probability measures and measurable `A`:
`ofReal(μ(A) log(1/ν(A))) ≤ KL(μ ‖ ν) + 1`. -/
theorem ofReal_mul_log_inv_le_klDiv_add_one (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) :
    ENNReal.ofReal (μ.real A * Real.log (1 / ν.real A)) ≤ klDiv μ ν + 1 := by
  by_cases hKL : klDiv μ ν = ∞
  · simp [hKL]
  rw [← ENNReal.ofReal_toReal hKL, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one]
  exact ENNReal.ofReal_le_ofReal (mul_log_inv_le_toReal_klDiv_add_one hKL hA)

end OneSet

section Criterion

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- `a / (-log x) → 0` as `x → 0` (the value at `0` is `a / 0 = 0`). -/
theorem tendsto_div_neg_log_nhds_zero (a : ℝ) :
    Tendsto (fun x : ℝ => a / -Real.log x) (𝓝 0) (𝓝 0) := by
  refine (tendsto_sup.2 ⟨?_, ?_⟩).mono_left (nhdsNE_sup_pure (0 : ℝ)).ge
  · exact tendsto_const_nhds.div_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero)
  · rw [tendsto_pure_left]
    intro s hs
    simpa using mem_of_mem_nhds hs

/-- **KL criterion for contiguity.** If `Pₙ`, `Qₙ` are probability measures and `KL(Qₙ ‖ Pₙ) ≤ K` eventually for a
finite `K`, then `Qₙ ◁ Pₙ`: `Pₙ(Aₙ) → 0` implies `Qₙ(Aₙ) → 0` for all sets `Aₙ`. Quantitatively, for measurable `B`,
`Qₙ(B) ≤ (K + 1)/log(1/Pₙ(B))` (`mul_log_inv_le_toReal_klDiv_add_one`); arbitrary sets are handled through the
measurable hull `toMeasurable (Pₙ) Aₙ`, which has the same `Pₙ`-measure and larger `Qₙ`-measure. -/
theorem contig_of_klDiv_le (P Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ᶠ n in atTop, klDiv (Q n) (P n) ≤ K) : Contig P Q := by
  intro A hA
  set B : ∀ n, Set (Ω n) := fun n => toMeasurable (P n) (A n) with hBdef
  have hPB : ∀ n, P n (B n) = P n (A n) := fun n => measure_toMeasurable _
  have hB : Tendsto (fun n => (P n).real (B n)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA
    simpa [Function.comp_def, measureReal_def, hPB] using this
  have hlt : ∀ᶠ n in atTop, (P n).real (B n) < 1 := hB.eventually (gt_mem_nhds one_pos)
  have key : ∀ᶠ n in atTop, (Q n).real (B n) ≤ (K.toReal + 1) / -Real.log ((P n).real (B n)) := by
    filter_upwards [h, hlt] with n hn hn1
    have hKL : klDiv (Q n) (P n) ≠ ∞ := ne_top_of_le_ne_top hK hn
    have hmeas : MeasurableSet (B n) := measurableSet_toMeasurable _ _
    rcases (measureReal_nonneg (μ := P n) (s := B n)).eq_or_lt with h0 | h0
    · have hQ0 : Q n (B n) = 0 :=
        (klDiv_ne_top_iff.1 hKL).1 (by have h0' := h0.symm; rwa [measureReal_eq_zero_iff] at h0')
      have hq : (Q n).real (B n) = 0 := by simp [measureReal_def, hQ0]
      rw [hq, ← h0]; simp
    · have hlog : 0 < -Real.log ((P n).real (B n)) := neg_pos.2 (Real.log_neg h0 hn1)
      rw [le_div_iff₀ hlog]
      have h1 := mul_log_inv_le_toReal_klDiv_add_one hKL hmeas
      rw [one_div, Real.log_inv] at h1
      have h2 : (klDiv (Q n) (P n)).toReal ≤ K.toReal := ENNReal.toReal_mono hK hn
      linarith
  have hreal : Tendsto (fun n => (Q n).real (B n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_div_neg_log_nhds_zero _).comp hB) (Eventually.of_forall fun _ => measureReal_nonneg) key
  have hofReal : Tendsto (fun n => ENNReal.ofReal ((Q n).real (B n))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal (fun _ => bot_le) fun n => ?_
  rw [ofReal_measureReal]
  exact measure_mono (subset_toMeasurable _ _)

/-- **KL criterion for mutual contiguity**: if both `KL(Qₙ ‖ Pₙ)` and `KL(Pₙ ‖ Qₙ)` are eventually bounded by a finite
`K`, then `Pₙ` and `Qₙ` are mutually contiguous. -/
theorem mutContig_of_klDiv_le (P Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hQP : ∀ᶠ n in atTop, klDiv (Q n) (P n) ≤ K) (hPQ : ∀ᶠ n in atTop, klDiv (P n) (Q n) ≤ K) :
    MutContig P Q :=
  ⟨contig_of_klDiv_le P Q hK hQP, contig_of_klDiv_le Q P hK hPQ⟩

end Criterion

section Gaussian

/-- The KL divergence between centred multivariate Gaussian laws with positive definite covariances is finite. -/
theorem klDiv_multivariateGaussian_ne_top {k : ℕ} (S₀ S₁ : Matrix (Fin k) (Fin k) ℝ) (h₀ : S₀.PosDef)
    (h₁ : S₁.PosDef) : klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₀) ≠ ∞ := by
  obtain ⟨B, hB, hB0, lam, hlam, hB1⟩ := GaussianLean.exists_simultaneous_diag S₀ S₁ h₀ h₁
  let e := (GaussianLean.matrixEquiv B hB).toHomeomorph.toMeasurableEquiv
  have he : (e : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) = toEuclideanCLM (𝕜 := ℝ) B := rfl
  have h₁' : B * S₁ * Bᵀ = diagonal fun i => ((Real.toNNReal (lam i) : NNReal) : ℝ) := by
    rw [hB1]; congr 1; funext i; simp [(hlam i).le]
  rw [← GaussianLean.klDiv_map_measurableEquiv _ _ e, he,
    GaussianLean.map_multivariateGaussian _ _ h₁.posSemidef,
    GaussianLean.map_multivariateGaussian _ _ h₀.posSemidef, hB0, h₁']
  have hone : (1 : Matrix (Fin k) (Fin k) ℝ) = diagonal fun i => ((1 : NNReal) : ℝ) := by
    simp [Matrix.diagonal_one]
  rw [hone, GaussianLean.multivariateGaussian_diagonal, GaussianLean.multivariateGaussian_diagonal,
    ← MeasurableEquiv.coe_toLp, GaussianLean.klDiv_map_measurableEquiv,
    GaussianLean.klDiv_pi_gaussianReal _ _ _ _ (fun i => by simpa using hlam i) (fun _ => one_ne_zero)]
  exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top

variable {k : ℕ} {E : Matrix (Fin k) (Fin k) ℝ}

/-- Both KL divergences between `N(0, I + E)` and `N(0, I)` are controlled by `tr(E²)` when `E` is symmetric with
`‖E‖ ≤ 1/2`: real-valued form, `KL(N(0,I+E) ‖ N(0,I)) ≤ tr(E²)` and `KL(N(0,I) ‖ N(0,I+E)) ≤ 3 tr(E²)`. -/
theorem toReal_klDiv_gaussian_one_add_le (hE : E.IsHermitian) (hE1 : ‖E‖ ≤ 1 / 2) :
    (klDiv (multivariateGaussian 0 (1 + E)) (multivariateGaussian 0 1)).toReal ≤ (E * E).trace ∧
      (klDiv (multivariateGaussian 0 1) (multivariateGaussian 0 (1 + E))).toReal ≤ 3 * (E * E).trace := by
  obtain ⟨hspec, hVV⟩ := GaussianLean.real_spectral E hE
  set V : Matrix (Fin k) (Fin k) ℝ := (hE.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  set lam : Fin k → ℝ := fun i => 1 + hE.eigenvalues i
  have hB0 : Vᵀ * 1 * Vᵀᵀ = 1 := by rw [transpose_transpose, Matrix.mul_one, hVV]
  have hB1 : Vᵀ * (1 + E) * Vᵀᵀ = diagonal lam := by
    rw [transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV]
    conv_lhs => rw [hspec]
    rw [show Vᵀ * (V * diagonal (fun i => hE.eigenvalues i) * Vᵀ) * V =
      (Vᵀ * V) * diagonal (fun i => hE.eigenvalues i) * (Vᵀ * V) by simp only [Matrix.mul_assoc], hVV,
      Matrix.one_mul, Matrix.mul_one, ← diagonal_one, diagonal_add]
  have hB : IsUnit Vᵀ := GaussianLean.isUnit_of_congr_one hB0
  have hlt : ‖E‖ < 1 := by linarith
  have hab : ∀ i, (1 / 2 : ℝ) ≤ lam i ∧ lam i ≤ 3 / 2 := fun i => by
    have := abs_le.1 ((abs_eigenvalues_le_norm hE i).trans hE1)
    simp only [lam]; constructor <;> linarith [this.1, this.2]
  have hc := GaussianLean.klDiv_multivariateGaussian_comparable 1 (1 + E) Vᵀ Matrix.PosDef.one
    (posDef_one_add hE hlt) hB lam (by norm_num) hab hB0 hB1
  have hS : ∑ i, (lam i - 1) ^ 2 = (E * E).trace := by
    rw [trace_mul_self_eq_sum_sq hE]; simp [lam]
  rw [hS] at hc
  obtain ⟨-, h2, -, h4⟩ := hc
  constructor
  · calc _ ≤ _ := h2
      _ = (E * E).trace := by ring
  · calc _ ≤ _ := h4
      _ = 3 * (E * E).trace := by norm_num; ring

/-- `KL(N(0,I+E) ‖ N(0,I)) ≤ tr(E²)` for symmetric `E` with `‖E‖ ≤ 1/2`. -/
theorem klDiv_gaussian_one_add_le (hE : E.IsHermitian) (hE1 : ‖E‖ ≤ 1 / 2) :
    klDiv (multivariateGaussian 0 (1 + E)) (multivariateGaussian 0 1) ≤ ENNReal.ofReal (E * E).trace := by
  rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top 1 (1 + E) Matrix.PosDef.one
    (posDef_one_add hE (by linarith)))]
  exact ENNReal.ofReal_le_ofReal (toReal_klDiv_gaussian_one_add_le hE hE1).1

/-- `KL(N(0,I) ‖ N(0,I+E)) ≤ 3 tr(E²)` for symmetric `E` with `‖E‖ ≤ 1/2`. -/
theorem klDiv_gaussian_one_add_le' (hE : E.IsHermitian) (hE1 : ‖E‖ ≤ 1 / 2) :
    klDiv (multivariateGaussian 0 1) (multivariateGaussian 0 (1 + E)) ≤
      ENNReal.ofReal (3 * (E * E).trace) := by
  rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top (1 + E) 1
    (posDef_one_add hE (by linarith)) Matrix.PosDef.one)]
  exact ENNReal.ofReal_le_ofReal (toReal_klDiv_gaussian_one_add_le hE hE1).2

/-- **Gaussian contiguity.** Let `Eₙ` be symmetric `mₙ × mₙ` matrices with, eventually, `‖Eₙ‖ ≤ 1/2` (L2 operator norm)
and `tr(Eₙ²) ≤ C`. Then `N(0, I)` and `N(0, I + Eₙ)` on `ℝ^{mₙ}` are mutually contiguous. -/
theorem mutContig_multivariateGaussian_one_add {m : ℕ → ℕ} (E : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hE : ∀ n, (E n).IsHermitian) (hnorm : ∀ᶠ n in atTop, ‖E n‖ ≤ 1 / 2) {C : ℝ}
    (htr : ∀ᶠ n in atTop, (E n * E n).trace ≤ C) :
    MutContig (Ω := fun n => EuclideanSpace ℝ (Fin (m n))) (fun _ => multivariateGaussian 0 1)
      (fun n => multivariateGaussian 0 (1 + E n)) := by
  refine mutContig_of_klDiv_le _ _ (K := ENNReal.ofReal (3 * C)) ENNReal.ofReal_ne_top ?_ ?_
  · filter_upwards [hnorm, htr] with n hn ht
    refine (klDiv_gaussian_one_add_le (hE n) hn).trans (ENNReal.ofReal_le_ofReal ?_)
    have := trace_mul_self_nonneg (hE n)
    linarith
  · filter_upwards [hnorm, htr] with n hn ht
    exact (klDiv_gaussian_one_add_le' (hE n) hn).trans (ENNReal.ofReal_le_ofReal (by linarith))

end Gaussian

end AsymptoticStats
