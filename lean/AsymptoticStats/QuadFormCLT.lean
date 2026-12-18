import AsymptoticStats.Basic
import AsymptoticStats.WeightedChiSquare
import GaussianLean.Moments.QuadraticForms

/-!
# CLT for Gaussian quadratic forms

For `X ~ N(0,S)` in `ℝⁿ` (Mathlib's `multivariateGaussian 0 S`, `S` positive semidefinite) and `M` symmetric, write
`quadForm M X = XᵀMX` (from `GaussianLean.Moments.QuadraticForms`).

## Main results

* `integral_quadForm_sub`, `integral_quadForm_mul`, `covariance_quadForm`: the centred forms have mean zero and
  `E[(XᵀAX - tr(AS))(XᵀBX - tr(BS))] = 2 tr(ASBS)` (polarization of `Var(XᵀMX) = 2 tr(MSMS)`);
  `memLp_quadForm`, `integrable_quadForm_mul`: the integrability side conditions.
* `exists_weights_quadForm`: `law(XᵀMX - tr(MS)) = law(∑ τᵢ(ζᵢ² - 1))` with `∑ τᵢᵖ = tr((MS)ᵖ)`,
  `|τᵢ| ≤ tr((MS)⁴)^{1/4}` and `∑ τᵢ² = tr((MS)²)`; `trace_sq_nonneg`, `trace_pow_four_nonneg`.
* `charFun_quadForm_bound_of` (given `WeightedChiSqCharBound`): uniformly in the dimension,
  `|E exp(i(XᵀMX - tr(MS))) - exp(-tr((MS)²))| ≤ ε tr((MS)²)` once `tr((MS)⁴) ≤ δ(ε)`;
  `charFun_map_quadForm_sub` reduces any argument `t` to `1` by `M ↦ tM`.
* `tendsto_charFun_quadForm_of` (given `WeightedChiSqCharBound`): CLT in characteristic-function form, for bounded
  `tr((MₙSₙ)²)` and `tr((MₙSₙ)⁴) → 0` (the shape of `ScoreCLT` in `MLEJets.Skeleton.Tools`).
* `tendstoInDistribution_quadForm_of`, `tendstoInDistribution_quadForm_id_of` (given `WeightedChiSqCharBound`):
  `(XₙᵀMₙXₙ - tr(MₙSₙ))/√(2vₙ) ⇒ N(0,1)` in Mathlib's `TendstoInDistribution`, `vₙ = tr((MₙSₙ)²)`, under
  `tr((MₙSₙ)⁴)/vₙ² → 0`, via Lévy continuity (`tendstoInDistribution_iff_tendsto_charFun`).

None of these is in Mathlib: Mathlib has `multivariateGaussian`, `charFun`, Lévy's continuity theorem and the i.i.d. CLT,
but no moments or limit theorems for Gaussian quadratic forms. The hypothesis `hW : WeightedChiSqCharBound` (the
Lyapunov step for weighted chi-square sums, proved in `AsymptoticStats.WeightedChiSquare`) is taken as an explicit
argument so that this file does not depend on that one.
-/

open MeasureTheory Filter ProbabilityTheory Matrix GaussianLean
open scoped Topology

namespace AsymptoticStats

variable {n : ℕ}

/-- `quadForm M` is measurable (registered for `fun_prop`). -/
@[fun_prop] lemma measurable_quadForm (M : Matrix (Fin n) (Fin n) ℝ) : Measurable (quadForm M) :=
  (continuous_quadForm M).measurable

/-- `quadForm` is additive in the matrix. -/
lemma quadForm_add (A B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (A + B) x = quadForm A x + quadForm B x := by
  simp [quadForm, add_mulVec, dotProduct_add]

/-- `quadForm` is homogeneous in the matrix. -/
lemma quadForm_smul (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (c • M) x = c * quadForm M x := by
  simp [quadForm, smul_mulVec, dotProduct_smul]

/-- A Gaussian quadratic form is square integrable. -/
lemma memLp_quadForm (S M : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hM : Mᵀ = M) :
    MemLp (quadForm M) 2 (multivariateGaussian 0 S) := by
  obtain ⟨R, hR, τ, hτ⟩ := exists_factor_diag S M hS hM
  have hq := (continuous_quadForm M).measurable.aemeasurable (μ := multivariateGaussian 0 S)
  have h : MemLp id 2 ((multivariateGaussian 0 S).map (quadForm M)) := by
    rw [map_quadForm_eq S M R τ hR hτ, memLp_map_measure_iff aestronglyMeasurable_id
      (show Continuous fun z : Fin n → ℝ => ∑ i, τ i * z i ^ 2 by fun_prop).measurable.aemeasurable]
    exact memLp_finsetSum (f := fun i (z : Fin n → ℝ) => τ i * z i ^ 2) Finset.univ
      fun i _ => memLp_coord_sq τ i
  exact (memLp_map_measure_iff aestronglyMeasurable_id hq).1 h

/-- The centred form `XᵀAX - tr(AS)` has mean zero. -/
theorem integral_quadForm_sub (S A : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hA : Aᵀ = A) :
    ∫ x, (quadForm A x - (A * S).trace) ∂multivariateGaussian 0 S = 0 := by
  rw [integral_sub ((memLp_quadForm S A hS hA).integrable one_le_two) (integrable_const _),
    integral_quadForm S A hS hA]
  simp

/-- Integrability of the product of two centred Gaussian quadratic forms. -/
lemma integrable_quadForm_mul (S A B : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hA : Aᵀ = A)
    (hB : Bᵀ = B) (a b : ℝ) :
    Integrable (fun x => (quadForm A x - a) * (quadForm B x - b)) (multivariateGaussian 0 S) :=
  ((memLp_quadForm S A hS hA).sub (memLp_const a)).integrable_mul
    ((memLp_quadForm S B hS hB).sub (memLp_const b))

/-- **Covariance of two Gaussian quadratic forms**: for `X ~ N(0,S)` and `A`, `B` symmetric,
`E[(XᵀAX - tr(AS))(XᵀBX - tr(BS))] = 2 tr(ASBS)`. -/
theorem integral_quadForm_mul (S A B : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hA : Aᵀ = A)
    (hB : Bᵀ = B) :
    ∫ x, (quadForm A x - (A * S).trace) * (quadForm B x - (B * S).trace) ∂multivariateGaussian 0 S =
      2 * (A * S * B * S).trace := by
  have hAB : (A + B)ᵀ = A + B := by rw [transpose_add, hA, hB]
  have hv := variance_add (memLp_quadForm S A hS hA) (memLp_quadForm S B hS hB)
  have hsum : quadForm A + quadForm B = quadForm (A + B) := by
    funext x; simp [quadForm_add]
  rw [hsum, variance_quadForm S _ hS hAB, variance_quadForm S _ hS hA,
    variance_quadForm S _ hS hB] at hv
  have hcov : cov[quadForm A, quadForm B; multivariateGaussian 0 S] =
      ∫ x, (quadForm A x - (A * S).trace) * (quadForm B x - (B * S).trace) ∂multivariateGaussian 0 S := by
    rw [covariance, integral_quadForm S A hS hA, integral_quadForm S B hS hB]
  rw [← hcov]
  have e : ((A + B) * S * (A + B) * S).trace =
      (A * S * A * S).trace + 2 * (A * S * B * S).trace + (B * S * B * S).trace := by
    have h1 : (B * S * A * S).trace = (A * S * B * S).trace := by
      rw [show B * S * A * S = (B * S) * (A * S) by simp [Matrix.mul_assoc], trace_mul_comm]
      simp [Matrix.mul_assoc]
    simp only [add_mul, mul_add, trace_add, h1]; ring
  rw [e] at hv; linarith

/-- Same as `integral_quadForm_mul`, stated as a covariance. -/
theorem covariance_quadForm (S A B : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hA : Aᵀ = A)
    (hB : Bᵀ = B) :
    cov[quadForm A, quadForm B; multivariateGaussian 0 S] = 2 * (A * S * B * S).trace := by
  rw [covariance, integral_quadForm S A hS hA, integral_quadForm S B hS hB,
    integral_quadForm_mul S A B hS hA hB]

/-! ### Eigenvalue control from traces -/

/-- `(x⁴)^{1/4} = x` for `x ≥ 0`. -/
private lemma rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ 4) ^ (1 / 4 : ℝ) = x := by
  have h := Real.pow_rpow_inv_natCast hx (n := 4) (by norm_num)
  norm_num at h ⊢; exact h

/-- A single fourth power is bounded by the sum of fourth powers. -/
private lemma pow_four_le_sum_pow_four {m : ℕ} (τ : Fin m → ℝ) (i : Fin m) : τ i ^ 4 ≤ ∑ j, τ j ^ 4 :=
  Finset.single_le_sum (f := fun j => τ j ^ 4) (fun j _ => by positivity) (Finset.mem_univ i)

/-- `|τᵢ| ≤ (∑ τⱼ⁴)^{1/4}`. -/
lemma abs_le_rpow_sum_pow_four {m : ℕ} (τ : Fin m → ℝ) (i : Fin m) :
    |τ i| ≤ (∑ j, τ j ^ 4) ^ (1 / 4 : ℝ) := by
  rw [← rpow_quarter_pow_four (abs_nonneg (τ i)), (by decide : Even 4).pow_abs]
  exact Real.rpow_le_rpow (by positivity) (pow_four_le_sum_pow_four τ i) (by norm_num)

/-- **Weights of a Gaussian quadratic form, controlled by traces.** For `X ~ N(0,S)`, `S` PSD, `M` symmetric, there
are weights `τ` with `law(XᵀMX - tr(MS)) = law(∑ τᵢ(ζᵢ² - 1))`, `∑ τᵢᵖ = tr((MS)ᵖ)`, `τᵢ⁴ ≤ tr((MS)⁴)`,
`|τᵢ| ≤ tr((MS)⁴)^{1/4}` and `∑ τᵢ² = tr((MS)²)`. -/
theorem exists_weights_quadForm (S M : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hM : Mᵀ = M) :
    ∃ τ : Fin n → ℝ,
      (multivariateGaussian 0 S).map (fun x => quadForm M x - (M * S).trace) =
        (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z => ∑ i, τ i * (z i ^ 2 - 1)) ∧
      (∀ p : ℕ, ∑ i, τ i ^ p = ((M * S) ^ p).trace) ∧
      (∀ i, τ i ^ 4 ≤ ((M * S) ^ 4).trace) ∧
      (∀ i, |τ i| ≤ ((M * S) ^ 4).trace ^ (1 / 4 : ℝ)) ∧
      ∑ i, τ i ^ 2 = ((M * S) ^ 2).trace := by
  obtain ⟨τ, hlaw, hp, -⟩ := lem_qf_representation S M hS hM
  refine ⟨τ, hlaw, hp, fun i => ?_, fun i => ?_, hp 2⟩
  · rw [← hp 4]; exact pow_four_le_sum_pow_four τ i
  · rw [← hp 4]; exact abs_le_rpow_sum_pow_four τ i

/-- `tr((MS)²) = tr(MSMS) ≥ 0` for `S` PSD and `M` symmetric. -/
lemma trace_sq_nonneg (S M : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hM : Mᵀ = M) :
    0 ≤ ((M * S) ^ 2).trace := by
  obtain ⟨τ, -, -, -, -, h⟩ := exists_weights_quadForm S M hS hM
  rw [← h]; positivity

/-- `tr((MS)⁴) ≥ 0` for `S` PSD and `M` symmetric. -/
lemma trace_pow_four_nonneg (S M : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hM : Mᵀ = M) :
    0 ≤ ((M * S) ^ 4).trace := by
  obtain ⟨τ, -, hp, -⟩ := exists_weights_quadForm S M hS hM
  rw [← hp 4]; positivity

/-! ### Characteristic function -/

/-- `tr(((cM)S)ᵖ) = cᵖ tr((MS)ᵖ)`. -/
lemma trace_smul_mul_pow (c : ℝ) (M S : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) :
    (((c • M) * S) ^ p).trace = c ^ p * ((M * S) ^ p).trace := by
  rw [Matrix.smul_mul, smul_pow, trace_smul, smul_eq_mul]

/-- Scaling: the characteristic function at `t` of `XᵀMX - tr(MS)` is the one at `1` of `Xᵀ(tM)X - tr(tMS)`. -/
lemma charFun_map_quadForm_sub (S M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    charFun ((multivariateGaussian 0 S).map (fun x => quadForm M x - (M * S).trace)) t =
      charFun ((multivariateGaussian 0 S).map
        (fun x => quadForm (t • M) x - ((t • M) * S).trace)) 1 := by
  have h : (fun x => quadForm (t • M) x - ((t • M) * S).trace) =
      fun x => t * (quadForm M x - (M * S).trace) := by
    funext x; simp only [quadForm_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]; ring
  rw [h, charFun_map_mul_comp (by fun_prop : AEMeasurable (fun x => quadForm M x - (M * S).trace) _)
    t 1, mul_one]

/-- **Characteristic-function bound for Gaussian quadratic forms** (given `WeightedChiSqCharBound`): for every `ε > 0`
there is `δ > 0` such that, uniformly in the dimension, `tr((MS)⁴) ≤ δ` implies
`|E exp(i(XᵀMX - tr(MS))) - exp(-tr((MS)²))| ≤ ε tr((MS)²)` for `X ~ N(0,S)`. -/
theorem charFun_quadForm_bound_of (hW : WeightedChiSqCharBound) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (S M : Matrix (Fin n) (Fin n) ℝ), S.PosSemidef → Mᵀ = M →
      ((M * S) ^ 4).trace ≤ δ →
      ‖charFun ((multivariateGaussian 0 S).map (fun x => quadForm M x - (M * S).trace)) 1
        - Complex.exp (-(((M * S) ^ 2).trace : ℝ))‖ ≤ ε * ((M * S) ^ 2).trace := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hW ε hε
  refine ⟨δ ^ 4, by positivity, fun n S M hS hM h4 => ?_⟩
  obtain ⟨τ, hlaw, -, -, habs, hsq⟩ := exists_weights_quadForm S M hS hM
  rw [hlaw, ← hsq]
  refine h n τ fun k => (habs k).trans ?_
  calc ((M * S) ^ 4).trace ^ (1 / 4 : ℝ) ≤ (δ ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (trace_pow_four_nonneg S M hS hM) h4 (by norm_num)
    _ = δ := rpow_quarter_pow_four hδ.le

/-- **CLT for Gaussian quadratic forms, characteristic-function form** (given `WeightedChiSqCharBound`): for
`Xₙ ~ N(0,Sₙ)` in dimension `m n`, `Mₙ` symmetric, if `tr((MₙSₙ)²) ≤ C` and `tr((MₙSₙ)⁴) → 0`, then
`E exp(i(XₙᵀMₙXₙ - tr(MₙSₙ))) - exp(-tr((MₙSₙ)²)) → 0`. -/
theorem tendsto_charFun_quadForm_of (hW : WeightedChiSqCharBound) {m : ℕ → ℕ}
    (S M : ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℝ) (hS : ∀ k, (S k).PosSemidef) (hM : ∀ k, (M k)ᵀ = M k)
    {C : ℝ} (hC : ∀ k, ((M k * S k) ^ 2).trace ≤ C)
    (h4 : Tendsto (fun k => ((M k * S k) ^ 4).trace) atTop (𝓝 0)) :
    Tendsto (fun k => charFun ((multivariateGaussian 0 (S k)).map
        (fun x => quadForm (M k) x - (M k * S k).trace)) 1
        - Complex.exp (-(((M k * S k) ^ 2).trace : ℝ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set D := |C| + 1 with hD
  have hDpos : 0 < D := by positivity
  obtain ⟨δ, hδ, h⟩ := charFun_quadForm_bound_of hW (ε / D) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h4.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_zero_right]
  calc _ ≤ ε / D * ((M k * S k) ^ 2).trace := h _ _ _ (hS k) (hM k) (hN k hk).le
    _ ≤ ε / D * |C| := by gcongr; exact (hC k).trans (le_abs_self C)
    _ < ε / D * D := by gcongr; linarith
    _ = ε := by field_simp

/-- **CLT for Gaussian quadratic forms** (given `WeightedChiSqCharBound`): with `vₙ = tr((MₙSₙ)²) > 0` and
`tr((MₙSₙ)⁴)/vₙ² → 0` (equivalently `‖MₙSₙ‖_op / ‖MₙSₙ‖_HS → 0` in the `Sₙ`-geometry),
`(XₙᵀMₙXₙ - tr(MₙSₙ)) / √(2vₙ) ⇒ N(0,1)` for `Xₙ ~ N(0,Sₙ)`, the limit being any `Y` with law `N(0,1)`. -/
theorem tendstoInDistribution_quadForm_of (hW : WeightedChiSqCharBound) {m : ℕ → ℕ}
    (S M : ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℝ) (hS : ∀ k, (S k).PosSemidef) (hM : ∀ k, (M k)ᵀ = M k)
    (hv : ∀ k, 0 < ((M k * S k) ^ 2).trace)
    (h4 : Tendsto (fun k => ((M k * S k) ^ 4).trace / ((M k * S k) ^ 2).trace ^ 2) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun k (x : EuclideanSpace ℝ (Fin (m k))) =>
        (quadForm (M k) x - (M k * S k).trace) / Real.sqrt (2 * ((M k * S k) ^ 2).trace))
      atTop Y (fun k => multivariateGaussian 0 (S k)) P' := by
  rw [tendstoInDistribution_iff_tendsto_charFun (fun k => by fun_prop) hY.aemeasurable]
  intro t
  rw [hY.map_eq, charFun_gaussianReal]
  set v := fun k => ((M k * S k) ^ 2).trace with hv_def
  set c := fun k => (Real.sqrt (2 * v k))⁻¹ * t with hc
  have hc2 : ∀ k, c k ^ 2 * v k = t ^ 2 / 2 := by
    intro k
    have h2 : 0 ≤ 2 * v k := by have := hv k; positivity
    simp only [hc, mul_pow, inv_pow, Real.sq_sqrt h2]
    have : v k ≠ 0 := (hv k).ne'
    field_simp
  have hc4 : ∀ k, c k ^ 4 * ((M k * S k) ^ 4).trace =
      t ^ 4 / 4 * (((M k * S k) ^ 4).trace / v k ^ 2) := by
    intro k
    have h2 : 0 ≤ 2 * v k := by have := hv k; positivity
    have e : c k ^ 4 = (c k ^ 2) ^ 2 := by ring
    rw [e]
    simp only [hc, mul_pow, inv_pow, Real.sq_sqrt h2]
    have : v k ≠ 0 := (hv k).ne'
    field_simp; ring
  have key := tendsto_charFun_quadForm_of hW S (fun k => c k • M k) hS
    (fun k => by rw [transpose_smul, hM k]) (C := t ^ 2 / 2)
    (fun k => by rw [trace_smul_mul_pow, ← hc2 k])
    (by
      simp_rw [trace_smul_mul_pow, hc4]
      simpa using h4.const_mul (t ^ 4 / 4))
  have hconst : ∀ k, Complex.exp (-((((c k • M k) * S k) ^ 2).trace : ℝ)) =
      Complex.exp (t * 0 * Complex.I - ((1 : NNReal) : ℝ) * t ^ 2 / 2) := by
    intro k
    rw [trace_smul_mul_pow, hc2 k]; congr 1; push_cast; ring
  simp_rw [hconst] at key
  have key2 := key.add_const (Complex.exp (t * 0 * Complex.I - ((1 : NNReal) : ℝ) * t ^ 2 / 2))
  simp only [sub_add_cancel, zero_add] at key2
  refine key2.congr fun k => ?_
  have hf : (fun x : EuclideanSpace ℝ (Fin (m k)) =>
      (quadForm (M k) x - (M k * S k).trace) / Real.sqrt (2 * v k)) =
      fun x => (Real.sqrt (2 * v k))⁻¹ * (quadForm (M k) x - (M k * S k).trace) := by
    funext x; rw [div_eq_inv_mul]
  rw [hf, charFun_map_mul_comp (by fun_prop), charFun_map_quadForm_sub (S k) (M k)]

/-- `tendstoInDistribution_quadForm_of` with the limit taken as the identity under `N(0,1)`. -/
theorem tendstoInDistribution_quadForm_id_of (hW : WeightedChiSqCharBound) {m : ℕ → ℕ}
    (S M : ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℝ) (hS : ∀ k, (S k).PosSemidef) (hM : ∀ k, (M k)ᵀ = M k)
    (hv : ∀ k, 0 < ((M k * S k) ^ 2).trace)
    (h4 : Tendsto (fun k => ((M k * S k) ^ 4).trace / ((M k * S k) ^ 2).trace ^ 2) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun k (x : EuclideanSpace ℝ (Fin (m k))) =>
        (quadForm (M k) x - (M k * S k).trace) / Real.sqrt (2 * ((M k * S k) ^ 2).trace))
      atTop id (fun k => multivariateGaussian 0 (S k)) (gaussianReal 0 1) :=
  tendstoInDistribution_quadForm_of hW S M hS hM hv h4 HasLaw.id

/-! ### Unconditional versions

The theorems above take the weighted chi-square bound `hW : WeightedChiSqCharBound` as a hypothesis (they were written in
parallel with its proof, suffix `_of`); it is proved in `AsymptoticStats.WeightedChiSquare`, so the CLT holds outright. -/

/-- **Uniform characteristic-function bound for Gaussian quadratic forms**: for every `ε > 0` there is `δ > 0` such that,
in every dimension, `tr((MS)⁴) ≤ δ` implies `|E e^{i(XᵀMX - tr MS)} - e^{-tr((MS)²)}| ≤ ε tr((MS)²)`, `X ~ N(0,S)`. -/
theorem charFun_quadForm_bound :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (S M : Matrix (Fin n) (Fin n) ℝ), S.PosSemidef → Mᵀ = M →
      ((M * S) ^ 4).trace ≤ δ →
      ‖charFun ((multivariateGaussian 0 S).map (fun x => quadForm M x - (M * S).trace)) 1
        - Complex.exp (-(((M * S) ^ 2).trace : ℝ))‖ ≤ ε * ((M * S) ^ 2).trace :=
  charFun_quadForm_bound_of weightedChiSqCharBound

/-- **CLT for Gaussian quadratic forms, characteristic-function form**: if `tr((MₖSₖ)²) ≤ C` and `tr((MₖSₖ)⁴) → 0`, then
`E e^{i(XᵀMₖX - tr MₖSₖ)} - e^{-tr((MₖSₖ)²)} → 0`. -/
theorem tendsto_charFun_quadForm {m : ℕ → ℕ}
    (S M : ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℝ) (hS : ∀ k, (S k).PosSemidef) (hM : ∀ k, (M k)ᵀ = M k)
    {C : ℝ} (hC : ∀ k, ((M k * S k) ^ 2).trace ≤ C)
    (h4 : Tendsto (fun k => ((M k * S k) ^ 4).trace) atTop (𝓝 0)) :
    Tendsto (fun k => charFun ((multivariateGaussian 0 (S k)).map
        (fun x => quadForm (M k) x - (M k * S k).trace)) 1
        - Complex.exp (-(((M k * S k) ^ 2).trace : ℝ))) atTop (𝓝 0) :=
  tendsto_charFun_quadForm_of weightedChiSqCharBound S M hS hM hC h4

/-- **CLT for Gaussian quadratic forms**: if `tr((MₖSₖ)⁴)/tr((MₖSₖ)²)² → 0` (equivalently `‖·‖_op/‖·‖_HS → 0` for
`Sₖ^{1/2}MₖSₖ^{1/2}`), then `(XᵀMₖX - tr(MₖSₖ))/√(2tr((MₖSₖ)²)) ⇒ N(0,1)`, `X ~ N(0,Sₖ)`. -/
theorem tendstoInDistribution_quadForm {m : ℕ → ℕ}
    (S M : ∀ k, Matrix (Fin (m k)) (Fin (m k)) ℝ) (hS : ∀ k, (S k).PosSemidef) (hM : ∀ k, (M k)ᵀ = M k)
    (hv : ∀ k, 0 < ((M k * S k) ^ 2).trace)
    (h4 : Tendsto (fun k => ((M k * S k) ^ 4).trace / ((M k * S k) ^ 2).trace ^ 2) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun k (x : EuclideanSpace ℝ (Fin (m k))) =>
        (quadForm (M k) x - (M k * S k).trace) / Real.sqrt (2 * ((M k * S k) ^ 2).trace))
      atTop Y (fun k => multivariateGaussian 0 (S k)) P' :=
  tendstoInDistribution_quadForm_of weightedChiSqCharBound S M hS hM hv h4 hY

end AsymptoticStats
