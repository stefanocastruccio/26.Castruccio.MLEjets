import AsymptoticStats.Basic
import GaussianLean.Moments.RealMoments

/-!
# Characteristic function of a centred weighted chi-square sum

For `ζₖ` i.i.d. `N(0,1)` and small weights `τₖ`, `E exp(i ∑ τₖ (ζₖ² - 1)) ≈ exp(-∑ τₖ²)`, uniformly in the number of terms,
with error `o(1) · ∑ τₖ²`. This is the Lyapunov/Lindeberg step of the CLT for Gaussian quadratic forms.

## Main results

* `charFun_sub_quadratic_isLittleO`: `φ_μ(t) = 1 - σ² t²/2 + o(t²)` for `μ` with mean `0` and second moment `σ²`;
* `centredChiSq`: the law of `ζ² - 1`; `integral_centredChiSq`, `integral_sq_centredChiSq` (mean `0`, second moment `2`);
* `charFun_centredChiSq_isLittleO`, `exp_neg_sq_isLittleO`: both `φ(t)` and `exp(-t²)` are `1 - t² + o(t²)`;
* `norm_charFun_centredChiSq_sub_exp_le`: one-variable bound `‖φ(s) - exp(-s²)‖ ≤ ε s²` for `|s| ≤ δ`;
* `charFun_weightedChiSq`: product formula `charFun(law of ∑ τₖ(ζₖ² - 1)) t = ∏ₖ φ(τₖ t)`;
* `norm_prod_sub_prod_le_sum`: `‖∏ aₖ - ∏ bₖ‖ ≤ ∑ ‖aₖ - bₖ‖` when all `‖aₖ‖, ‖bₖ‖ ≤ 1`;
* `weightedChiSqCharBound`: the main result, `WeightedChiSqCharBound` of `AsymptoticStats.Basic`;
* `tendsto_charFun_weightedChiSq_sub_exp` (and `_of_iSup`): the corollary for triangular arrays of weights with
  `maxₖ |τₖ⁽ⁿ⁾| → 0` and bounded `∑ₖ (τₖ⁽ⁿ⁾)²`.
-/

open MeasureTheory Filter ProbabilityTheory Complex Asymptotics
open scoped Topology

namespace AsymptoticStats

/-- Second-order expansion at `0` of the characteristic function of a probability measure on `ℝ` with mean `0` and
second moment `σ2`: `φ(t) = 1 - σ2 t²/2 + o(t²)`. -/
theorem charFun_sub_quadratic_isLittleO {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : MemLp id 2 μ)
    (h0 : ∫ x, x ∂μ = 0) {σ2 : ℝ} (h2 : ∫ x, x ^ 2 ∂μ = σ2) :
    (fun t : ℝ => charFun μ t - (1 - σ2 * t ^ 2 / 2)) =o[𝓝 0] fun t => t ^ 2 := by
  have hT : ∀ t : ℝ, taylorWithinEval (charFun μ) 2 Set.univ 0 t = 1 - σ2 * t ^ 2 / 2 := by
    intro t
    rw [taylorWithinEval_charFun_zero hint t]
    simp [Finset.sum_range_succ, h0, h2]
    ring_nf
    simp [I_sq]
    ring
  have := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (contDiff_charFun (μ := μ) (n := 2) hint)
  simp only [hT, sub_zero] at this
  exact this

/-- Law of `ζ² - 1` for `ζ ~ N(0,1)` (centred chi-square with one degree of freedom). -/
noncomputable def centredChiSq : Measure ℝ := (gaussianReal 0 1).map (fun x => x ^ 2 - 1)

/-- The law of `ζ² - 1` is a probability measure. -/
instance : IsProbabilityMeasure centredChiSq :=
  by unfold centredChiSq; infer_instance

/-- `ζ² - 1` has finite second moment. -/
lemma memLp_centredChiSq : MemLp id 2 centredChiSq := by
  unfold centredChiSq
  rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact (GaussianLean.memLp_sq_gaussianReal 1).sub (memLp_const 1)

/-- `E[ζ² - 1] = 0`. -/
lemma integral_centredChiSq : ∫ x, x ∂centredChiSq = 0 := by
  unfold centredChiSq
  rw [integral_map (by fun_prop) (by fun_prop), integral_sub
    (GaussianLean.integrable_pow_gaussianReal 1 2) (integrable_const 1),
    GaussianLean.integral_sq_gaussianReal]
  simp

/-- `E[(ζ² - 1)²] = 2`. -/
lemma integral_sq_centredChiSq : ∫ x, x ^ 2 ∂centredChiSq = 2 := by
  unfold centredChiSq
  rw [integral_map (by fun_prop) (by fun_prop)]
  have h : (fun x : ℝ => (x ^ 2 - 1) ^ 2) = fun x => x ^ 4 - 2 * x ^ 2 + 1 := by
    funext x; ring
  rw [h, integral_add, integral_sub, integral_const_mul, GaussianLean.integral_pow_four_gaussianReal,
    GaussianLean.integral_sq_gaussianReal]
  · simp; norm_num
  · exact GaussianLean.integrable_pow_gaussianReal 1 4
  · exact (GaussianLean.integrable_pow_gaussianReal 1 2).const_mul 2
  · exact (GaussianLean.integrable_pow_gaussianReal 1 4).sub
      ((GaussianLean.integrable_pow_gaussianReal 1 2).const_mul 2)
  · exact integrable_const 1

/-- `E exp(it(ζ² - 1)) = 1 - t² + o(t²)` as `t → 0`. -/
theorem charFun_centredChiSq_isLittleO :
    (fun t : ℝ => charFun centredChiSq t - (1 - t ^ 2)) =o[𝓝 0] fun t => t ^ 2 := by
  have := charFun_sub_quadratic_isLittleO memLp_centredChiSq integral_centredChiSq integral_sq_centredChiSq
  convert this using 3; push_cast; ring

/-- `exp(-t²) = 1 - t² + o(t²)` as `t → 0` (the characteristic function of `N(0,2)`). -/
theorem exp_neg_sq_isLittleO :
    (fun t : ℝ => Complex.exp (-(t ^ 2 : ℝ)) - (1 - t ^ 2)) =o[𝓝 0] fun t => t ^ 2 := by
  have := charFun_sub_quadratic_isLittleO (μ := gaussianReal 0 2) (σ2 := 2)
    (by simpa using memLp_id_gaussianReal (μ := 0) (v := 2) 2) (by simp)
    (by simpa using GaussianLean.integral_sq_gaussianReal 2)
  convert this using 3 with t
  · rw [charFun_gaussianReal]; push_cast; ring_nf
  · push_cast; ring

/-- **One-variable bound**: for every `ε > 0` there is `δ > 0` with
`‖E exp(is(ζ² - 1)) - exp(-s²)‖ ≤ ε s²` whenever `|s| ≤ δ`. -/
theorem norm_charFun_centredChiSq_sub_exp_le {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ s : ℝ, |s| ≤ δ →
      ‖charFun centredChiSq s - Complex.exp (-(s ^ 2 : ℝ))‖ ≤ ε * s ^ 2 := by
  have h := (charFun_centredChiSq_isLittleO.sub exp_neg_sq_isLittleO).def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ / 2, by positivity, fun s hs => ?_⟩
  have := hball (y := s) (by rw [Real.dist_eq, sub_zero]; linarith)
  simp only [sub_sub_sub_cancel_right, norm_pow, Real.norm_eq_abs, sq_abs] at this
  exact this

/-- **Product formula**: for i.i.d. `ζₖ ~ N(0,1)`, the characteristic function of `∑ τₖ (ζₖ² - 1)` is
`t ↦ ∏ₖ φ(τₖ t)`, `φ` the characteristic function of `ζ² - 1`. -/
theorem charFun_weightedChiSq {m : ℕ} (τ : Fin m → ℝ) (t : ℝ) :
    charFun ((Measure.pi fun _ : Fin m => gaussianReal 0 1).map (fun z => ∑ k, τ k * (z k ^ 2 - 1))) t
      = ∏ k, charFun centredChiSq (τ k * t) := by
  have hind : iIndepFun (fun k (z : Fin m → ℝ) => τ k * (z k ^ 2 - 1))
      (Measure.pi fun _ : Fin m => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun k (x : ℝ) => τ k * (x ^ 2 - 1)) fun k => by fun_prop
  rw [hind.charFun_map_fun_sum_eq_prod (fun k => (by fun_prop : Measurable _).aemeasurable),
    Finset.prod_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [charFun_map_mul_comp (f := fun z : Fin m → ℝ => z k ^ 2 - 1)
    (by fun_prop : Measurable _).aemeasurable]
  congr 1
  have hmp := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) k
  have hc : (fun z : Fin m → ℝ => z k ^ 2 - 1) = (fun x : ℝ => x ^ 2 - 1) ∘ Function.eval k := rfl
  unfold centredChiSq
  rw [hc, ← Measure.map_map (by fun_prop) (by fun_prop), hmp.map_eq]

/-- **Telescoping inequality**: if `‖aₖ‖ ≤ 1` and `‖bₖ‖ ≤ 1` for `k ∈ s`, then
`‖∏ₖ aₖ - ∏ₖ bₖ‖ ≤ ∑ₖ ‖aₖ - bₖ‖`. -/
theorem norm_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ k ∈ s, ‖a k‖ ≤ 1) (hb : ∀ k ∈ s, ‖b k‖ ≤ 1) :
    ‖∏ k ∈ s, a k - ∏ k ∈ s, b k‖ ≤ ∑ k ∈ s, ‖a k - b k‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have ha' := ha i (Finset.mem_insert_self i s)
    have hbs : ‖∏ k ∈ s, b k‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    have ih' := ih (fun k hk => ha k (Finset.mem_insert_of_mem hk)) fun k hk => hb k (Finset.mem_insert_of_mem hk)
    have e : a i * ∏ k ∈ s, a k - b i * ∏ k ∈ s, b k
        = a i * (∏ k ∈ s, a k - ∏ k ∈ s, b k) + (a i - b i) * ∏ k ∈ s, b k := by ring
    rw [e]
    calc ‖a i * (∏ k ∈ s, a k - ∏ k ∈ s, b k) + (a i - b i) * ∏ k ∈ s, b k‖
        ≤ ‖a i‖ * ‖∏ k ∈ s, a k - ∏ k ∈ s, b k‖ + ‖a i - b i‖ * ‖∏ k ∈ s, b k‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 1 * ∑ k ∈ s, ‖a k - b k‖ + ‖a i - b i‖ * 1 := by gcongr
      _ = ‖a i - b i‖ + ∑ k ∈ s, ‖a k - b k‖ := by ring

/-- `‖exp(-x²)‖ ≤ 1` for real `x`. -/
lemma norm_exp_neg_sq_le_one (x : ℝ) : ‖Complex.exp (-(x ^ 2 : ℝ))‖ ≤ 1 := by
  rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])

/-- **Main result** (`WeightedChiSqCharBound`): for every `ε > 0` there is `δ > 0` such that for all `m` and weights
`τ : Fin m → ℝ` with `|τₖ| ≤ δ`, `‖E exp(i ∑ τₖ(ζₖ² - 1)) - exp(-∑ τₖ²)‖ ≤ ε ∑ τₖ²` (`ζₖ` i.i.d. `N(0,1)`). -/
theorem weightedChiSqCharBound : WeightedChiSqCharBound := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := norm_charFun_centredChiSq_sub_exp_le hε
  refine ⟨δ, hδ, fun m τ hτ => ?_⟩
  rw [charFun_weightedChiSq, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Complex.exp_sum]
  simp only [mul_one]
  calc ‖∏ k, charFun centredChiSq (τ k) - ∏ k, Complex.exp (-((τ k ^ 2 : ℝ) : ℂ))‖
      ≤ ∑ k, ‖charFun centredChiSq (τ k) - Complex.exp (-((τ k ^ 2 : ℝ) : ℂ))‖ :=
        norm_prod_sub_prod_le_sum _ _ _ (fun k _ => norm_charFun_le_one _)
          fun k _ => by simpa using norm_exp_neg_sq_le_one (τ k)
    _ ≤ ∑ k, ε * τ k ^ 2 := Finset.sum_le_sum fun k _ => by simpa using h1 (τ k) (hτ k)
    _ = ε * ∑ k, τ k ^ 2 := by rw [Finset.mul_sum]

/-- **CLT form** of the bound: along any filter, if the weights `τ⁽ⁿ⁾ : Fin (mₙ) → ℝ` are uniformly small
(`maxₖ |τₖ⁽ⁿ⁾| → 0`, written as: for every `δ > 0`, eventually `|τₖ⁽ⁿ⁾| ≤ δ` for all `k`) and `∑ₖ (τₖ⁽ⁿ⁾)² ≤ B`
eventually, then `E exp(i ∑ τₖ⁽ⁿ⁾(ζₖ² - 1)) - exp(-∑ (τₖ⁽ⁿ⁾)²) → 0`. -/
theorem tendsto_charFun_weightedChiSq_sub_exp {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    (τ : ∀ n, Fin (m n) → ℝ) {B : ℝ}
    (hmax : ∀ δ > (0 : ℝ), ∀ᶠ n in l, ∀ k, |τ n k| ≤ δ) (hB : ∀ᶠ n in l, ∑ k, τ n k ^ 2 ≤ B) :
    Tendsto (fun n => charFun ((Measure.pi fun _ : Fin (m n) => gaussianReal 0 1).map
        (fun z => ∑ k, τ n k * (z k ^ 2 - 1))) 1 - Complex.exp (-(∑ k, τ n k ^ 2 : ℝ))) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < ε / (2 * (|B| + 1)) := by positivity
  obtain ⟨δ, hδ, h⟩ := weightedChiSqCharBound _ hc
  filter_upwards [hmax δ hδ, hB] with n hn hBn
  rw [dist_zero_right]
  have hS : 0 ≤ ∑ k, τ n k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ ε / (2 * (|B| + 1)) * ∑ k, τ n k ^ 2 := h _ _ hn
    _ ≤ ε / (2 * (|B| + 1)) * (|B| + 1) := by gcongr; linarith [le_abs_self B]
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- Variant of `tendsto_charFun_weightedChiSq_sub_exp` with the hypothesis `⨆ₖ |τₖ⁽ⁿ⁾| → 0` (the maximal weight
tends to zero; the supremum over the empty index set is `0`). -/
theorem tendsto_charFun_weightedChiSq_sub_exp_of_iSup {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    (τ : ∀ n, Fin (m n) → ℝ) {B : ℝ}
    (hmax : Tendsto (fun n => ⨆ k, |τ n k|) l (𝓝 0)) (hB : ∀ᶠ n in l, ∑ k, τ n k ^ 2 ≤ B) :
    Tendsto (fun n => charFun ((Measure.pi fun _ : Fin (m n) => gaussianReal 0 1).map
        (fun z => ∑ k, τ n k * (z k ^ 2 - 1))) 1 - Complex.exp (-(∑ k, τ n k ^ 2 : ℝ))) l (𝓝 0) := by
  refine tendsto_charFun_weightedChiSq_sub_exp τ (fun δ hδ => ?_) hB
  filter_upwards [(Metric.tendsto_nhds.1 hmax) δ hδ] with n hn k
  rw [Real.dist_eq, sub_zero] at hn
  exact (le_ciSup (Set.finite_range _).bddAbove k).trans ((le_abs_self _).trans hn.le)

end AsymptoticStats

