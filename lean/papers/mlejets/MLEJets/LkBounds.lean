import GaussianLean.Elementary.SegmentBounds
import GaussianLean.Moments.LintegralSquares

/-!
# Consequences of the likelihood hypotheses (`lem:lk-bounds` (ii)–(iv))

The pointwise part of (i) is `lk_bounds_i_pointwise` (`Skeleton/Tools.lean`). Here the integral steps of (ii)–(iv) are
proved for a general measure `μ` on a measurable space `X` (the frequency space, `μ` the spectral measure of the design),
a second measure `λ` (Lebesgue measure `dω`), a measurable "radius" `ρ : X → ℝ` (`ρ ω = |ω|`), with all integrals as lower
Lebesgue integrals of `ℝ≥0∞`-valued functions (so no integrability side conditions are needed: an infinite integral makes
a bound vacuous, never false). For a symbol `G = g ⊕ c`, `‖G‖²_μ = ∫ g² dμ + c² n`.

The hypotheses are those of the lemma itself:
* (F4): `∫ M_a² dμ ≤ C`, `∫ M_a⁴ dμ → 0`, `sup_{|ω|≤A} M_a → 0`; with noise `Δ_εε² n ≤ C`;
* (F5) (`F5`): for `A ≥ 1` and measurable `g`, `∫_{|ω|≤A} |g| dμ ≤ C₀ A^d sup_{|ω|≤A}|g|` and
  `∫_{|ω|>A} g² dμ ≤ C₀ ∫_{|ω|>A} g² dω`;
* (E): `|∂_{u_a} r| ≤ M_a`, `|∂_{u_a}∂_{u_b} r| ≤ M_a M_b` on `𝒰_n × H`;
* (N): `|∂_η r| ≤ C w'`, `|∂_{u_a}∂_η r| ≤ M_a w'`, `|∂²_η r| ≤ C w'`, with `0 ≤ w' ≤ 1`.
The derivative bounds are integrated along segments by the mean value theorem (`mvt_jet`, `mvt_nuis`), which is how the
paper uses them; `H` is convex and bounded (`‖η - η₀‖ ≤ D`), so the paper's `C` absorbs `D`.

`mvt_jet`, `mvt_nuis` are in `GaussianLean.Elementary.SegmentBounds`, `lint_sq_le_of_abs_le`, `lintegral_mul_sq_le` in
`GaussianLean.Moments.LintegralSquares`.
-/

namespace GaussianLean.R1

open MeasureTheory Set Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

/-! ## Integral steps -/

section Integrals

variable {X : Type*} [MeasurableSpace X]

/-- **Hypothesis (F5)** of `sec:lk-hyp` (a hypothesis of `lem:lk-bounds`), for a measure `μ`, a reference measure `λ`
(`dω`), a radius `ρ` (`|ω|`), constants `C₀` and `d`: for every `A ≥ 1` and measurable `g ≥ 0`,
`∫_{ρ≤A} g dμ ≤ C₀ A^d sup_{ρ≤A} g` (in the form: `g ≤ B` on `{ρ ≤ A}` gives `≤ C₀ A^d B`) and
`∫_{ρ>A} g dμ ≤ C₀ ∫_{ρ>A} g dλ` (the paper's `|g|` and `g²` range over all nonnegative measurable functions). -/
def F5 (μ lam : Measure X) (ρ : X → ℝ) (C₀ : ℝ) (d : ℕ) : Prop :=
  (∀ A : ℝ, 1 ≤ A → ∀ g : X → ℝ≥0∞, Measurable g → ∀ B : ℝ≥0∞, (∀ x, ρ x ≤ A → g x ≤ B) →
      ∫⁻ x in {x | ρ x ≤ A}, g x ∂μ ≤ ENNReal.ofReal (C₀ * A ^ d) * B) ∧
  (∀ A : ℝ, 1 ≤ A → ∀ g : X → ℝ≥0∞, Measurable g →
      ∫⁻ x in {x | A < ρ x}, g x ∂μ ≤ ENNReal.ofReal C₀ * ∫⁻ x in {x | A < ρ x}, g x ∂lam)

variable (μ : Measure X)

/-- **`lem:lk-bounds`(ii), first claim, jet coordinate.** By (E), `|∂_{u_a} r| ≤ M_a`, and `∂_{u_a} R` has no noise part
(`r_n` depends on `u_ε` only), so `‖∂_{u_a} R‖²_μ ≤ ∫ M_a² dμ ≤ C` by (F4). -/
theorem lk_ii_jet (h M : X → ℝ) (hM : ∀ x, |h x| ≤ M x) (C : ℝ≥0∞) (hF4 : ∫⁻ x, ENNReal.ofReal (M x ^ 2) ∂μ ≤ C) :
    ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ + ENNReal.ofReal (0 ^ 2 * 0) ≤ C := by
  simpa using (lint_sq_le_of_abs_le μ h M hM).trans hF4

/-- **`lem:lk-bounds`(ii), first claim, noise coordinate.** `∂_{u_ε} R = 0 ⊕ Δ_εε/σ²_{ε,0}`, so
`‖∂_{u_ε} R‖²_μ = Δ_εε² σ_{ε,0}⁻⁴ n ≤ C σ_{ε,0}⁻⁴` when `Δ_εε² n ≤ C` (F4). -/
theorem lk_ii_noise (Δ σ2 n C : ℝ) (hσ : 0 < σ2) (hF4 : Δ ^ 2 * n ≤ C) :
    (Δ / σ2) ^ 2 * n ≤ C / σ2 ^ 2 := by
  rw [div_pow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hF4 (by positivity)

/-- **`lem:lk-bounds`(ii), second claim.** If `|∂_{u_a}∂_{u_b} r| ≤ M_a M_b` (E), then
`‖∂_{u_a}∂_{u_b} R‖⁴_μ ≤ ∫ M_a⁴ dμ ∫ M_b⁴ dμ`, i.e. `‖∂_{u_a}∂_{u_b} R‖_μ ≤ (∫ M_a⁴ dμ ∫ M_b⁴ dμ)^{1/4}`
(the second derivatives involving `ε` vanish since `r_n` is affine in `u_ε`). -/
theorem lk_ii_second (h Ma Mb : X → ℝ) (hMa : Measurable Ma) (hMb : Measurable Mb) (hMa0 : ∀ x, 0 ≤ Ma x)
    (hMb0 : ∀ x, 0 ≤ Mb x) (hh : ∀ x, |h x| ≤ Ma x * Mb x) :
    (∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ) ^ 2 ≤
      (∫⁻ x, ENNReal.ofReal (Ma x ^ 4) ∂μ) * ∫⁻ x, ENNReal.ofReal (Mb x ^ 4) ∂μ := by
  have h1 : ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (Ma x ^ 2) * ENNReal.ofReal (Mb x ^ 2) ∂μ := by
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    have := hh x; have := abs_nonneg (h x); have := mul_nonneg (hMa0 x) (hMb0 x)
    exact ENNReal.ofReal_le_ofReal (by rw [← sq_abs]; nlinarith)
  have hfa : AEMeasurable (fun x => ENNReal.ofReal (Ma x ^ 2)) μ := (by fun_prop : Measurable _).aemeasurable
  have hfb : AEMeasurable (fun x => ENNReal.ofReal (Mb x ^ 2)) μ := (by fun_prop : Measurable _).aemeasurable
  have cs := lintegral_mul_sq_le μ hfa hfb
  have e : ∀ M : X → ℝ, (fun x => ENNReal.ofReal (M x ^ 2) ^ 2) = fun x => ENNReal.ofReal (M x ^ 4) := by
    intro M; funext x; rw [← ENNReal.ofReal_pow (sq_nonneg _)]; ring_nf
  rw [e Ma, e Mb] at cs
  exact (pow_le_pow_left₀ bot_le h1 2).trans cs

/-- `∫ M_a⁴ dμ → 0` and `∫ M_b⁴ dμ → 0` (F4) give `‖∂_{u_a}∂_{u_b} R‖_μ → 0`. -/
theorem lk_ii_second_tendsto (x A B : ℕ → ℝ≥0∞) (hA : Tendsto A atTop (𝓝 0)) (hB : Tendsto B atTop (𝓝 0))
    (h : ∀ n, x n ^ 2 ≤ A n * B n) : Tendsto x atTop (𝓝 0) := by
  have hAB : Tendsto (fun n => A n * B n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul hA (Or.inr ENNReal.zero_ne_top) hB (Or.inr ENNReal.zero_ne_top)
  have hx2 : Tendsto (fun n => x n ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAB (fun n => bot_le) h
  have hc : Continuous fun y : ℝ≥0∞ => y ^ (1 / 2 : ℝ) := ENNReal.continuous_rpow_const
  have := (hc.tendsto 0).comp hx2
  simp only [Function.comp_def] at this
  convert this using 1
  · funext n; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  · rw [ENNReal.zero_rpow_of_pos (by norm_num)]

/-- Splitting `∫ w² dμ` at `ρ = 1` with (F5): `∫ w² dμ ≤ C₀ (1 + ∫_{ρ>1} w² dω)` for `0 ≤ w ≤ 1`. -/
theorem lint_w_le (lam : Measure X) (ρ : X → ℝ) (hρ : Measurable ρ) (C₀ : ℝ) (d : ℕ) (hF5 : F5 μ lam ρ C₀ d)
    (w : X → ℝ) (hw : Measurable w) (hw1 : ∀ x, w x ^ 2 ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂μ ≤
      ENNReal.ofReal C₀ * (1 + ∫⁻ x in {x | 1 < ρ x}, ENNReal.ofReal (w x ^ 2) ∂lam) := by
  have hS : MeasurableSet {x | ρ x ≤ 1} := measurableSet_le hρ measurable_const
  have hcompl : {x | ρ x ≤ 1}ᶜ = {x | 1 < ρ x} := by ext x; simp
  have hg : Measurable fun x => ENNReal.ofReal (w x ^ 2) := by fun_prop
  rw [← lintegral_add_compl _ hS, hcompl, mul_add, mul_one]
  gcongr
  · have := hF5.1 1 le_rfl _ hg 1 (fun x _ => by simpa using ENNReal.ofReal_le_ofReal (hw1 x))
    simpa using this
  · exact hF5.2 1 le_rfl _ hg

/-- **`lem:lk-bounds`(iv), first claim.** If the first-order bound of (N) holds on `{u} × [η₀, η]`, integrated
(`mvt_nuis`) to `|r_{u,η} - r_{u,η₀}| ≤ K w'` (`K = C‖η - η₀‖`), and the noise parts coincide, then
`‖R_{u,η} - R_{u,η₀}‖²_μ ≤ K² ∫ w'² dμ ≤ K² C₀ (1 + ∫_{|ω|>1} w'² dω)` (finite as `2γ' > d`). -/
theorem lk_iv_a (lam : Measure X) (ρ : X → ℝ) (hρ : Measurable ρ) (C₀ : ℝ) (d : ℕ) (hF5 : F5 μ lam ρ C₀ d)
    (w : X → ℝ) (hw : Measurable w) (hw1 : ∀ x, w x ^ 2 ≤ 1) (h : X → ℝ) (K : ℝ) (hh : ∀ x, |h x| ≤ K * w x) :
    ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ ≤
      ENNReal.ofReal (K ^ 2) * (ENNReal.ofReal C₀ * (1 + ∫⁻ x in {x | 1 < ρ x}, ENNReal.ofReal (w x ^ 2) ∂lam)) := by
  calc ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal ((K * w x) ^ 2) ∂μ := lint_sq_le_of_abs_le μ h _ hh
    _ = ENNReal.ofReal (K ^ 2) * ∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext x; rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
    _ ≤ _ := by gcongr; exact lint_w_le μ lam ρ hρ C₀ d hF5 w hw hw1

/-- **`lem:lk-bounds`(iv), third claim.** With `|r^η| ≤ K w'` (as `r_{0,η₀} = 0`), for `A ≥ 1`,
`∫_{|ω|>A} (r^η)² dμ ≤ C₀ K² ∫_{|ω|>A} w'² dω`. -/
theorem lk_iv_c (lam : Measure X) (ρ : X → ℝ) (C₀ : ℝ) (d : ℕ) (hF5 : F5 μ lam ρ C₀ d)
    (w : X → ℝ) (h : X → ℝ) (hhm : Measurable h) (K : ℝ) (hh : ∀ x, |h x| ≤ K * w x) (A : ℝ) (hA : 1 ≤ A) :
    ∫⁻ x in {x | A < ρ x}, ENNReal.ofReal (h x ^ 2) ∂μ ≤
      ENNReal.ofReal C₀ * (ENNReal.ofReal (K ^ 2) * ∫⁻ x in {x | A < ρ x}, ENNReal.ofReal (w x ^ 2) ∂lam) := by
  refine (hF5.2 A hA _ (by fun_prop)).trans ?_
  gcongr
  calc ∫⁻ x in {x | A < ρ x}, ENNReal.ofReal (h x ^ 2) ∂lam
      ≤ ∫⁻ x in {x | A < ρ x}, ENNReal.ofReal ((K * w x) ^ 2) ∂lam := lint_sq_le_of_abs_le _ h _ hh
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext x; rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]

/-- **`lem:lk-bounds`(iv), fourth claim.** With `|r^η| ≤ K w' ≤ K`, for `A ≥ 1`, `∫_{|ω|≤A} |r^η| dμ ≤ C₀ A^d K`. -/
theorem lk_iv_d (lam : Measure X) (ρ : X → ℝ) (C₀ : ℝ) (d : ℕ) (hF5 : F5 μ lam ρ C₀ d)
    (w : X → ℝ) (hw1 : ∀ x, w x ≤ 1) (h : X → ℝ) (hhm : Measurable h) (K : ℝ) (hK : 0 ≤ K)
    (hh : ∀ x, |h x| ≤ K * w x) (A : ℝ) (hA : 1 ≤ A) :
    ∫⁻ x in {x | ρ x ≤ A}, ENNReal.ofReal |h x| ∂μ ≤ ENNReal.ofReal (C₀ * A ^ d) * ENNReal.ofReal K :=
  hF5.1 A hA _ (by fun_prop) _ fun x _ => ENNReal.ofReal_le_ofReal
    ((hh x).trans (by nlinarith [hw1 x]))

/-- **`lem:lk-bounds`(iv), second claim, fixed `n`.** If `|∂_{u_a} r_{0,η} - ∂_{u_a} r_{0,η₀}| ≤ K M_a w'` (integrating
`|∂_{u_a}∂_η r| ≤ M_a w'`), then for `A ≥ 1`, with `M_a² ≤ B_A` on `{|ω| ≤ A}` and `w'² ≤ τ_A` on `{|ω| > A}`
(`τ_A = (1+A)^{-2γ'}` for `w' = w_{γ'}`):
`‖∂_{u_a} R_{0,η} - ∂_{u_a} R_{0,η₀}‖²_μ ≤ K² {C₀ A^d B_A + τ_A ∫ M_a² dμ}`. -/
theorem lk_iv_b (lam : Measure X) (ρ : X → ℝ) (hρ : Measurable ρ) (C₀ : ℝ) (d : ℕ) (hF5 : F5 μ lam ρ C₀ d)
    (w M h : X → ℝ) (hw : Measurable w) (hM : Measurable M) (hw1 : ∀ x, w x ^ 2 ≤ 1) (K : ℝ)
    (hh : ∀ x, |h x| ≤ K * (M x * w x)) (A : ℝ) (hA : 1 ≤ A) (BA τA : ℝ≥0∞)
    (hBA : ∀ x, ρ x ≤ A → ENNReal.ofReal (M x ^ 2) ≤ BA) (hτA : ∀ x, A < ρ x → ENNReal.ofReal (w x ^ 2) ≤ τA) :
    ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ ≤
      ENNReal.ofReal (K ^ 2) * (ENNReal.ofReal (C₀ * A ^ d) * BA + τA * ∫⁻ x, ENNReal.ofReal (M x ^ 2) ∂μ) := by
  have hS : MeasurableSet {x | ρ x ≤ A} := measurableSet_le hρ measurable_const
  have hcompl : {x | ρ x ≤ A}ᶜ = {x | A < ρ x} := by ext x; simp
  calc ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal ((K * (M x * w x)) ^ 2) ∂μ :=
        lint_sq_le_of_abs_le μ h _ hh
    _ = ENNReal.ofReal (K ^ 2) * ∫⁻ x, ENNReal.ofReal ((M x * w x) ^ 2) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext x; rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
    _ ≤ _ := by
        gcongr
        rw [← lintegral_add_compl _ hS, hcompl]
        gcongr
        · refine hF5.1 A hA _ (by fun_prop) BA fun x hx => ?_
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hBA x hx)
          rw [mul_pow]; nlinarith [hw1 x, sq_nonneg (M x)]
        · calc ∫⁻ x in {x | A < ρ x}, ENNReal.ofReal ((M x * w x) ^ 2) ∂μ
              ≤ ∫⁻ x in {x | A < ρ x}, τA * ENNReal.ofReal (M x ^ 2) ∂μ := by
                refine setLIntegral_mono' (measurableSet_lt measurable_const hρ) fun x hx => ?_
                rw [mul_pow, mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
                gcongr
                exact hτA x hx
            _ ≤ τA * ∫⁻ x, ENNReal.ofReal (M x ^ 2) ∂μ := by
                rw [lintegral_const_mul _ (by fun_prop)]
                exact mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) bot_le

/-- **`lem:lk-bounds`(iv), second claim, the limit.** If for every `A ≥ 1` the stage-`n` bound is `a n A + b A` with
`a n A → 0` as `n → ∞` (`K² C₀ A^d sup_{|ω|≤A} M_a² → 0` by (F4)) and `b A → 0` as `A → ∞`
(`K² (1+A)^{-2γ'} C`), then `‖∂_{u_a} R_{0,η} - ∂_{u_a} R_{0,η₀}‖_μ → 0`. -/
theorem lk_iv_b_tendsto (x : ℕ → ℝ≥0∞) (a : ℕ → ℝ → ℝ≥0∞) (b : ℝ → ℝ≥0∞)
    (hx : ∀ A, 1 ≤ A → ∀ n, x n ≤ a n A + b A) (ha : ∀ A, 1 ≤ A → Tendsto (fun n => a n A) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hb) (ε / 2) hε2)
  set A := max A₀ 1
  have hbA : b A ≤ ε / 2 := hA₀ A (le_max_left _ _)
  have haA := (ENNReal.tendsto_nhds_zero.mp (ha A (le_max_right _ _))) (ε / 2) hε2
  filter_upwards [haA] with n hn
  calc x n ≤ a n A + b A := hx A (le_max_right _ _) n
    _ ≤ ε / 2 + ε / 2 := add_le_add hn hbA
    _ = ε := ENNReal.add_halves ε

/-- **`lem:lk-bounds`(iii), first claim.** On `𝒰_n × H`, integrating (E) from `0` (where `r_{0,η₀} = 0`) gives
`|r_{u,η₀}| ≤ ∑_a |u_a| M_a` (`mvt_jet`), and (iv) gives `|r_{u,η} - r_{u,η₀}| ≤ K w'`; the noise part is
`r_n = Δ_εε u_ε / σ²_{ε,0}`. With (F4) `∫ M_a² dμ ≤ C₄`, `Δ_εε² n ≤ C₄`, and `∫ w'² dμ ≤ C_w`:
`‖R_{u,η}‖²_μ ≤ 2|u|² q C₄ + 2K² C_w + C₄ σ_{ε,0}⁻⁴ u_ε² ≤ C (1 + |u|² + u_ε²)`. -/
theorem lk_iii {q : ℕ} (M : Fin q → X → ℝ) (hM : ∀ a, Measurable (M a)) (w : X → ℝ) (hw : Measurable w)
    (r : X → ℝ) (u : Fin q → ℝ) (K : ℝ) (hr : ∀ x, |r x| ≤ ∑ a, |u a| * M a x + K * w x)
    (C₄ Cw : ℝ) (hC₄ : 0 ≤ C₄) (hCw : 0 ≤ Cw) (hM2 : ∀ a, ∫⁻ x, ENNReal.ofReal (M a x ^ 2) ∂μ ≤ ENNReal.ofReal C₄)
    (hW2 : ∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂μ ≤ ENNReal.ofReal Cw)
    (Δ σ2 n uε : ℝ) (hσ : 0 < σ2) (hΔ : Δ ^ 2 * n ≤ C₄) :
    ∫⁻ x, ENNReal.ofReal (r x ^ 2) ∂μ + ENNReal.ofReal ((Δ * uε / σ2) ^ 2 * n) ≤
      ENNReal.ofReal ((2 * q * C₄ + 2 * K ^ 2 * Cw + C₄ / σ2 ^ 2) * (1 + ∑ a, u a ^ 2 + uε ^ 2)) := by
  set U2 := ∑ a, u a ^ 2
  have hU2 : 0 ≤ U2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  -- pointwise: `r² ≤ 2|u|² ∑ M_a² + 2K² w²`
  have hpt : ∀ x, r x ^ 2 ≤ ∑ a, (2 * U2) * M a x ^ 2 + 2 * K ^ 2 * w x ^ 2 := by
    intro x
    have hcs : (∑ a, |u a| * M a x) ^ 2 ≤ U2 * ∑ a, M a x ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => |u a|) (fun a => M a x)
      simpa [sq_abs, U2] using this
    have h2 : r x ^ 2 ≤ (∑ a, |u a| * M a x + K * w x) ^ 2 := by
      have := hr x; rw [← sq_abs (r x)]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h3 : (∑ a, |u a| * M a x + K * w x) ^ 2 ≤ 2 * (∑ a, |u a| * M a x) ^ 2 + 2 * (K * w x) ^ 2 := by
      nlinarith [sq_nonneg (∑ a, |u a| * M a x - K * w x)]
    rw [← Finset.mul_sum]; nlinarith
  have hint : ∫⁻ x, ENNReal.ofReal (r x ^ 2) ∂μ ≤
      ∑ a, ENNReal.ofReal (2 * U2) * ∫⁻ x, ENNReal.ofReal (M a x ^ 2) ∂μ +
        ENNReal.ofReal (2 * K ^ 2) * ∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂μ := by
    calc ∫⁻ x, ENNReal.ofReal (r x ^ 2) ∂μ
        ≤ ∫⁻ x, (∑ a, ENNReal.ofReal (2 * U2) * ENNReal.ofReal (M a x ^ 2) +
            ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal (w x ^ 2)) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          simp_rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * U2 by positivity)]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => by positivity),
            ← ENNReal.ofReal_add (Finset.sum_nonneg fun a _ => by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by simpa [mul_assoc] using hpt x)
      _ = _ := by
          rw [lintegral_add_right _ (by fun_prop), lintegral_finsetSum _ (fun a _ => by fun_prop)]
          congr 1
          · refine Finset.sum_congr rfl fun a _ => ?_
            exact lintegral_const_mul _ (by fun_prop)
          · exact lintegral_const_mul _ (by fun_prop)
  have hnoise : (Δ * uε / σ2) ^ 2 * n ≤ C₄ / σ2 ^ 2 * uε ^ 2 := by
    have := lk_ii_noise Δ σ2 n C₄ hσ hΔ
    have e : (Δ * uε / σ2) ^ 2 * n = (Δ / σ2) ^ 2 * n * uε ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hsum : ∑ a, ENNReal.ofReal (2 * U2) * ∫⁻ x, ENNReal.ofReal (M a x ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * U2 * q * C₄) := by
    calc ∑ a, ENNReal.ofReal (2 * U2) * ∫⁻ x, ENNReal.ofReal (M a x ^ 2) ∂μ
        ≤ ∑ _a : Fin q, ENNReal.ofReal (2 * U2) * ENNReal.ofReal C₄ := Finset.sum_le_sum fun a _ => by gcongr; exact hM2 a
      _ = ENNReal.ofReal (2 * U2 * q * C₄) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hwt : ENNReal.ofReal (2 * K ^ 2) * ∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂μ ≤ ENNReal.ofReal (2 * K ^ 2 * Cw) := by
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * K ^ 2 by positivity)]
    exact mul_le_mul_of_nonneg_left hW2 bot_le
  calc ∫⁻ x, ENNReal.ofReal (r x ^ 2) ∂μ + ENNReal.ofReal ((Δ * uε / σ2) ^ 2 * n)
      ≤ ENNReal.ofReal (2 * U2 * q * C₄) + ENNReal.ofReal (2 * K ^ 2 * Cw) +
          ENNReal.ofReal (C₄ / σ2 ^ 2 * uε ^ 2) := by
        gcongr
        exact hint.trans (add_le_add hsum hwt)
    _ = ENNReal.ofReal (2 * U2 * q * C₄ + 2 * K ^ 2 * Cw + C₄ / σ2 ^ 2 * uε ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : 0 ≤ C₄ / σ2 ^ 2 := by positivity
        have h2 : 0 ≤ 2 * (q : ℝ) * C₄ := by positivity
        have h3 : 0 ≤ 2 * K ^ 2 * Cw := by positivity
        nlinarith [mul_nonneg h2 (sq_nonneg uε), mul_nonneg h3 hU2, mul_nonneg h3 (sq_nonneg uε),
          mul_nonneg h1 hU2, mul_nonneg h2 hU2, mul_nonneg h1 (sq_nonneg uε)]

end Integrals

end GaussianLean.R1
