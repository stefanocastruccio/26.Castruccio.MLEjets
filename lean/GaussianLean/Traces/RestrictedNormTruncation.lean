import Mathlib
import GaussianLean.Traces.Compressions

/-!
# Restricted norms: second part of (a) and truncation (`lem:tr-sigma`(a),(b))

Setting: a finite-dimensional real normed space `E` of dimension `d` (the frequencies) with an additive Haar measure
`μ` (Lebesgue measure), the true density `f₀ ≥ 0` and `ν = f₀ dω` (`μ.withDensity`). As in `restricted_norm_le`, a
unit vector `w = (w₁, w₂) ∈ V` enters through `a = |w₁|²` (with `∫ a dν + ‖w₂‖² ≤ 1` and `a ≤ ϰ`).

* `tr_sigma_a_measure`: `∫_{|ω|>A} g² dμ_T ≤ ϰ ∫_{|ω|>A} g² f₀` where `μ_T = k f₀ dω`, `k ≤ ϰ` (second claim of (a)).
* `tail_lintegral_le`: `∫_{|ω|>A} F ≤ B A^{-δ/2} ∫ (1+|ω|)^{-(d+δ/2)}` if `F ≤ B(1+|ω|)^{2κ-2β}`, `2β - d - 2κ ≥ δ > 0`.
* `tr_sigma_truncation`: **(b), first claim**: `ϰ ≤ n^{C₁}`, `f₀ ≤ C_f(1+|ω|)^{-2β₀}`, `|g| ≤ B n^{C₄}(1+|ω|)^κ`,
  `2β₀ - d - 2κ ≥ δ > 0`: for every `C₃ ≥ 0` the explicit `C₂ = truncC2 …` (depending only on `C₁, C₃, C₄, δ`, `B`,
  `C_f`, `d`, `μ`) gives `ϰ ∫_{|ω|>n^{C₂}} g² f₀ ≤ n^{-C₃}` for every `n ≥ 2`.
* `tr_sigma_log`: **(b), last claim**: if `|g| ≤ B(1+log(1+|ω|))^k` and `ϰ ≤ n^{C₁}`, then
  `‖(g ⊕ 0) w‖² ≤ C (log n)^{2k}` for every unit `w ∈ V`, `n ≥ 2`, with `C` independent of `n` (so
  `σ(g ⊕ 0) ≤ C^{1/2} (log n)^k`).
-/

open MeasureTheory Metric Filter Set Real
open scoped ENNReal

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **`lem:tr-sigma`(a), second claim**: if the spectral measure is `μ_T = k ν` (`ν = f₀ dω`) with `k ≤ ϰ`, then
`∫_S g² dμ_T ≤ ϰ ∫_S g² dν` for every set `S` (`S = {|ω| > A}`). -/
theorem tr_sigma_a_measure {X : Type*} [MeasurableSpace X] (ν : Measure X) (k g2 : X → ℝ≥0∞) (hk : Measurable k) (hg2 : Measurable g2)
    (κ : ℝ≥0∞) (hkκ : ∀ x, k x ≤ κ) (S : Set X) (hS : MeasurableSet S) :
    ∫⁻ x in S, g2 x ∂(ν.withDensity k) ≤ κ * ∫⁻ x in S, g2 x ∂ν := by
  rw [restrict_withDensity hS]
  calc ∫⁻ x, g2 x ∂((ν.restrict S).withDensity k) ≤ ∫⁻ x, (k * g2) x ∂(ν.restrict S) :=
        lintegral_withDensity_le_lintegral_mul _ hk _
    _ ≤ ∫⁻ x, κ * g2 x ∂(ν.restrict S) := lintegral_mono fun x => by
        simp only [Pi.mul_apply]; gcongr; exact hkκ x
    _ = κ * ∫⁻ x in S, g2 x ∂ν := lintegral_const_mul _ hg2

/-- The constant `∫ (1+|ω|)^{-(d+δ/2)} dω`. -/
noncomputable def tailConst (δ : ℝ) : ℝ := ∫ x, (1 + ‖x‖) ^ (-((Module.finrank ℝ E : ℝ) + δ / 2)) ∂μ

/-- **Tail integral.** If `F ≤ B(1+|ω|)^{2κ-2β}` with `2κ + d + δ ≤ 2β`, `δ > 0`, `A > 0`, `B ≥ 0`, then
`∫_{|ω|>A} F ≤ B A^{-δ/2} ∫ (1+|ω|)^{-(d+δ/2)}`. -/
theorem tail_lintegral_le {β κ δ A B : ℝ} (hδ : 0 < δ) (hκβ : 2 * κ + Module.finrank ℝ E + δ ≤ 2 * β)
    (hA : 0 < A) (hB : 0 ≤ B) (F : E → ℝ) (hF : ∀ x, F x ≤ B * (1 + ‖x‖) ^ (2 * κ - 2 * β)) :
    ∫⁻ x in {x : E | A < ‖x‖}, ENNReal.ofReal (F x) ∂μ ≤ ENNReal.ofReal (B * A ^ (-(δ / 2)) * tailConst μ δ) := by
  set d := (Module.finrank ℝ E : ℝ)
  have hint : Integrable (fun x : E => (1 + ‖x‖) ^ (-(d + δ / 2))) μ := integrable_one_add_norm (by linarith)
  have hpt : ∀ x ∈ {x : E | A < ‖x‖}, F x ≤ B * A ^ (-(δ / 2)) * (1 + ‖x‖) ^ (-(d + δ / 2)) := by
    intro x hx
    have hx' : A < ‖x‖ := hx
    have hp : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hp0 : 0 < 1 + ‖x‖ := by linarith
    calc F x ≤ B * (1 + ‖x‖) ^ (2 * κ - 2 * β) := hF x
      _ ≤ B * (1 + ‖x‖) ^ (-(δ / 2) + -(d + δ / 2)) := by
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp (by linarith)) hB
      _ = B * ((1 + ‖x‖) ^ (-(δ / 2)) * (1 + ‖x‖) ^ (-(d + δ / 2))) := by rw [Real.rpow_add hp0]
      _ ≤ B * (A ^ (-(δ / 2)) * (1 + ‖x‖) ^ (-(d + δ / 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp0.le _)) hB
          exact Real.rpow_le_rpow_of_nonpos hA (by linarith : A ≤ 1 + ‖x‖) (by linarith : -(δ / 2) ≤ 0)
      _ = B * A ^ (-(δ / 2)) * (1 + ‖x‖) ^ (-(d + δ / 2)) := by ring
  have hK : 0 ≤ B * A ^ (-(δ / 2)) := by positivity
  calc ∫⁻ x in {x : E | A < ‖x‖}, ENNReal.ofReal (F x) ∂μ
      ≤ ∫⁻ x in {x : E | A < ‖x‖}, ENNReal.ofReal (B * A ^ (-(δ / 2)) * (1 + ‖x‖) ^ (-(d + δ / 2))) ∂μ :=
        setLIntegral_mono' (measurableSet_lt measurable_const measurable_norm) fun x hx =>
          ENNReal.ofReal_le_ofReal (hpt x hx)
    _ ≤ ∫⁻ x, ENNReal.ofReal (B * A ^ (-(δ / 2)) * (1 + ‖x‖) ^ (-(d + δ / 2))) ∂μ := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ x, B * A ^ (-(δ / 2)) * (1 + ‖x‖) ^ (-(d + δ / 2)) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (Eventually.of_forall fun x => by positivity)).symm
    _ = ENNReal.ofReal (B * A ^ (-(δ / 2)) * tailConst μ δ) := by rw [integral_const_mul]; rfl


/-- The truncation exponent `C₂ = 2(C₁ + 2C₄ + C₃ + max(0, log K / log 2))/δ` of `lem:tr-sigma`(b). -/
noncomputable def truncC2 (C₁ C₃ C₄ δ K : ℝ) : ℝ := 2 * (C₁ + 2 * C₄ + C₃ + max 0 (Real.log K / Real.log 2)) / δ

/-- `K n^{-m} ≤ 1` for `m = max(0, log K / log 2)`, `K ≥ 0`, `n ≥ 2`. -/
lemma mul_rpow_neg_max_le_one {K n : ℝ} (hK : 0 ≤ K) (hn : 2 ≤ n) :
    K * n ^ (-max 0 (Real.log K / Real.log 2)) ≤ 1 := by
  have hn0 : 0 < n := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_total K 1 with h | h
  · have : n ^ (-max 0 (Real.log K / Real.log 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp)
    nlinarith [Real.rpow_nonneg hn0.le (-max 0 (Real.log K / Real.log 2))]
  · have hK0 : 0 < K := by linarith
    have hm : max 0 (Real.log K / Real.log 2) = Real.log K / Real.log 2 :=
      max_eq_right (div_nonneg (Real.log_nonneg h) hl2.le)
    rw [hm, Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hn0 _)]
    calc K = (2 : ℝ) ^ (Real.log K / Real.log 2) := by
          rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hl2.ne', Real.exp_log hK0]
      _ ≤ n ^ (Real.log K / Real.log 2) :=
          Real.rpow_le_rpow (by norm_num) hn (div_nonneg (Real.log_nonneg h) hl2.le)

/-- **`lem:tr-sigma`(b), truncation.** Let `f₀ ≤ C_f(1+|ω|)^{-2β₀}`, `|g| ≤ B n^{C₄}(1+|ω|)^κ`,
`2β₀ - d - 2κ ≥ δ > 0`, `0 ≤ ϰ ≤ n^{C₁}`, `n ≥ 2`, `C₁, C₃, C₄ ≥ 0`. With
`C₂ = truncC2 C₁ C₃ C₄ δ (B² C_f T_δ)` (`T_δ = tailConst μ δ`), `ϰ ∫_{|ω|>n^{C₂}} g² f₀ ≤ n^{-C₃}`. -/
theorem tr_sigma_truncation {β κ δ B Cf C₁ C₃ C₄ n ϰ : ℝ} (hδ : 0 < δ)
    (hκβ : 2 * κ + Module.finrank ℝ E + δ ≤ 2 * β) (hB : 0 ≤ B) (hCf : 0 ≤ Cf) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃)
    (hC₄ : 0 ≤ C₄) (hn : 2 ≤ n) (hϰ0 : 0 ≤ ϰ) (hϰ : ϰ ≤ n ^ C₁) (f₀ g : E → ℝ) (hf0 : ∀ x, 0 ≤ f₀ x)
    (hf : ∀ x, f₀ x ≤ Cf * (1 + ‖x‖) ^ (-(2 * β))) (hg : ∀ x, |g x| ≤ B * n ^ C₄ * (1 + ‖x‖) ^ κ) :
    ENNReal.ofReal ϰ * ∫⁻ x in {x : E | n ^ truncC2 C₁ C₃ C₄ δ (B ^ 2 * Cf * tailConst μ δ) < ‖x‖},
        ENNReal.ofReal (g x ^ 2 * f₀ x) ∂μ ≤ ENNReal.ofReal (n ^ (-C₃)) := by
  have hn0 : 0 < n := by linarith
  set T := tailConst μ δ
  have hT : 0 ≤ T := integral_nonneg fun x => by positivity
  set K := B ^ 2 * Cf * T
  have hK : 0 ≤ K := by positivity
  set m := max 0 (Real.log K / Real.log 2)
  set C₂ := truncC2 C₁ C₃ C₄ δ K
  have hC₂ : C₂ * (δ / 2) = C₁ + 2 * C₄ + C₃ + m := by
    simp only [C₂, truncC2, m]; field_simp
  set A := n ^ C₂
  have hA : 0 < A := Real.rpow_pos_of_pos hn0 _
  have hF : ∀ x, g x ^ 2 * f₀ x ≤ (B ^ 2 * n ^ (2 * C₄) * Cf) * (1 + ‖x‖) ^ (2 * κ - 2 * β) := by
    intro x
    have hp0 : 0 < 1 + ‖x‖ := by positivity
    have hg2 : g x ^ 2 ≤ (B * n ^ C₄ * (1 + ‖x‖) ^ κ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
    have e1 : (B * n ^ C₄ * (1 + ‖x‖) ^ κ) ^ 2 = B ^ 2 * n ^ (2 * C₄) * (1 + ‖x‖) ^ (2 * κ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (n ^ C₄), ← Real.rpow_mul hn0.le,
        ← Real.rpow_natCast ((1 + ‖x‖) ^ κ), ← Real.rpow_mul hp0.le]
      push_cast; ring_nf
    calc g x ^ 2 * f₀ x ≤ (B ^ 2 * n ^ (2 * C₄) * (1 + ‖x‖) ^ (2 * κ)) * (Cf * (1 + ‖x‖) ^ (-(2 * β))) := by
          rw [← e1]; exact mul_le_mul hg2 (hf x) (hf0 x) (sq_nonneg _)
      _ = (B ^ 2 * n ^ (2 * C₄) * Cf) * (1 + ‖x‖) ^ (2 * κ - 2 * β) := by
          rw [sub_eq_add_neg, Real.rpow_add hp0]; ring
  have htail := tail_lintegral_le μ hδ hκβ hA (by positivity) (fun x => g x ^ 2 * f₀ x) hF
  calc ENNReal.ofReal ϰ * ∫⁻ x in {x : E | A < ‖x‖}, ENNReal.ofReal (g x ^ 2 * f₀ x) ∂μ
      ≤ ENNReal.ofReal ϰ * ENNReal.ofReal (B ^ 2 * n ^ (2 * C₄) * Cf * A ^ (-(δ / 2)) * T) := by gcongr
    _ = ENNReal.ofReal (ϰ * (B ^ 2 * n ^ (2 * C₄) * Cf * A ^ (-(δ / 2)) * T)) := (ENNReal.ofReal_mul hϰ0).symm
    _ ≤ ENNReal.ofReal (n ^ (-C₃)) := by
        apply ENNReal.ofReal_le_ofReal
        have hAδ : A ^ (-(δ / 2)) = n ^ (-(C₁ + 2 * C₄ + C₃ + m)) := by
          simp only [A]; rw [← Real.rpow_mul hn0.le, ← hC₂]; ring_nf
        rw [hAδ]
        have hsplit : n ^ (-(C₁ + 2 * C₄ + C₃ + m)) = n ^ (-C₁) * n ^ (-(2 * C₄)) * n ^ (-C₃) * n ^ (-m) := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; ring_nf
        rw [hsplit]
        have h1 : ϰ * n ^ (-C₁) ≤ 1 := by
          rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hn0 _)]; exact hϰ
        have h2 : n ^ (2 * C₄) * n ^ (-(2 * C₄)) = 1 := by
          rw [← Real.rpow_add hn0, add_neg_cancel, Real.rpow_zero]
        have h3 := mul_rpow_neg_max_le_one hK hn
        have hn3 : 0 ≤ n ^ (-C₃) := Real.rpow_nonneg hn0.le _
        calc ϰ * (B ^ 2 * n ^ (2 * C₄) * Cf * (n ^ (-C₁) * n ^ (-(2 * C₄)) * n ^ (-C₃) * n ^ (-m)) * T)
            = (ϰ * n ^ (-C₁)) * (n ^ (2 * C₄) * n ^ (-(2 * C₄))) * (K * n ^ (-m)) * n ^ (-C₃) := by
              simp only [K]; ring
          _ ≤ 1 * 1 * 1 * n ^ (-C₃) := by
              rw [h2]
              have : 0 ≤ ϰ * n ^ (-C₁) := mul_nonneg hϰ0 (Real.rpow_nonneg hn0.le _)
              have : 0 ≤ K * n ^ (-m) := mul_nonneg hK (Real.rpow_nonneg hn0.le _)
              gcongr
          _ = n ^ (-C₃) := by ring


/-- `(1 + log(1+x))^k ≤ (1+1/ε)^k (1+x)^{kε}` for `x ≥ 0`, `ε > 0`. -/
lemma one_add_log_pow_le {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) (k : ℕ) :
    (1 + Real.log (1 + x)) ^ k ≤ (1 + 1 / ε) ^ k * (1 + x) ^ ((k : ℝ) * ε) := by
  have hp : 0 < 1 + x := by linarith
  have hX : 1 ≤ (1 + x) ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hl0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hl : Real.log (1 + x) ≤ (1 + x) ^ ε / ε := Real.log_le_rpow_div hp.le hε
  have h1 : 1 + Real.log (1 + x) ≤ (1 + 1 / ε) * (1 + x) ^ ε := by
    have e : (1 + 1 / ε) * (1 + x) ^ ε = (1 + x) ^ ε + (1 + x) ^ ε / ε := by ring
    rw [e]; linarith
  calc (1 + Real.log (1 + x)) ^ k ≤ ((1 + 1 / ε) * (1 + x) ^ ε) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    _ = (1 + 1 / ε) ^ k * (1 + x) ^ ((k : ℝ) * ε) := by
        rw [mul_pow, ← Real.rpow_natCast ((1 + x) ^ ε), ← Real.rpow_mul hp.le, mul_comm ε]

/-- The truncation exponent used in `tr_sigma_log`. -/
noncomputable def trLogC2 (β B Cf C₁ : ℝ) (k : ℕ) : ℝ :=
  truncC2 C₁ 0 0 ((2 * β - Module.finrank ℝ E) / 2)
    ((B * (1 + 1 / (((2 * β - Module.finrank ℝ E) / 4) / (k + 1))) ^ k) ^ 2 * Cf *
      tailConst μ ((2 * β - Module.finrank ℝ E) / 2))

/-- The constant of `tr_sigma_log`. -/
noncomputable def trLogConst (β B Cf C₁ : ℝ) (k : ℕ) : ℝ :=
  B ^ 2 * ((1 + Real.log 2) / Real.log 2 + trLogC2 μ β B Cf C₁ k) ^ (2 * k) + (1 / Real.log 2) ^ (2 * k)

/-- **`lem:tr-sigma`(b), last claim**: let `f₀ ≤ C_f(1+|ω|)^{-2β}` (`2β > d`), `|g| ≤ B(1+log(1+|ω|))^k`,
`0 ≤ ϰ ≤ n^{C₁}`, `n ≥ 2`. For every `w = (w₁, 0) ∈ V` of norm `≤ 1` (`a = |w₁|²`, `∫ a f₀ ≤ 1`, `a ≤ ϰ`):
`‖(g ⊕ 0)w‖² = ∫ g² a f₀ ≤ C (log n)^{2k}`, `C = trLogConst μ β B C_f C₁ k` independent of `n`, `ϰ`, `w`.
So `σ(g ⊕ 0) ≤ C^{1/2} (log n)^k`. -/
theorem tr_sigma_log {β B Cf C₁ n ϰ : ℝ} (k : ℕ) (hβ : (Module.finrank ℝ E : ℝ) < 2 * β) (hB : 0 ≤ B)
    (hCf : 0 ≤ Cf) (hC₁ : 0 ≤ C₁) (hn : 2 ≤ n) (hϰ0 : 0 ≤ ϰ) (hϰ : ϰ ≤ n ^ C₁) (f₀ g : E → ℝ)
    (hf0m : Measurable f₀) (hgm : Measurable g) (hf0 : ∀ x, 0 ≤ f₀ x)
    (hf : ∀ x, f₀ x ≤ Cf * (1 + ‖x‖) ^ (-(2 * β))) (hg : ∀ x, |g x| ≤ B * (1 + Real.log (1 + ‖x‖)) ^ k)
    (a : E → ℝ≥0∞) (ha : Measurable a) (haϰ : ∀ x, a x ≤ ENNReal.ofReal ϰ)
    (hw : ∫⁻ x, a x ∂(μ.withDensity fun x => ENNReal.ofReal (f₀ x)) ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 2) * a x ∂(μ.withDensity fun x => ENNReal.ofReal (f₀ x)) ≤
      ENNReal.ofReal (trLogConst μ β B Cf C₁ k * Real.log n ^ (2 * k)) := by
  set d := (Module.finrank ℝ E : ℝ)
  have hn0 : 0 < n := by linarith
  set δ := (2 * β - d) / 2
  set κ := (2 * β - d) / 4
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hκ : 0 < κ := by simp only [κ]; linarith
  set ε := κ / (k + 1)
  have hε : 0 < ε := by positivity
  set Bg := B * (1 + 1 / ε) ^ k
  have hBg : 0 ≤ Bg := by positivity
  set ν := μ.withDensity fun x => ENNReal.ofReal (f₀ x)
  set C₂ := trLogC2 μ β B Cf C₁ k
  have hC₂ : C₂ = truncC2 C₁ 0 0 δ (Bg ^ 2 * Cf * tailConst μ δ) := rfl
  have hC₂0 : 0 ≤ C₂ := by
    rw [hC₂]; unfold truncC2
    have : 0 ≤ max 0 (Real.log (Bg ^ 2 * Cf * tailConst μ δ) / Real.log 2) := le_max_left _ _
    positivity
  set A := n ^ C₂
  have hA1 : 1 ≤ A := Real.one_le_rpow (by linarith) hC₂0
  -- `g` grows at most like `(1+|ω|)^κ`
  have hgκ : ∀ x, |g x| ≤ Bg * n ^ (0 : ℝ) * (1 + ‖x‖) ^ κ := by
    intro x
    rw [Real.rpow_zero, mul_one]
    have hp : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    calc |g x| ≤ B * (1 + Real.log (1 + ‖x‖)) ^ k := hg x
      _ ≤ B * ((1 + 1 / ε) ^ k * (1 + ‖x‖) ^ ((k : ℝ) * ε)) := by
          gcongr; exact one_add_log_pow_le (norm_nonneg x) hε k
      _ ≤ B * ((1 + 1 / ε) ^ k * (1 + ‖x‖) ^ κ) := by
          gcongr
          simp only [ε]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      _ = Bg * (1 + ‖x‖) ^ κ := by ring
  have hκβ : 2 * κ + d + δ ≤ 2 * β := by simp only [κ, δ]; linarith
  have htr := tr_sigma_truncation μ hδ hκβ hBg hCf hC₁ le_rfl le_rfl hn hϰ0 hϰ f₀ g hf0 hf hgκ
  rw [← hC₂, Real.rpow_neg hn0.le, Real.rpow_zero, inv_one] at htr
  -- the restricted-norm split
  set S := closedBall (0 : E) A
  set M := ENNReal.ofReal (B ^ 2 * (1 + Real.log (1 + A)) ^ (2 * k))
  have hgS : ∀ x ∈ S, ENNReal.ofReal (g x ^ 2) ≤ M := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have hxA : ‖x‖ ≤ A := mem_closedBall_zero_iff.1 hx
    have hl : 1 + Real.log (1 + ‖x‖) ≤ 1 + Real.log (1 + A) := by
      gcongr
    have hl0 : 0 ≤ 1 + Real.log (1 + ‖x‖) := by
      have := Real.log_nonneg (by linarith [norm_nonneg x] : (1:ℝ) ≤ 1 + ‖x‖); linarith
    calc g x ^ 2 = |g x| ^ 2 := (sq_abs _).symm
      _ ≤ (B * (1 + Real.log (1 + ‖x‖)) ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
      _ = B ^ 2 * (1 + Real.log (1 + ‖x‖)) ^ (2 * k) := by ring
      _ ≤ B ^ 2 * (1 + Real.log (1 + A)) ^ (2 * k) := by gcongr
  have hrn := restricted_norm_le ν S measurableSet_closedBall (fun x => ENNReal.ofReal (g x ^ 2)) a
    (by fun_prop) ha M (ENNReal.ofReal ϰ) 0 0 hgS haϰ (by simpa using hw)
  simp only [zero_mul, add_zero] at hrn
  -- the tail through `ν = f₀ dμ`
  have hcompl : Sᶜ = {x : E | A < ‖x‖} := by
    ext x; simp [S, mem_closedBall_zero_iff]
  have htail : ∫⁻ x in Sᶜ, ENNReal.ofReal (g x ^ 2) ∂ν =
      ∫⁻ x in {x : E | A < ‖x‖}, ENNReal.ofReal (g x ^ 2 * f₀ x) ∂μ := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul μ (by fun_prop) (by fun_prop)
      measurableSet_closedBall.compl, hcompl]
    refine setLIntegral_congr_fun (measurableSet_lt measurable_const measurable_norm) fun x _ => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hf0 x), mul_comm]
  rw [htail] at hrn
  refine hrn.trans ?_
  -- final arithmetic
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn
  have hlogn0 : 0 < Real.log n := lt_of_lt_of_le hlog2 hlogn
  set c' := (1 + Real.log 2) / Real.log 2 + C₂
  have hM : 1 + Real.log (1 + A) ≤ c' * Real.log n := by
    have h1 : 1 + A ≤ 2 * A := by linarith
    have h2 : Real.log (1 + A) ≤ Real.log 2 + C₂ * Real.log n := by
      calc Real.log (1 + A) ≤ Real.log (2 * A) := Real.log_le_log (by linarith) h1
        _ = Real.log 2 + C₂ * Real.log n := by
            rw [Real.log_mul (by norm_num) (by linarith), Real.log_rpow hn0]
    have h3 : 1 + Real.log 2 ≤ (1 + Real.log 2) / Real.log 2 * Real.log n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      have : 0 ≤ 1 + Real.log 2 := by linarith
      nlinarith
    simp only [c']; nlinarith
  have hM0 : 0 ≤ 1 + Real.log (1 + A) := by
    have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + A); linarith
  have hone : (1 : ℝ) ≤ (1 / Real.log 2) ^ (2 * k) * Real.log n ^ (2 * k) := by
    rw [← mul_pow]
    apply one_le_pow₀
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2, one_mul]; exact hlogn
  calc M + ENNReal.ofReal ϰ * ∫⁻ x in {x : E | A < ‖x‖}, ENNReal.ofReal (g x ^ 2 * f₀ x) ∂μ
      ≤ M + ENNReal.ofReal 1 := by gcongr
    _ = ENNReal.ofReal (B ^ 2 * (1 + Real.log (1 + A)) ^ (2 * k) + 1) := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one]
    _ ≤ ENNReal.ofReal (trLogConst μ β B Cf C₁ k * Real.log n ^ (2 * k)) := by
        apply ENNReal.ofReal_le_ofReal
        unfold trLogConst
        have hp : (1 + Real.log (1 + A)) ^ (2 * k) ≤ (c' * Real.log n) ^ (2 * k) :=
          pow_le_pow_left₀ hM0 hM _
        rw [mul_pow] at hp
        have : B ^ 2 * (1 + Real.log (1 + A)) ^ (2 * k) ≤ B ^ 2 * (c' ^ (2 * k) * Real.log n ^ (2 * k)) := by
          gcongr
        nlinarith

end GaussianLean
