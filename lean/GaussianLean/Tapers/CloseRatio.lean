import GaussianLean.Tapers.CloseSplit
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `gd-lem:close`(a): the integrated low-frequency bound and the ratio form

* `setLIntegral_norm_rpow_ball(_eq)`, `setLIntegral_norm_rpow_ball_one_lt_top`: `∫_{|ω|<Ω}|ω|^e = Ω^{e+d} I(e)`,
  `I(e) < ∞` for `e > -d` (`ballRpowConst`).
* `close_low_integral_le`, `close_split_int`, `tail_shift_growth_le`: the three pieces of the split, with the
  low frequencies integrated (no relation between `β` and `m` needed) and the `𝓕g` tail against a growing weight.
* `close_three_terms`, `close_power`: the assembled split under the paper's `2β < 2m+2+d`.
* `close_ratio_power`, `close_ratio_log`, `close_ratio_power_tv`: the ratio form
  `∫ W f |p_k - q_k|² ≤ ε² W(k) f(k)` (resp. `≤ log²(2+Ω) ε² f(k)`), with
  `ε² = C{(hK)^{2m+2} λ^{2m+2+d} K^{2d} + λ^{-2β}}`, `Ω = λK`, constants explicit.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

universe u

namespace GaussianLean.Taper

open MeasureTheory
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Scaling of `∫_{|ω|<Ω} |ω|^e`: it equals `Ω^{e+d} ∫_{|ω|<1} |ω|^e`. -/
theorem setLIntegral_norm_rpow_ball (e : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    ∫⁻ ω in {ω : V | ‖ω‖ < Ω}, ENNReal.ofReal (‖ω‖ ^ e) =
      ENNReal.ofReal (Ω ^ (e + Module.finrank ℝ V)) *
        ∫⁻ ω in {ω : V | ‖ω‖ < 1}, ENNReal.ofReal (‖ω‖ ^ e) := by
  set d := Module.finrank ℝ V
  set H : V → ℝ≥0∞ := Set.indicator {ω : V | ‖ω‖ < Ω} fun ω => ENNReal.ofReal (‖ω‖ ^ e)
  have hmeas : MeasurableSet {ω : V | ‖ω‖ < Ω} := measurableSet_lt measurable_norm measurable_const
  have hmeas1 : MeasurableSet {ω : V | ‖ω‖ < 1} := measurableSet_lt measurable_norm measurable_const
  let g : V ≃ᵐ V := (Homeomorph.smul (isUnit_iff_ne_zero.2 hΩ.ne').unit).toMeasurableEquiv
  have key := lintegral_map_equiv H g (μ := (volume : Measure V))
  have hg : ∀ x, g x = Ω • x := fun x => rfl
  have hmap : Measure.map g (volume : Measure V) = ENNReal.ofReal |(Ω ^ d)⁻¹| • volume := by
    have : (g : V → V) = fun x => Ω • x := funext hg
    rw [this]; exact Measure.map_addHaar_smul volume hΩ.ne'
  rw [hmap, lintegral_smul_measure] at key
  have hcomp : (fun x => H (g x)) = Set.indicator {ω : V | ‖ω‖ < 1}
      fun ω => ENNReal.ofReal (Ω ^ e) * ENNReal.ofReal (‖ω‖ ^ e) := by
    funext x
    simp only [H, hg, Set.indicator, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hΩ]
    by_cases hx : ‖x‖ < 1
    · have : Ω * ‖x‖ < Ω := by nlinarith
      simp only [this, hx, ↓reduceIte]
      rw [Real.mul_rpow hΩ.le (norm_nonneg _), ENNReal.ofReal_mul (by positivity)]
    · have : ¬ Ω * ‖x‖ < Ω := by push Not at hx ⊢; nlinarith
      simp only [this, hx, ↓reduceIte]
  rw [hcomp, lintegral_indicator hmeas1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator hmeas] at key
  have hpos : 0 < Ω ^ d := by positivity
  rw [abs_of_pos (inv_pos.2 hpos)] at key
  -- key : ofReal Ω^e * I₁ = ofReal (Ω^d)⁻¹ * I_Ω
  have hinv : ENNReal.ofReal (Ω ^ d) * ENNReal.ofReal (Ω ^ d)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]
  calc ∫⁻ ω in {ω : V | ‖ω‖ < Ω}, ENNReal.ofReal (‖ω‖ ^ e)
      = ENNReal.ofReal (Ω ^ d) * (ENNReal.ofReal (Ω ^ d)⁻¹ *
          ∫⁻ ω in {ω : V | ‖ω‖ < Ω}, ENNReal.ofReal (‖ω‖ ^ e)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = _ := by
        rw [smul_eq_mul] at key
        rw [key, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_add hΩ,
          Real.rpow_natCast, mul_comm (Ω ^ d)]

/-- `∫_{|ω|<1} |ω|^e < ∞` for `e > -d`, `d ≥ 1`. -/
theorem setLIntegral_norm_rpow_ball_one_lt_top (hd : 1 ≤ Module.finrank ℝ V) {e : ℝ}
    (he : -(Module.finrank ℝ V : ℝ) < e) :
    ∫⁻ ω in {ω : V | ‖ω‖ < 1}, ENNReal.ofReal (‖ω‖ ^ e) < ∞ := by
  have hb : {ω : V | ‖ω‖ < 1} = Metric.ball (0 : V) 1 := by ext; simp
  have hint : IntegrableOn (fun ω : V => ‖ω‖ ^ e) (Metric.ball (0 : V) 1) volume :=
    integrableOn_ball_of_norm_le_rpow (C := 1) (α := -e) hd (by linarith)
      (Filter.Eventually.of_forall fun x => by
        rw [neg_neg, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
      (measurable_norm.pow_const e).aestronglyMeasurable
  rw [hb]; exact hint.lintegral_lt_top

/-- **Low frequencies, integrated** (`gd-eq:low` and `∫_{|ω|<Ω}|ω|^{2m+2-2β}`): if `|P-Q| ≤ D min{1,(h|ω|)^{m+1}}`,
`0 ≤ W ≤ W_*` on `|ω| < Ω`, `0 ≤ f ≤ C_f (1+|ω|)^{-2β}`, `β ≥ 0`, then
`∫_{|ω|<Ω} W f |P-Q|² ≤ W_* C_f D² h^{2m+2} ∫_{|ω|<Ω} |ω|^{2m+2-2β}` (no condition relating `β` and `m`). -/
theorem close_low_integral_le {P Q : V → ℂ} {W f : V → ℝ} {D h Cf β Ω Wst : ℝ} {m : ℕ} (hD : 0 ≤ D)
    (hh : 0 ≤ h) (hβ : 0 ≤ β) (hpt : ∀ ω, ‖P ω - Q ω‖ ≤ D * min 1 ((h * ‖ω‖) ^ (m + 1)))
    (hW0 : ∀ ω, 0 ≤ W ω) (hW1 : ∀ ω, ‖ω‖ < Ω → W ω ≤ Wst) (hf0 : ∀ ω, 0 ≤ f ω)
    (hf : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) :
    ∫⁻ ω in {ω : V | ‖ω‖ < Ω}, ENNReal.ofReal (W ω * f ω) * ‖P ω - Q ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (Wst * Cf * D ^ 2 * h ^ (2 * m + 2)) *
        ∫⁻ ω in {ω : V | ‖ω‖ < Ω}, ENNReal.ofReal (‖ω‖ ^ (2 * (m : ℝ) + 2 - 2 * β)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_lt measurable_norm measurable_const) fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω
  set r := ‖ω‖
  have hr : 0 ≤ r := norm_nonneg _
  have hCf : 0 ≤ Cf := by
    have h2 : 0 < (1 + r) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by linarith) _
    by_contra hc; nlinarith [(hf0 ω).trans (hf ω)]
  have hWst : 0 ≤ Wst := (hW0 ω).trans (hW1 ω hω)
  have hd : ‖P ω - Q ω‖ ≤ D * (h * r) ^ (m + 1) :=
    (hpt ω).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hD)
  have hd2 : ‖P ω - Q ω‖ ^ 2 ≤ D ^ 2 * h ^ (2 * m + 2) * r ^ (2 * m + 2) := by
    calc ‖P ω - Q ω‖ ^ 2 ≤ (D * (h * r) ^ (m + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
      _ = _ := by ring
  have hkey : (1 + r) ^ (-(2 * β)) * r ^ (2 * m + 2) ≤ r ^ (2 * (m : ℝ) + 2 - 2 * β) := by
    rcases hr.eq_or_lt with h0 | hpos
    · rw [← h0]; simp [Real.rpow_nonneg]
    · have e1 : r ^ (2 * (m : ℝ) + 2 - 2 * β) = r ^ (-(2 * β)) * r ^ (2 * m + 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; push_cast; ring_nf
      rw [e1]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith))
        (by positivity)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (hW0 ω) (hf0 ω)),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hWf : W ω * f ω ≤ Wst * (Cf * (1 + r) ^ (-(2 * β))) :=
    mul_le_mul (hW1 ω hω) (hf ω) (hf0 ω) hWst
  calc W ω * f ω * ‖P ω - Q ω‖ ^ 2
      ≤ Wst * (Cf * (1 + r) ^ (-(2 * β))) * (D ^ 2 * h ^ (2 * m + 2) * r ^ (2 * m + 2)) :=
        mul_le_mul hWf hd2 (by positivity) (by positivity)
    _ = Wst * Cf * D ^ 2 * h ^ (2 * m + 2) * ((1 + r) ^ (-(2 * β)) * r ^ (2 * m + 2)) := by ring
    _ ≤ _ := by gcongr

/-- **Three-part split, low part kept as an integral**. -/
theorem close_split_int {P Q : V → ℂ} (hP : Measurable P) {W f : V → ℝ}
    (hW : Measurable W) (hf : Measurable f) (Ω : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (W ω * f ω) * ‖P ω - Q ω‖ₑ ^ 2 ≤
      (∫⁻ ω in {ω : V | ‖ω‖ < Ω}, ENNReal.ofReal (W ω * f ω) * ‖P ω - Q ω‖ₑ ^ 2) +
        (2 * ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (W ω * f ω) * ‖P ω‖ₑ ^ 2) +
        2 * ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (W ω * f ω) * ‖Q ω‖ₑ ^ 2 := by
  set S : Set V := {ω | Ω ≤ ‖ω‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hSc : Sᶜ = {ω : V | ‖ω‖ < Ω} := by ext ω; simp [S]
  rw [← lintegral_add_compl _ hS, hSc]
  have hhigh : ∫⁻ ω in S, ENNReal.ofReal (W ω * f ω) * ‖P ω - Q ω‖ₑ ^ 2 ≤
      2 * (∫⁻ ω in S, ENNReal.ofReal (W ω * f ω) * ‖P ω‖ₑ ^ 2) +
        2 * ∫⁻ ω in S, ENNReal.ofReal (W ω * f ω) * ‖Q ω‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
      ← lintegral_add_left (by fun_prop)]
    refine lintegral_mono fun ω => ?_
    calc ENNReal.ofReal (W ω * f ω) * ‖P ω - Q ω‖ₑ ^ 2
        ≤ ENNReal.ofReal (W ω * f ω) * (2 * ‖P ω‖ₑ ^ 2 + 2 * ‖Q ω‖ₑ ^ 2) := by
          gcongr; exact enorm_sub_sq_le _ _
      _ = _ := by ring
  calc _ ≤ (2 * (∫⁻ ω in S, ENNReal.ofReal (W ω * f ω) * ‖P ω‖ₑ ^ 2) +
        2 * ∫⁻ ω in S, ENNReal.ofReal (W ω * f ω) * ‖Q ω‖ₑ ^ 2) +
          (∫⁻ ω in {ω : V | ‖ω‖ < Ω}, ENNReal.ofReal (W ω * f ω) * ‖P ω - Q ω‖ₑ ^ 2) :=
        add_le_add hhigh le_rfl
    _ = _ := by ring

/-- **The `𝓕g` tail against a growing weight**: `|G(ζ)| ≤ C_G (1+|ζ|)^{-N}`, `0 ≤ s ≤ N`, `|k| ≤ Ω/2`,
`0 ≤ W f ≤ C (1+|ω|)^s`: `∫_{|ω|≥Ω} W f |G(ω-k)|² ≤ C C_G² 4^N (1+Ω)^{s-N} ∫ (1+|ω|)^{-N}`. -/
theorem tail_shift_growth_le {G : V → ℂ} {CG N s : ℝ} (hs : 0 ≤ s) (hsN : s ≤ N)
    (hG : ∀ ζ, ‖G ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-N)) {k : V} {Ω : ℝ} (hk : ‖k‖ ≤ Ω / 2) {W f : V → ℝ} {C : ℝ}
    (hWf0 : ∀ ω, 0 ≤ W ω * f ω) (hWf : ∀ ω, W ω * f ω ≤ C * (1 + ‖ω‖) ^ s) :
    ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (W ω * f ω) * ‖G (ω - k)‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * (1 + Ω) ^ (s - N)) *
        ∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-N)) := by
  have hN : 0 ≤ N := hs.trans hsN
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_le_lintegral {ω : V | Ω ≤ ‖ω‖} _).trans' ?_
  refine setLIntegral_mono' (measurableSet_le measurable_const measurable_norm) fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω
  set r := ‖ω‖
  have hr : 0 ≤ r := norm_nonneg _
  have h1r : 0 < 1 + r := by linarith
  have hΩ0 : 0 ≤ Ω := by linarith [norm_nonneg k]
  have hlow : (1 + r) / 2 ≤ 1 + ‖ω - k‖ := by
    have := norm_sub_norm_le ω k; linarith
  have hpow : (1 + ‖ω - k‖) ^ (-N) ≤ (2 : ℝ) ^ N * (1 + r) ^ (-N) := by
    calc (1 + ‖ω - k‖) ^ (-N) ≤ ((1 + r) / 2) ^ (-N) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
      _ = (2 : ℝ) ^ N * (1 + r) ^ (-N) := by
          rw [Real.div_rpow h1r.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp
  have hCG : 0 ≤ CG := by
    have h2 : 0 < (1 + ‖(0 : V)‖) ^ (-N) := Real.rpow_pos_of_pos (by positivity) _
    by_contra hc; nlinarith [hG 0, norm_nonneg (G 0)]
  have hC : 0 ≤ C := by
    have h2 : 0 < (1 + r) ^ s := Real.rpow_pos_of_pos h1r _
    by_contra hc; nlinarith [hWf0 ω, hWf ω]
  have hGk : ‖G (ω - k)‖ ≤ CG * (2 : ℝ) ^ N * (1 + r) ^ (-N) :=
    (hG _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hCG)
  have hΩr : (1 + r) ^ (s - N) ≤ (1 + Ω) ^ (s - N) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hWf0 ω),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : ‖G (ω - k)‖ ^ 2 ≤ (CG * (2 : ℝ) ^ N * (1 + r) ^ (-N)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hGk 2
  have hsplit : (1 + r) ^ s * ((1 + r) ^ (-N)) ^ 2 = (1 + r) ^ (s - N) * (1 + r) ^ (-N) := by
    rw [sq, ← Real.rpow_add h1r, ← Real.rpow_add h1r, ← Real.rpow_add h1r]; ring_nf
  calc W ω * f ω * ‖G (ω - k)‖ ^ 2 ≤ C * (1 + r) ^ s * (CG * (2 : ℝ) ^ N * (1 + r) ^ (-N)) ^ 2 :=
        mul_le_mul (hWf ω) hsq (sq_nonneg _) ((hWf0 ω).trans (hWf ω))
    _ = C * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * ((1 + r) ^ s * ((1 + r) ^ (-N)) ^ 2) := by ring
    _ = C * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * (1 + r) ^ (s - N) * (1 + r) ^ (-N) := by rw [hsplit]; ring
    _ ≤ C * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * (1 + Ω) ^ (s - N) * (1 + r) ^ (-N) := by
        gcongr

/-- `I(e) = ∫_{|ω|<1} |ω|^e` (finite for `e > -d`, `d ≥ 1`). -/
def ballRpowConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (e : ℝ) : ℝ :=
  (∫⁻ ω in {ω : V | ‖ω‖ < 1}, ENNReal.ofReal (‖ω‖ ^ e)).toReal

theorem ballRpowConst_nonneg (e : ℝ) : 0 ≤ ballRpowConst V e := ENNReal.toReal_nonneg

theorem setLIntegral_norm_rpow_ball_eq (hd : 1 ≤ Module.finrank ℝ V) {e : ℝ}
    (he : -(Module.finrank ℝ V : ℝ) < e) {Ω : ℝ} (hΩ : 0 < Ω) :
    ∫⁻ ω in {ω : V | ‖ω‖ < Ω}, ENNReal.ofReal (‖ω‖ ^ e) =
      ENNReal.ofReal (Ω ^ (e + Module.finrank ℝ V) * ballRpowConst V e) := by
  rw [setLIntegral_norm_rpow_ball e hΩ, ENNReal.ofReal_mul (by positivity), ballRpowConst,
    ENNReal.ofReal_toReal (setLIntegral_norm_rpow_ball_one_lt_top hd he).ne]

/-- **`gd-lem:close`(a), the three contributions, with the paper's condition `2β < 2m+2+d`**: for any weight
`0 ≤ W ≤ W_*` on `|ω| < Ω` (`W_* = 1` for power weights, `W_* = log²(2+Ω)` for the logarithmic weight),
`∫ W f |𝓜g - 𝓕g|² ≤ W_* C_f (C_L‖g‖₁)² I h^{2m+2} Ω^{2m+2+d-2β} + 2∫_{|ω|≥Ω} W f |𝓜g|² + 2∫_{|ω|≥Ω} W f |𝓕g|²`,
`I = ∫_{|ω|<1}|ω|^{2m+2-2β}`. -/
theorem close_three_terms {ι : Type*} [Fintype ι] {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V}
    {h CW κ : ℝ} {m : ℕ} (hW : IsLPRWeights t u K₁ h CW κ m) {g : V → ℂ} (hg : Integrable g)
    (hgs : ∀ x, x ∉ K₁ → g x = 0) (hd : 1 ≤ Module.finrank ℝ V)
    {Ω β Cf Wst : ℝ} (hΩ : 0 < Ω) (hβ : 0 ≤ β)
    (hβm : 2 * β < 2 * (m : ℝ) + 2 + Module.finrank ℝ V)
    {f W : V → ℝ} (hfm : Measurable f) (hWm : Measurable W) (hf0 : ∀ ω, 0 ≤ f ω)
    (hf : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) (hW0 : ∀ ω, 0 ≤ W ω)
    (hW1 : ∀ ω, ‖ω‖ < Ω → W ω ≤ Wst) :
    ∫⁻ ω, ENNReal.ofReal (W ω * f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
      ENNReal.ofReal (Wst * Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, ‖g x‖) ^ 2 *
          h ^ (2 * m + 2) * (Ω ^ (2 * (m : ℝ) + 2 + Module.finrank ℝ V - 2 * β) *
            ballRpowConst V (2 * (m : ℝ) + 2 - 2 * β))) +
        (2 * ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (W ω * f ω) * ‖lprM t u g ω‖ₑ ^ 2) +
        2 * ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (W ω * f ω) * ‖angFT g ω‖ₑ ^ 2 := by
  have hD : 0 ≤ max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, ‖g x‖ :=
    mul_nonneg ((by linarith [hW.CW_nonneg] : (0 : ℝ) ≤ CW + 1).trans (le_max_left _ _))
      (integral_nonneg fun _ => norm_nonneg _)
  refine (close_split_int (continuous_lprM t u g).measurable hWm hfm Ω).trans
    (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  refine (close_low_integral_le hD hW.h_nonneg hβ (gd_eq_low hW hg hgs) hW0 hW1 hf0 hf).trans ?_
  have hCf : 0 ≤ Cf := by
    have h2 : 0 < (1 + ‖(0 : V)‖) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
    by_contra hc; nlinarith [hf 0, hf0 0]
  have hWst : 0 ≤ Wst := (hW0 0).trans (hW1 0 (by simpa using hΩ))
  have hh := hW.h_nonneg
  rw [setLIntegral_norm_rpow_ball_eq hd (by linarith) hΩ, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq; congr 2; ring_nf

/-- **`gd-lem:close`(a), power weights, for any `g`**, under the paper's condition `2β < 2m+2+d`
(`W = (1+|ω|)^{-2γ}`, `γ ≥ 0`, `f ≤ C_f(1+|ω|)^{-2β}`, `d < 2β`, `0 < Ω ≤ 1/h`, `d ≥ 1`):
`∫ W f |𝓜g - 𝓕g|² ≤ C_f (C_L‖g‖₁)² h^{2m+2} Ω^{2m+2+d-2β} I + 2·3^d S C_f (1+Ω)^{-2γ} Ω^{-2β} C₀C_W‖g‖₂²
 + 2 ∫_{|ω|≥Ω} W f |𝓕g|²`, `I = ∫_{|ω|<1}|ω|^{2m+2-2β}`. -/
theorem close_power : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ)
    (K₁ : Set V) (h CW κ : ℝ) (m : ℕ), IsLPRWeights t u K₁ h CW κ m →
    ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) → 1 ≤ Module.finrank ℝ V →
    ∀ {Ω β Cf γ : ℝ}, 0 < Ω → Ω * h ≤ 1 → 0 ≤ γ → (Module.finrank ℝ V : ℝ) < 2 * β →
    2 * β < 2 * (m : ℝ) + 2 + Module.finrank ℝ V →
    ∀ {f : V → ℝ}, Measurable f → (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
        ENNReal.ofReal (1 * Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, ‖g x‖) ^ 2 *
          h ^ (2 * m + 2) * (Ω ^ (2 * (m : ℝ) + 2 + Module.finrank ℝ V - 2 * β) *
            ballRpowConst V (2 * (m : ℝ) + 2 - 2 * β))) +
          2 * ENNReal.ofReal (3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β *
            ((1 + Ω) ^ (-(2 * γ)) * Cf) * Ω ^ (-(2 * β)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2)) +
          2 * ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) *
            ‖angFT g ω‖ₑ ^ 2 := by
  obtain ⟨C₀, hC₀, hhigh⟩ := gd_lem_high_b_i.{u} (V := V)
  refine ⟨C₀, hC₀, fun t u K₁ h CW κ m hW g hg2 hg hgs hd Ω β Cf γ hΩ hΩh hγ hβ hβm f hfm hf0 hf => ?_⟩
  have hCf : 0 ≤ Cf := by
    have h2 : 0 < (1 + ‖(0 : V)‖) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
    by_contra hc; nlinarith [hf 0, hf0 0]
  refine (close_three_terms (Wst := 1) hW hg hgs hd hΩ (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
    Module.finrank ℝ V)]) hβm hfm (by fun_prop) hf0 hf (fun ω => by positivity)
    (fun ω _ => Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith))).trans ?_
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hhigh t u K₁ h CW κ m hW g hg2 hgs hΩ hΩh hCf hγ hβ hf0 hf) zero_le)) le_rfl

/-- `K^{-2β} ≤ (2^{2β}/c_f) f(k)` when `f(k) ≥ c_f (1+|k|)^{-2β}`, `|k| ≤ K`, `K ≥ 1`. -/
theorem rpow_neg_le_of_lower {K β cf fk r : ℝ} (hK : 1 ≤ K) (hβ : 0 ≤ β) (hcf : 0 < cf) (hr : 0 ≤ r)
    (hrK : r ≤ K) (hfk : cf * (1 + r) ^ (-(2 * β)) ≤ fk) :
    K ^ (-(2 * β)) ≤ (2 : ℝ) ^ (2 * β) / cf * fk := by
  have hK0 : 0 < K := by linarith
  have h1 : (2 * K) ^ (-(2 * β)) ≤ (1 + r) ^ (-(2 * β)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) hK0.le] at h1
  have h2 : (2 : ℝ) ^ (2 * β) * (2 : ℝ) ^ (-(2 * β)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have h3 : 0 < (2 : ℝ) ^ (2 * β) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hcf]
  calc K ^ (-(2 * β)) * cf = (2 : ℝ) ^ (2 * β) * (cf * ((2 : ℝ) ^ (-(2 * β)) * K ^ (-(2 * β)))) := by
        linear_combination (-(K ^ (-(2 * β)) * cf)) * h2
    _ ≤ (2 : ℝ) ^ (2 * β) * (cf * (1 + r) ^ (-(2 * β))) := by gcongr
    _ ≤ (2 : ℝ) ^ (2 * β) * fk := by gcongr

/-- `K^{-d} ≤ 2^d (1+|k|)^{-2γ}` for `0 ≤ 2γ ≤ d`, `|k| ≤ K`, `K ≥ 1`. -/
theorem rpow_neg_dim_le {K γ D r : ℝ} (hK : 1 ≤ K) (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ D) (hr : 0 ≤ r)
    (hrK : r ≤ K) : K ^ (-D) ≤ (2 : ℝ) ^ D * (1 + r) ^ (-(2 * γ)) := by
  have hK0 : 0 < K := by linarith
  have h1 : (2 * K) ^ (-(2 * γ)) ≤ (1 + r) ^ (-(2 * γ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have h0 : (2 * K) ^ (-D) ≤ (2 * K) ^ (-(2 * γ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) hK0.le] at h0
  have h2 : (2 : ℝ) ^ D * (2 : ℝ) ^ (-D) = 1 := by rw [← Real.rpow_add (by norm_num)]; simp
  calc K ^ (-D) = (2 : ℝ) ^ D * ((2 : ℝ) ^ (-D) * K ^ (-D)) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ (2 : ℝ) ^ D * (1 + r) ^ (-(2 * γ)) := by gcongr; exact h0.trans h1

/-- Exponent count for the low frequencies: with `Ω = λK`,
`h^{2m+2} Ω^{2m+2+d-2β} ≤ (hK)^{2m+2} λ^{2m+2+d} K^{2d} K^{-(d+2β)}`. -/
theorem close_low_exponent {h K lam β D : ℝ} (m : ℕ) (hh : 0 ≤ h) (hK : 1 ≤ K) (hlam : 1 ≤ lam)
    (hβ : 0 ≤ β) :
    h ^ (2 * m + 2) * (lam * K) ^ (2 * (m : ℝ) + 2 + D - 2 * β) ≤
      (h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + D) * K ^ (2 * D) * K ^ (-(D + 2 * β)) := by
  have hK0 : 0 < K := by linarith
  have hl0 : 0 < lam := by linarith
  rw [Real.mul_rpow hl0.le hK0.le]
  have hKe : K ^ (2 * (m : ℝ) + 2 + D - 2 * β) = K ^ (2 * m + 2) * K ^ (2 * D) * K ^ (-(D + 2 * β)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hK0, ← Real.rpow_add hK0]; push_cast; ring_nf
  have hle : lam ^ (2 * (m : ℝ) + 2 + D - 2 * β) ≤ lam ^ (2 * (m : ℝ) + 2 + D) :=
    Real.rpow_le_rpow_of_exponent_le hlam (by linarith)
  rw [hKe, mul_pow]
  calc h ^ (2 * m + 2) * (lam ^ (2 * (m : ℝ) + 2 + D - 2 * β) *
        (K ^ (2 * m + 2) * K ^ (2 * D) * K ^ (-(D + 2 * β))))
      ≤ h ^ (2 * m + 2) * (lam ^ (2 * (m : ℝ) + 2 + D) *
        (K ^ (2 * m + 2) * K ^ (2 * D) * K ^ (-(D + 2 * β)))) := by gcongr
    _ = _ := by ring

/-- `J(N) = ∫ (1+|ω|)^{-N}` (finite for `N > d`). -/
def decayConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (N : ℝ) : ℝ :=
  (∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-N))).toReal

theorem decayConst_nonneg (N : ℝ) : 0 ≤ decayConst V N := ENNReal.toReal_nonneg

theorem lintegral_one_add_norm_eq {N : ℝ} (hN : (Module.finrank ℝ V : ℝ) < N) :
    ∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-N)) = ENNReal.ofReal (decayConst V N) := by
  rw [decayConst, ENNReal.ofReal_toReal (lintegral_one_add_norm_lt_top hN).ne]

/-- **`gd-lem:close`(a), ratio form, power weights** (`W = (1+|ω|)^{-2γ}`, `0 ≤ γ ≤ d/2`). Setting of the paper:
`c_f(1+|ω|)^{-2β} ≤ f ≤ C_f(1+|ω|)^{-2β}`, `d < 2β < 2m+2+d`, `K ≥ 1`, `λ ≥ 2`, `Ω = λK ≤ 1/h`, `|k| ≤ K`, and
`𝓕g = G(· - k)` with `|G(ζ)| ≤ C_G(1+|ζ|)^{-N}`, `N ≥ d+2β` (for `g_k = χe^{-i⟨k,·⟩}`, `G = χ̌`, and `‖g_k‖₁, ‖g_k‖₂`
do not depend on `k`). Then `∫ W f |𝓜g - 𝓕g|² ≤ ε² W(k) f(k)` with
`ε² = (2^{d+2β}/c_f) {A₁ (hK)^{2m+2} λ^{2m+2+d} K^{2d} + (A₂ + A₃) λ^{-2β}}`,
`A₁ = C_f (C_L‖g‖₁)² I`, `A₂ = 2·3^d S C_f C₀ C_W ‖g‖₂²`, `A₃ = 2 C_f C_G² 4^N J(N)`. -/
theorem close_ratio_power : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ)
    (K₁ : Set V) (h CW κ : ℝ) (m : ℕ), IsLPRWeights t u K₁ h CW κ m →
    ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) → Measurable (angFT g) →
    1 ≤ Module.finrank ℝ V →
    ∀ {K lam β Cf cf γ CG N : ℝ} {k : V} {G : V → ℂ}, 1 ≤ K → 2 ≤ lam → lam * K * h ≤ 1 → 0 ≤ γ →
    2 * γ ≤ Module.finrank ℝ V → (Module.finrank ℝ V : ℝ) < 2 * β →
    2 * β < 2 * (m : ℝ) + 2 + Module.finrank ℝ V → Module.finrank ℝ V + 2 * β ≤ N → 0 < cf → ‖k‖ ≤ K →
    (∀ ω, angFT g ω = G (ω - k)) → (∀ ζ, ‖G ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-N)) →
    ∀ {f : V → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) →
    (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + 2 * β) / cf *
          ((Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, ‖g x‖) ^ 2 *
              ballRpowConst V (2 * (m : ℝ) + 2 - 2 * β)) *
            ((h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + Module.finrank ℝ V) *
              K ^ (2 * (Module.finrank ℝ V : ℝ))) +
           (2 * 3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β * Cf * (C₀ * CW * ∫ x, ‖g x‖ ^ 2) +
              2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst V N) * lam ^ (-(2 * β))) *
          ((1 + ‖k‖) ^ (-(2 * γ)) * f k)) := by
  obtain ⟨C₀, hC₀, hhigh⟩ := gd_lem_high_b_i.{u} (V := V)
  refine ⟨C₀, hC₀, fun t u K₁ h CW κ m hW g hg2 hg hgs hQ hd K lam β Cf cf γ CG N k G hK hlam hΩh hγ hγd
    hβ hβm hN hcf hk hG hGb f hfm hflo hf => ?_⟩
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  set Ω := lam * K with hΩdef
  have hd0 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hβ0 : 0 ≤ β := by linarith
  have hK0 : 0 < K := by linarith
  have hΩ : 0 < Ω := by positivity
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (by positivity : 0 ≤ cf * (1 + ‖ω‖) ^ (-(2 * β))).trans (hflo ω)
  have hCf : 0 ≤ Cf := by
    have h2 : 0 < (1 + ‖(0 : V)‖) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
    by_contra hc; nlinarith [hf 0, hf0 0]
  have hh := hW.h_nonneg
  have hW1 : ∀ ω : V, (1 + ‖ω‖) ^ (-(2 * γ)) ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)
  have hfC : ∀ ω, f ω ≤ Cf := fun ω => (hf ω).trans
    (mul_le_of_le_one_right hCf (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)))
  -- the three contributions
  have hmain := close_three_terms (Wst := 1) (Ω := Ω) hW hg hgs hd hΩ hβ0 hβm hfm (by fun_prop) hf0 hf
    (fun ω => by positivity) (fun ω _ => hW1 ω)
  have hP := hhigh t u K₁ h CW κ m hW g hg2 hgs hΩ (by rw [hΩdef]; linarith) hCf hγ hβ hf0 hf
  have hk2 : ‖k‖ ≤ Ω / 2 := by rw [hΩdef]; nlinarith
  have hQt := tail_shift_le (by linarith : 0 ≤ N) hGb hk2 (W := fun ω => (1 + ‖ω‖) ^ (-(2 * γ)))
    (fun ω => by positivity) hW1 hf0 hfC
  simp only [hG] at hmain ⊢
  rw [lintegral_one_add_norm_eq (by linarith)] at hQt
  refine hmain.trans ((add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hP zero_le))
    (mul_le_mul_of_nonneg_left hQt zero_le)).trans ?_)
  have hS := dyadicSum_nonneg (Module.finrank ℝ V) β
  have hI := ballRpowConst_nonneg (V := V) (2 * (m : ℝ) + 2 - 2 * β)
  have hJ := decayConst_nonneg (V := V) N
  have hCW := hW.CW_nonneg
  have hg1 : 0 ≤ ∫ x, ‖g x‖ := integral_nonneg fun _ => norm_nonneg _
  have hg2' : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hCL : 0 ≤ max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) :=
    (by linarith : (0 : ℝ) ≤ CW + 1).trans (le_max_left _ _)
  have hlam0 : 0 < lam := by linarith
  -- real inequalities
  set X := (1 + ‖k‖) ^ (-(2 * γ)) * f k with hX
  set B := (2 : ℝ) ^ (d + 2 * β) / cf with hB
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (by positivity) (hf0 k)
  have hfk := rpow_neg_le_of_lower hK hβ0 hcf (norm_nonneg k) hk (hflo k)
  have hWk := rpow_neg_dim_le hK hγ hγd (norm_nonneg k) hk
  have hKX : K ^ (-(d + 2 * β)) ≤ B * X := by
    rw [neg_add, Real.rpow_add hK0, hB, hX, Real.rpow_add (by norm_num)]
    calc K ^ (-d) * K ^ (-(2 * β)) ≤ ((2 : ℝ) ^ d * (1 + ‖k‖) ^ (-(2 * γ))) *
          ((2 : ℝ) ^ (2 * β) / cf * f k) := mul_le_mul hWk hfk (by positivity) (by positivity)
      _ = _ := by ring
  have hlamβ : lam ^ (-(2 * β)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  set T := (h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * d) with hT
  have hT0 : 0 ≤ T := by positivity
  have e1 : h ^ (2 * m + 2) * Ω ^ (2 * (m : ℝ) + 2 + d - 2 * β) ≤ T * (B * X) :=
    (close_low_exponent (D := d) m hh hK (by linarith : (1 : ℝ) ≤ lam) hβ0).trans
      (by rw [hT]; exact mul_le_mul_of_nonneg_left hKX hT0)
  have hΩk : (1 + Ω) ^ (-(2 * γ)) ≤ (1 + ‖k‖) ^ (-(2 * γ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [hΩdef]; nlinarith) (by linarith)
  have hKB : K ^ (-(2 * β)) ≤ B * f k := hfk.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hcf.le)
    (hf0 k))
  have e2 : (1 + Ω) ^ (-(2 * γ)) * Ω ^ (-(2 * β)) ≤ lam ^ (-(2 * β)) * (B * X) := by
    rw [hΩdef, Real.mul_rpow hlam0.le hK0.le, hX]
    calc (1 + lam * K) ^ (-(2 * γ)) * (lam ^ (-(2 * β)) * K ^ (-(2 * β)))
        = lam ^ (-(2 * β)) * ((1 + lam * K) ^ (-(2 * γ)) * K ^ (-(2 * β))) := by ring
      _ ≤ lam ^ (-(2 * β)) * ((1 + ‖k‖) ^ (-(2 * γ)) * (B * f k)) := by gcongr
      _ = _ := by ring
  have e3 : (1 + Ω) ^ (-N) ≤ lam ^ (-(2 * β)) * (B * X) := by
    calc (1 + Ω) ^ (-N) ≤ Ω ^ (-N) := Real.rpow_le_rpow_of_nonpos hΩ (by linarith) (by linarith)
      _ = lam ^ (-N) * K ^ (-N) := by rw [hΩdef, Real.mul_rpow hlam0.le hK0.le]
      _ ≤ lam ^ (-(2 * β)) * K ^ (-(d + 2 * β)) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
            (Real.rpow_le_rpow_of_exponent_le hK (by linarith)) (by positivity) (by positivity)
      _ ≤ _ := by gcongr
  have hc : 0 ≤ Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * (1 + Ω) ^ (-N) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCf (sq_nonneg _)) (sq_nonneg _)) (Real.rpow_nonneg (by linarith) _)
  have hb : 0 ≤ 3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β * ((1 + Ω) ^ (-(2 * γ)) * Cf) *
      Ω ^ (-(2 * β)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2) := by
    have : (0 : ℝ) ≤ 3 ^ Module.finrank ℝ V := by positivity
    apply_rules [mul_nonneg, Real.rpow_nonneg, add_nonneg, zero_le_one, hΩ.le, hlam0.le, hK0.le]
  have ha : 0 ≤ 1 * Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, ‖g x‖) ^ 2 *
      h ^ (2 * m + 2) * (Ω ^ (2 * (m : ℝ) + 2 + d - 2 * β) * ballRpowConst V (2 * (m : ℝ) + 2 - 2 * β)) := by
    apply_rules [mul_nonneg, pow_nonneg, Real.rpow_nonneg, sq_nonneg, zero_le_one, hΩ.le, hlam0.le, hK0.le]
  have h2b := mul_nonneg (zero_le_two (α := ℝ)) hb
  have h2c := mul_nonneg (zero_le_two (α := ℝ)) (mul_nonneg hc hJ)
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add ha h2b,
    ← ENNReal.ofReal_add (add_nonneg ha h2b) h2c]
  refine ENNReal.ofReal_le_ofReal ?_
  have P1 : 0 ≤ Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, ‖g x‖) ^ 2 *
    ballRpowConst V (2 * (m : ℝ) + 2 - 2 * β) := mul_nonneg (mul_nonneg hCf (sq_nonneg _)) hI
  have P2 : 0 ≤ 2 * 3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β * Cf *
    (C₀ * CW * ∫ x, ‖g x‖ ^ 2) := by
    have : (0 : ℝ) ≤ 2 * 3 ^ Module.finrank ℝ V := by positivity
    apply_rules [mul_nonneg]
  have P3 : 0 ≤ 2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst V N := by
    have : (0 : ℝ) ≤ 2 * Cf := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg this (sq_nonneg _)) (sq_nonneg _)) hJ
  have i1 := mul_le_mul_of_nonneg_left e1 P1
  have i2 := mul_le_mul_of_nonneg_left e2 P2
  have i3 := mul_le_mul_of_nonneg_left e3 P3

  linarith [i1, i2, i3]

theorem one_le_log_two_add {Ω : ℝ} (hΩ : 2 ≤ Ω) : 1 ≤ Real.log (2 + Ω) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this; linarith

/-- **`gd-lem:close`(a), ratio form, logarithmic weight** `W = log²(2+|ω|)`: same setting as
`close_ratio_power`, with `N ≥ 2+2β`. Then `∫ W f |𝓜g - 𝓕g|² ≤ log²(2+Ω) ε² f(k)`,
`ε² = (2^{2β}/c_f) {A₁ (hK)^{2m+2} λ^{2m+2+d} K^{2d} + (4A₂ + A₃) λ^{-2β}}` (constants as in `close_ratio_power`). -/
theorem close_ratio_log : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ)
    (K₁ : Set V) (h CW κ : ℝ) (m : ℕ), IsLPRWeights t u K₁ h CW κ m →
    ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) → Measurable (angFT g) →
    1 ≤ Module.finrank ℝ V →
    ∀ {K lam β Cf cf CG N : ℝ} {k : V} {G : V → ℂ}, 1 ≤ K → 2 ≤ lam → lam * K * h ≤ 1 →
    (Module.finrank ℝ V : ℝ) < 2 * β →
    2 * β < 2 * (m : ℝ) + 2 + Module.finrank ℝ V → 2 + 2 * β ≤ N → 0 < cf → ‖k‖ ≤ K →
    (∀ ω, angFT g ω = G (ω - k)) → (∀ ζ, ‖G ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-N)) →
    ∀ {f : V → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) →
    (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∫⁻ ω, ENNReal.ofReal (Real.log (2 + ‖ω‖) ^ 2 * f ω) * ‖lprM t u g ω - angFT g ω‖ₑ ^ 2 ≤
        ENNReal.ofReal (Real.log (2 + lam * K) ^ 2 * ((2 : ℝ) ^ (2 * β) / cf *
          ((Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, ‖g x‖) ^ 2 *
              ballRpowConst V (2 * (m : ℝ) + 2 - 2 * β)) *
            ((h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + Module.finrank ℝ V) *
              K ^ (2 * (Module.finrank ℝ V : ℝ))) +
           (4 * (2 * 3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β * Cf *
              (C₀ * CW * ∫ x, ‖g x‖ ^ 2)) +
              2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst V N) * lam ^ (-(2 * β)))) * f k) := by
  obtain ⟨C₀, hC₀, hhigh⟩ := gd_lem_high_b_ii.{u} (V := V)
  refine ⟨C₀, hC₀, fun t u K₁ h CW κ m hW g hg2 hg hgs hQ hd K lam β Cf cf CG N k G hK hlam hΩh
    hβ hβm hN hcf hk hG hGb f hfm hflo hf => ?_⟩
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  set Ω := lam * K with hΩdef
  have hd0 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hβ0 : 0 ≤ β := by linarith
  have hK0 : 0 < K := by linarith
  have hlam0 : 0 < lam := by linarith
  have hΩ : 0 < Ω := by positivity
  have hΩ2 : 2 ≤ Ω := by rw [hΩdef]; nlinarith
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (by positivity : 0 ≤ cf * (1 + ‖ω‖) ^ (-(2 * β))).trans (hflo ω)
  have hCf : 0 ≤ Cf := by
    have h2 : 0 < (1 + ‖(0 : V)‖) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
    by_contra hc; nlinarith [hf 0, hf0 0]
  have hh := hW.h_nonneg
  have hfC : ∀ ω, f ω ≤ Cf := fun ω => (hf ω).trans
    (mul_le_of_le_one_right hCf (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)))
  have hlog0 : ∀ r : ℝ, 0 ≤ r → 0 ≤ Real.log (2 + r) := fun r hr => Real.log_nonneg (by linarith)
  have hWlo : ∀ ω : V, ‖ω‖ < Ω → Real.log (2 + ‖ω‖) ^ 2 ≤ Real.log (2 + Ω) ^ 2 := fun ω hω =>
    pow_le_pow_left₀ (hlog0 _ (norm_nonneg _))
      (Real.log_le_log (by positivity) (by linarith)) 2
  have hmain := close_three_terms (Wst := Real.log (2 + Ω) ^ 2) (Ω := Ω) hW hg hgs hd hΩ hβ0 hβm hfm
    (by fun_prop) hf0 hf (fun ω => by positivity) hWlo
  have hP := hhigh t u K₁ h CW κ m hW g hg2 hgs hΩ (by rw [hΩdef]; linarith) hCf hβ hf0 hf
  have hk2 : ‖k‖ ≤ Ω / 2 := by rw [hΩdef]; nlinarith
  have hQt := tail_shift_growth_le (s := 2) (by norm_num) (by linarith) hGb hk2
    (W := fun ω => Real.log (2 + ‖ω‖) ^ 2) (C := Cf) (fun ω => mul_nonneg (sq_nonneg _) (hf0 ω))
    (fun ω => by
      have h1 : Real.log (2 + ‖ω‖) ≤ 1 + ‖ω‖ := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + ‖ω‖); linarith
      have h2 : Real.log (2 + ‖ω‖) ^ 2 ≤ (1 + ‖ω‖) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; exact pow_le_pow_left₀ (hlog0 _ (norm_nonneg _)) h1 2
      calc Real.log (2 + ‖ω‖) ^ 2 * f ω ≤ (1 + ‖ω‖) ^ (2 : ℝ) * Cf :=
            mul_le_mul h2 (hfC ω) (hf0 ω) (by positivity)
        _ = Cf * (1 + ‖ω‖) ^ (2 : ℝ) := by ring)
  simp only [hG] at hmain ⊢
  rw [lintegral_one_add_norm_eq (by linarith)] at hQt
  refine hmain.trans ((add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hP zero_le))
    (mul_le_mul_of_nonneg_left hQt zero_le)).trans ?_)
  have hS := dyadicSum_nonneg (Module.finrank ℝ V) β
  have hI := ballRpowConst_nonneg (V := V) (2 * (m : ℝ) + 2 - 2 * β)
  have hJ := decayConst_nonneg (V := V) N
  have hCW := hW.CW_nonneg
  have hg1 : 0 ≤ ∫ x, ‖g x‖ := integral_nonneg fun _ => norm_nonneg _
  have hg2' : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hCL : 0 ≤ max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) :=
    (by linarith : (0 : ℝ) ≤ CW + 1).trans (le_max_left _ _)
  set L2 := Real.log (2 + Ω) ^ 2 with hL2
  have hL1 : 1 ≤ L2 := by
    rw [hL2]; have := one_le_log_two_add hΩ2; nlinarith
  set B := (2 : ℝ) ^ (2 * β) / cf with hB
  have hfk : K ^ (-(2 * β)) ≤ B * f k := rpow_neg_le_of_lower hK hβ0 hcf (norm_nonneg k) hk (hflo k)
  have hfk0 := hf0 k
  have hlamβ : lam ^ (-(2 * β)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  set T := (h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * d) with hT
  have hT0 : 0 ≤ T := by positivity
  have hKK : K ^ (-(d + 2 * β)) ≤ K ^ (-(2 * β)) := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have e1 : h ^ (2 * m + 2) * Ω ^ (2 * (m : ℝ) + 2 + d - 2 * β) ≤ T * (B * f k) :=
    (close_low_exponent (D := d) m hh hK (by linarith : (1 : ℝ) ≤ lam) hβ0).trans
      (by rw [hT]; exact mul_le_mul_of_nonneg_left (hKK.trans hfk) hT0)
  have e2 : Ω ^ (-(2 * β)) ≤ lam ^ (-(2 * β)) * (B * f k) := by
    rw [hΩdef, Real.mul_rpow hlam0.le hK0.le]
    exact mul_le_mul_of_nonneg_left hfk (by positivity)
  have e3 : (1 + Ω) ^ (2 - N) ≤ lam ^ (-(2 * β)) * (B * f k) := by
    calc (1 + Ω) ^ (2 - N) ≤ Ω ^ (2 - N) := Real.rpow_le_rpow_of_nonpos hΩ (by linarith) (by linarith)
      _ = lam ^ (2 - N) * K ^ (2 - N) := by rw [hΩdef, Real.mul_rpow hlam0.le hK0.le]
      _ ≤ lam ^ (-(2 * β)) * K ^ (-(2 * β)) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
            (Real.rpow_le_rpow_of_exponent_le hK (by linarith)) (by positivity) (by positivity)
      _ ≤ _ := by gcongr
  have hc : 0 ≤ Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * (1 + Ω) ^ (2 - N) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCf (sq_nonneg _)) (sq_nonneg _)) (Real.rpow_nonneg (by linarith) _)
  have hb : 0 ≤ 3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β * (4 * L2 * Cf) *
      Ω ^ (-(2 * β)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2) := by
    have : (0 : ℝ) ≤ 3 ^ Module.finrank ℝ V := by positivity
    have : (0 : ℝ) ≤ 4 * L2 := by linarith
    apply_rules [mul_nonneg, Real.rpow_nonneg, hΩ.le, hlam0.le, hK0.le]
  have ha : 0 ≤ L2 * Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, ‖g x‖) ^ 2 *
      h ^ (2 * m + 2) * (Ω ^ (2 * (m : ℝ) + 2 + d - 2 * β) * ballRpowConst V (2 * (m : ℝ) + 2 - 2 * β)) := by
    have : (0 : ℝ) ≤ L2 := by linarith
    apply_rules [sq_nonneg, mul_nonneg, pow_nonneg, Real.rpow_nonneg, hΩ.le, hlam0.le, hK0.le]
  have h2b := mul_nonneg (zero_le_two (α := ℝ)) hb
  have h2c := mul_nonneg (zero_le_two (α := ℝ)) (mul_nonneg hc hJ)
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add ha h2b,
    ← ENNReal.ofReal_add (add_nonneg ha h2b) h2c]
  refine ENNReal.ofReal_le_ofReal ?_
  have P1 : 0 ≤ L2 * (Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, ‖g x‖) ^ 2 *
    ballRpowConst V (2 * (m : ℝ) + 2 - 2 * β)) :=
    mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hCf (sq_nonneg _)) hI)
  have P2 : 0 ≤ L2 * (4 * (2 * 3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β * Cf *
    (C₀ * CW * ∫ x, ‖g x‖ ^ 2))) := by
    have : (0 : ℝ) ≤ 4 * L2 * (2 * 3 ^ Module.finrank ℝ V) := by
      have : (0 : ℝ) ≤ 3 ^ Module.finrank ℝ V := by positivity
      nlinarith
    have h' : 0 ≤ 4 * L2 * (2 * 3 ^ Module.finrank ℝ V) * dyadicSum (Module.finrank ℝ V) β * Cf *
      (C₀ * CW * ∫ x, ‖g x‖ ^ 2) := by apply_rules [mul_nonneg]
    linarith
  have P3 : 0 ≤ 2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst V N := by
    have : (0 : ℝ) ≤ 2 * Cf := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg this (sq_nonneg _)) (sq_nonneg _)) hJ
  have i1 := mul_le_mul_of_nonneg_left e1 P1
  have i2 := mul_le_mul_of_nonneg_left e2 P2
  have i3 := mul_le_mul_of_nonneg_left e3 P3
  have hX0 : 0 ≤ lam ^ (-(2 * β)) * (B * f k) := by positivity
  have i4 : (2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst V N) * (lam ^ (-(2 * β)) * (B * f k)) ≤
      L2 * ((2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst V N) * (lam ^ (-(2 * β)) * (B * f k))) :=
    le_mul_of_one_le_left (mul_nonneg P3 hX0) hL1
  linarith [i1, i2, i3, i4]

theorem norm_modul (k : V) (g : V → ℂ) (x : V) : ‖modul k g x‖ = ‖g x‖ := by
  rw [modul, norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **`gd-lem:close`(a) for the test vectors** `g_k = χ e^{-i⟨k,·⟩}` (`χ ∈ C_c^∞(K₁)` real), power weights:
the bound of `close_ratio_power` with `‖g_k‖₁ = ‖χ‖₁`, `‖g_k‖₂ = ‖χ‖₂` and `G = χ̌`, hence with `ε²` the same for
all `|k| ≤ K` (the `sup_k` of the paper). `C_G` is any constant with `|χ̌(ζ)| ≤ C_G (1+|ζ|)^{-N}` (`IsCTaper.decay`). -/
theorem close_ratio_power_tv : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ)
    (K₁ : Set V) (h CW κ : ℝ) (m : ℕ), IsLPRWeights t u K₁ h CW κ m →
    ∀ {χ : V → ℝ}, IsTaper χ → (∀ x, x ∉ K₁ → χ x = 0) → 1 ≤ Module.finrank ℝ V →
    ∀ {K lam β Cf cf γ CG N : ℝ}, 1 ≤ K → 2 ≤ lam → lam * K * h ≤ 1 → 0 ≤ γ →
    2 * γ ≤ Module.finrank ℝ V → (Module.finrank ℝ V : ℝ) < 2 * β →
    2 * β < 2 * (m : ℝ) + 2 + Module.finrank ℝ V → Module.finrank ℝ V + 2 * β ≤ N → 0 < cf →
    (∀ ζ, ‖angFT (cplx χ) ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-N)) →
    ∀ {f : V → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) →
    (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) → ∀ k : V, ‖k‖ ≤ K →
      ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) *
          ‖lprM t u (modul k (cplx χ)) ω - angFT (modul k (cplx χ)) ω‖ₑ ^ 2 ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) + 2 * β) / cf *
          ((Cf * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * ∫ x, |χ x|) ^ 2 *
              ballRpowConst V (2 * (m : ℝ) + 2 - 2 * β)) *
            ((h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + Module.finrank ℝ V) *
              K ^ (2 * (Module.finrank ℝ V : ℝ))) +
           (2 * 3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β * Cf * (C₀ * CW * ∫ x, χ x ^ 2) +
              2 * Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * decayConst V N) * lam ^ (-(2 * β))) *
          ((1 + ‖k‖) ^ (-(2 * γ)) * f k)) := by
  obtain ⟨C₀, hC₀, H⟩ := close_ratio_power.{u} (V := V)
  refine ⟨C₀, hC₀, fun t u K₁ h CW κ m hW χ hχ hK₁ hd K lam β Cf cf γ CG N hK hlam hΩh hγ hγd hβ hβm hN
    hcf hGb f hfm hflo hf k hk => ?_⟩
  have hg := hχ.cplx.modul k
  have hgc : Continuous (modul k (cplx χ)) := hg.smooth.continuous
  have h1 : ∫ x, ‖modul k (cplx χ) x‖ = ∫ x, |χ x| := by
    congr 1; ext x; rw [norm_modul]; simp [cplx]
  have h2 : ∫ x, ‖modul k (cplx χ) x‖ ^ 2 = ∫ x, χ x ^ 2 := by
    congr 1; ext x; rw [norm_modul]; simp [cplx]
  have := H t u K₁ h CW κ m hW (modul k (cplx χ)) (hgc.memLp_of_hasCompactSupport hg.compact)
    (hgc.integrable_of_hasCompactSupport hg.compact) (fun x hx => by simp [modul, cplx, hK₁ x hx])
    hg.continuous_angFT.measurable hd hK hlam hΩh hγ hγd hβ hβm hN hcf hk
    (fun ω => angFT_modul _ k ω) hGb hfm hflo hf
  rwa [h1, h2] at this

end GaussianLean.Taper
