import GaussianLean.Tapers.BandLemmas

/-!
# Closeness of `𝓜g` and `𝓕g` in weighted `L²` (`gd-lem:close`, split into three contributions)

The proof of `gd-lem:close` (`source/tool_test.tex`) splits `∫ W f |𝓜g - 𝓕g|²` at `|ω| = Ω`:
below `Ω` the pointwise bound `gd-eq:low`, above `Ω` the `𝓜g` part by `gd-lem:high`(b) and the `𝓕g`
part by its decay. `close_split` is this split for any `g` and any weight, with the three contributions
as hypotheses/terms; `close_low_le` is a pointwise sup bound on `|ω| < Ω` (power density; it needs `2β ≤ 2m+2`,
which the paper does not assume: the assembled statements, with the paper's `2β < 2m+2+d`, integrate instead and are
in `GaussianLean/Tapers/CloseRatio.lean`), and `tail_shift_le` the bound on the
`𝓕g` part when `𝓕g = G(· - k)` with `G` rapidly decaying and `|k| ≤ Ω/2` (the test vectors
`g_k = χ e^{-i⟨k,·⟩}`, `𝓕g_k = χ̌(· - k)`).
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

theorem enorm_sub_sq_le (a b : ℂ) : ‖a - b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := norm_sub_le a b
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a - b), sq_nonneg (‖a‖ - ‖b‖)]

/-- **Three-part split** of `∫ W f |P - Q|²` at `|ω| = Ω`, for any measurable `P, Q, W, f`:
below `Ω` a pointwise bound `W f |P - Q|² ≤ A`, above `Ω` twice the two tails. -/
theorem close_split {P Q : V → ℂ} (hP : Measurable P) (hQ : Measurable Q) {W f : V → ℝ}
    (hW : Measurable W) (hf : Measurable f) {Ω A : ℝ}
    (hlow : ∀ ω : V, ‖ω‖ < Ω → W ω * f ω * ‖P ω - Q ω‖ ^ 2 ≤ A) :
    ∫⁻ ω, ENNReal.ofReal (W ω * f ω) * ‖P ω - Q ω‖ₑ ^ 2 ≤
      ENNReal.ofReal A * volume {ω : V | ‖ω‖ < Ω} +
        (2 * ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (W ω * f ω) * ‖P ω‖ₑ ^ 2) +
        2 * ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (W ω * f ω) * ‖Q ω‖ₑ ^ 2 := by
  set S : Set V := {ω | Ω ≤ ‖ω‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hSc : Sᶜ = {ω : V | ‖ω‖ < Ω} := by ext ω; simp [S]
  rw [← lintegral_add_compl _ hS, hSc]
  have hlow' : ∫⁻ ω in {ω : V | ‖ω‖ < Ω}, ENNReal.ofReal (W ω * f ω) * ‖P ω - Q ω‖ₑ ^ 2 ≤
      ENNReal.ofReal A * volume {ω : V | ‖ω‖ < Ω} := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun ω hω => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    by_cases hWf : 0 ≤ W ω * f ω
    · rw [← ENNReal.ofReal_mul hWf]; exact ENNReal.ofReal_le_ofReal (hlow ω hω)
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hWf), zero_mul]; exact zero_le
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
          ENNReal.ofReal A * volume {ω : V | ‖ω‖ < Ω} := add_le_add hhigh hlow'
    _ = _ := by ring

/-- **Low frequencies in closed form**: if `|P - Q| ≤ D min{1,(h|ω|)^{m+1}}` (`gd-eq:low`), `0 ≤ W ≤ 1`,
`0 ≤ f ≤ C_f (1+|ω|)^{-2β}` and `2β ≤ 2m+2`, then `W f |P - Q|² ≤ C_f D² h^{2m+2} (1+Ω)^{2m+2-2β}` on `|ω| < Ω`. -/
theorem close_low_le {P Q : V → ℂ} {W f : V → ℝ} {D h Cf β Ω : ℝ} {m : ℕ} (hD : 0 ≤ D) (hh : 0 ≤ h)
    (hpt : ∀ ω, ‖P ω - Q ω‖ ≤ D * min 1 ((h * ‖ω‖) ^ (m + 1)))
    (hW0 : ∀ ω, 0 ≤ W ω) (hW1 : ∀ ω, W ω ≤ 1) (hf0 : ∀ ω, 0 ≤ f ω)
    (hf : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) (hβm : 2 * β ≤ 2 * (m : ℝ) + 2) (ω : V)
    (hω : ‖ω‖ < Ω) :
    W ω * f ω * ‖P ω - Q ω‖ ^ 2 ≤ Cf * D ^ 2 * h ^ (2 * m + 2) * (1 + Ω) ^ (2 * (m : ℝ) + 2 - 2 * β) := by
  set r := ‖ω‖
  have hr : 0 ≤ r := norm_nonneg _
  have h1r : 0 < 1 + r := by linarith
  have hd : ‖P ω - Q ω‖ ≤ D * (h * r) ^ (m + 1) :=
    (hpt ω).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hD)
  have hd2 : ‖P ω - Q ω‖ ^ 2 ≤ D ^ 2 * h ^ (2 * m + 2) * (1 + r) ^ (2 * (m : ℝ) + 2) := by
    have e : (1 + r) ^ (2 * (m : ℝ) + 2) = (1 + r) ^ (2 * m + 2) := by
      rw [← Real.rpow_natCast]; push_cast; ring_nf
    rw [e]
    calc ‖P ω - Q ω‖ ^ 2 ≤ (D * (h * r) ^ (m + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
      _ = D ^ 2 * h ^ (2 * m + 2) * r ^ (2 * m + 2) := by ring
      _ ≤ _ := by gcongr; linarith
  have hfW : W ω * f ω ≤ Cf * (1 + r) ^ (-(2 * β)) :=
    (mul_le_of_le_one_left (hf0 ω) (hW1 ω)).trans (hf ω)
  have hCf : 0 ≤ Cf * (1 + r) ^ (-(2 * β)) := (hf0 ω).trans (hf ω)
  have hmono : (1 + r) ^ (2 * (m : ℝ) + 2 - 2 * β) ≤ (1 + Ω) ^ (2 * (m : ℝ) + 2 - 2 * β) :=
    Real.rpow_le_rpow h1r.le (by linarith) (by linarith)
  have hsplit : (1 + r) ^ (-(2 * β)) * (1 + r) ^ (2 * (m : ℝ) + 2) =
      (1 + r) ^ (2 * (m : ℝ) + 2 - 2 * β) := by
    rw [← Real.rpow_add h1r]; ring_nf
  have hCf0 : 0 ≤ Cf := by
    by_contra hc
    have := (hf0 ω).trans (hf ω)
    have : 0 < (1 + r) ^ (-(2 * β)) := Real.rpow_pos_of_pos h1r _
    nlinarith
  calc W ω * f ω * ‖P ω - Q ω‖ ^ 2
      ≤ Cf * (1 + r) ^ (-(2 * β)) * (D ^ 2 * h ^ (2 * m + 2) * (1 + r) ^ (2 * (m : ℝ) + 2)) :=
        mul_le_mul hfW hd2 (by positivity) hCf
    _ = Cf * D ^ 2 * h ^ (2 * m + 2) * ((1 + r) ^ (-(2 * β)) * (1 + r) ^ (2 * (m : ℝ) + 2)) := by ring
    _ ≤ _ := by rw [hsplit]; gcongr

/-- **The `𝓕g` tail for shifted rapidly decaying transforms**: if `|G(ζ)| ≤ C_G (1+|ζ|)^{-N}`, `N ≥ 0`,
`|k| ≤ Ω/2`, `0 ≤ W ≤ 1`, `0 ≤ f ≤ C_f`, then
`∫_{|ω|≥Ω} W f |G(ω-k)|² ≤ C_f C_G² 4^N (1+Ω)^{-N} ∫ (1+|ω|)^{-N}` (finite for `N > d`, `lintegral_one_add_norm_lt_top`). -/
theorem tail_shift_le {G : V → ℂ} {CG N : ℝ} (hN : 0 ≤ N) (hG : ∀ ζ, ‖G ζ‖ ≤ CG * (1 + ‖ζ‖) ^ (-N))
    {k : V} {Ω : ℝ} (hk : ‖k‖ ≤ Ω / 2) {W f : V → ℝ} {Cf : ℝ} (hW0 : ∀ ω, 0 ≤ W ω) (hW1 : ∀ ω, W ω ≤ 1)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf : ∀ ω, f ω ≤ Cf) :
    ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (W ω * f ω) * ‖G (ω - k)‖ₑ ^ 2 ≤
      ENNReal.ofReal (Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * (1 + Ω) ^ (-N)) *
        ∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-N)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_le_lintegral {ω : V | Ω ≤ ‖ω‖} _).trans' ?_
  refine setLIntegral_mono' (measurableSet_le measurable_const measurable_norm) fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω
  set r := ‖ω‖
  have hr : 0 ≤ r := norm_nonneg _
  have h1r : 0 < 1 + r := by linarith
  have hk' : r / 2 ≤ ‖ω - k‖ := by
    have := norm_sub_norm_le ω k; linarith
  have hlow : (1 + r) / 2 ≤ 1 + ‖ω - k‖ := by linarith
  have hpow : (1 + ‖ω - k‖) ^ (-N) ≤ (2 : ℝ) ^ N * (1 + r) ^ (-N) := by
    calc (1 + ‖ω - k‖) ^ (-N) ≤ ((1 + r) / 2) ^ (-N) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
      _ = (2 : ℝ) ^ N * (1 + r) ^ (-N) := by
          rw [Real.div_rpow h1r.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp
  have hCG : 0 ≤ CG := by
    have h2 : 0 < (1 + ‖(0 : V)‖) ^ (-N) := Real.rpow_pos_of_pos (by positivity) _
    by_contra hc; nlinarith [hG 0, norm_nonneg (G 0)]
  have hGk : ‖G (ω - k)‖ ≤ CG * (2 : ℝ) ^ N * (1 + r) ^ (-N) :=
    (hG _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hCG)
  have hΩr : (1 + r) ^ (-N) ≤ (1 + Ω) ^ (-N) := by
    have hΩ0 : 0 ≤ Ω := by linarith [norm_nonneg k]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hWf : W ω * f ω ≤ Cf := (mul_le_of_le_one_left (hf0 ω) (hW1 ω)).trans (hf ω)
  have hq0 : 0 ≤ (1 + r) ^ (-N) := (Real.rpow_pos_of_pos h1r _).le
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (hW0 ω) (hf0 ω)), ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg ((hf0 ω).trans (hf ω))
      (sq_nonneg _)) (sq_nonneg _)) (Real.rpow_nonneg (by linarith [norm_nonneg k]) _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : ‖G (ω - k)‖ ^ 2 ≤ (CG * (2 : ℝ) ^ N * (1 + r) ^ (-N)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hGk 2
  calc W ω * f ω * ‖G (ω - k)‖ ^ 2 ≤ Cf * (CG * (2 : ℝ) ^ N * (1 + r) ^ (-N)) ^ 2 :=
        mul_le_mul hWf hsq (sq_nonneg _) ((mul_nonneg (hW0 ω) (hf0 ω)).trans hWf)
    _ = Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * (1 + r) ^ (-N) * (1 + r) ^ (-N) := by ring
    _ ≤ Cf * CG ^ 2 * ((2 : ℝ) ^ N) ^ 2 * (1 + Ω) ^ (-N) * (1 + r) ^ (-N) := by
        have := (mul_nonneg (hW0 ω) (hf0 ω)).trans hWf
        gcongr

theorem lintegral_one_add_norm_lt_top {N : ℝ} (hN : (Module.finrank ℝ V : ℝ) < N) :
    ∫⁻ ω : V, ENNReal.ofReal ((1 + ‖ω‖) ^ (-N)) < ∞ :=
  (integrable_one_add_norm hN).lintegral_lt_top

end GaussianLean.Taper
