import GaussianLean.Tapers.QnormLip
import GaussianLean.Tapers.Fourier

/-!
# `‖q_k‖²` versus `f(k)∫|F|²` under a local second-order Taylor bound on `f`

`qnorm_sub_le_taylor2`: if `|f(k+ζ) - f(k) - ℓ(ζ)| ≤ L₂|ζ|² f(k)` for `|ζ| ≤ R`, with `ℓ` linear, `‖ℓ‖ ≤ L₁ f(k)`, and
`|F|` even, then `|‖q_k‖² - f(k)∫|F|²| ≤ f(k) (L₂ ∫(1+|ζ|)²|F|² + (C_f+1+L₁) τ'_R)`,
`τ'_R = ∫_{|ζ|>R}(1+|ζ|)^{M_f+1}|F|²`. The linear term integrates to zero against the even weight `|F|²`.
This is the second-order form of `qnorm_sub_le_lip` behind the relative rate `|k|^{-2}` of the smoothing lemma
(companion `supplement_aos_flat.tex`, Lemma `gridpilot`: `v^h_k = ‖χ̂‖²|k|^{-2β}{…}{1+O(|k|^{-min(γ₁,2)})}`).
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.Taper

open MeasureTheory Complex
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Second-order form of `qnorm_sub_le`.** -/
theorem qnorm_sub_le_taylor2 {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {F : V → ℂ} (hF : RapidDecay F)
    (hc : Continuous F) (hFe : ∀ ζ, ‖F (-ζ)‖ = ‖F ζ‖) (k : V) (R L₁ L₂ : ℝ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (ℓ : V →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ L₁ * f k)
    (hε : ∀ ζ : V, ‖ζ‖ ≤ R → |f (ζ + k) - f k - ℓ ζ| ≤ L₂ * ‖ζ‖ ^ 2 * f k) :
    |qnorm f F k - f k * ∫ ζ, ‖F ζ‖ ^ 2| ≤
      f k * (L₂ * (∫ ζ, (1 + ‖ζ‖) ^ (2 : ℝ) * ‖F ζ‖ ^ 2) +
        (Cf + 1 + L₁) * ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ (Mf + 1) * ‖F ζ‖ ^ 2) := by
  have hfk := hf.pos k
  have hCf := hf.one_le_Cf
  set S := {ζ : V | R < ‖ζ‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  set w : V → ℝ := fun ζ => (1 + ‖ζ‖) ^ (Mf + 1) * ‖F ζ‖ ^ 2
  have hw : Integrable w := hF.integrable_weight_sq hc (Mf + 1)
  set w1 : V → ℝ := fun ζ => (1 + ‖ζ‖) ^ (1 : ℝ) * ‖F ζ‖ ^ 2
  have hw1 : Integrable w1 := hF.integrable_weight_sq hc 1
  set w2 : V → ℝ := fun ζ => (1 + ‖ζ‖) ^ (2 : ℝ) * ‖F ζ‖ ^ 2
  have hw2 : Integrable w2 := hF.integrable_weight_sq hc 2
  have hF2 : Integrable (fun ζ => ‖F ζ‖ ^ 2) := hF.integrable_sq hc
  have hI1 : Integrable (fun ζ => f (ζ + k) * ‖F ζ‖ ^ 2) := by
    have := (hf.integrable_qnorm hF hc k).comp_add_right k
    simpa using this
  have hq : qnorm f F k = ∫ ζ, f (ζ + k) * ‖F ζ‖ ^ 2 := by
    unfold qnorm
    have := integral_sub_right_eq_self (μ := (volume : Measure V)) (fun ζ => f (ζ + k) * ‖F ζ‖ ^ 2) k
    simp only [sub_add_cancel] at this
    exact this
  -- the linear term
  have hFm : AEStronglyMeasurable (fun ζ => ‖F ζ‖ ^ 2) volume :=
    (hc.norm.pow 2).aestronglyMeasurable
  have hIℓ : Integrable (fun ζ => ℓ ζ * ‖F ζ‖ ^ 2) := by
    refine (hw1.const_mul ‖ℓ‖).mono' (ℓ.continuous.aestronglyMeasurable.mul hFm)
      (Filter.Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖F ζ‖ ^ 2)]
    have h1 : |ℓ ζ| ≤ ‖ℓ‖ * ‖ζ‖ := by rw [← Real.norm_eq_abs]; exact ℓ.le_opNorm ζ
    have h2 : ‖ζ‖ ≤ (1 + ‖ζ‖) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    calc |ℓ ζ| * ‖F ζ‖ ^ 2 ≤ ‖ℓ‖ * ‖ζ‖ * ‖F ζ‖ ^ 2 := by gcongr
      _ ≤ ‖ℓ‖ * (1 + ‖ζ‖) ^ (1 : ℝ) * ‖F ζ‖ ^ 2 := by gcongr
      _ = ‖ℓ‖ * w1 ζ := by simp only [w1]; ring
  have hlin : ∫ ζ, ℓ ζ * ‖F ζ‖ ^ 2 = 0 := by
    have h : ∫ ζ, ℓ ζ * ‖F ζ‖ ^ 2 = ∫ ζ, ℓ (-ζ) * ‖F (-ζ)‖ ^ 2 :=
      (integral_neg_eq_self (fun ζ => ℓ ζ * ‖F ζ‖ ^ 2) volume).symm
    simp only [map_neg, hFe, neg_mul, integral_neg] at h
    linarith
  set Bd : V → ℝ := fun ζ => L₂ * f k * w2 ζ + (Cf + 1 + L₁) * f k * S.indicator w ζ
  have hBd : Integrable Bd :=
    (hw2.const_mul (L₂ * f k)).add ((hw.indicator hS).const_mul ((Cf + 1 + L₁) * f k))
  have hpt : ∀ ζ, |(f (ζ + k) - f k - ℓ ζ) * ‖F ζ‖ ^ 2| ≤ Bd ζ := by
    intro ζ
    have hw0 : 0 ≤ w ζ := by have := one_add_norm_pos ζ; positivity
    have hw20 : 0 ≤ w2 ζ := by have := one_add_norm_pos ζ; positivity
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖F ζ‖ ^ 2)]
    by_cases hζ : ‖ζ‖ ≤ R
    · have hind : 0 ≤ S.indicator w ζ := Set.indicator_nonneg (fun _ _ => hw0) ζ
      have hle2 : ‖ζ‖ ^ 2 * ‖F ζ‖ ^ 2 ≤ w2 ζ := by
        simp only [w2]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        gcongr; linarith
      calc |f (ζ + k) - f k - ℓ ζ| * ‖F ζ‖ ^ 2 ≤ L₂ * ‖ζ‖ ^ 2 * f k * ‖F ζ‖ ^ 2 := by
            gcongr; exact hε ζ hζ
        _ = L₂ * f k * (‖ζ‖ ^ 2 * ‖F ζ‖ ^ 2) := by ring
        _ ≤ L₂ * f k * w2 ζ := by gcongr
        _ ≤ Bd ζ := by
          simp only [Bd]
          have : 0 ≤ (Cf + 1 + L₁) * f k * S.indicator w ζ := by positivity
          linarith
    · have hmem : ζ ∈ S := by simp only [S, Set.mem_ofPred_eq]; linarith
      rw [show Bd ζ = L₂ * f k * w2 ζ + (Cf + 1 + L₁) * f k * w ζ by simp [Bd, Set.indicator_of_mem hmem]]
      have h1z : 1 ≤ 1 + ‖ζ‖ := one_le_one_add_norm ζ
      have hone : 1 ≤ (1 + ‖ζ‖) ^ Mf := Real.one_le_rpow h1z hf.Mf_nonneg
      have hMf1 : (1 + ‖ζ‖) ^ Mf ≤ (1 + ‖ζ‖) ^ (Mf + 1) :=
        Real.rpow_le_rpow_of_exponent_le h1z (by linarith)
      have hz1 : ‖ζ‖ ≤ (1 + ‖ζ‖) ^ (Mf + 1) := by
        have : (1 + ‖ζ‖) ^ (1 : ℝ) ≤ (1 + ‖ζ‖) ^ (Mf + 1) :=
          Real.rpow_le_rpow_of_exponent_le h1z (by linarith [hf.Mf_nonneg])
        rw [Real.rpow_one] at this; linarith
      have hr := hf.ratio (ζ + k) k
      simp only [add_sub_cancel_right] at hr
      have hfz := (hf.pos (ζ + k)).le
      have habs : |f (ζ + k) - f k| ≤ (Cf + 1) * (1 + ‖ζ‖) ^ Mf * f k := by
        rw [abs_le]; constructor <;> nlinarith
      have hlz : |ℓ ζ| ≤ L₁ * f k * ‖ζ‖ := by
        rw [← Real.norm_eq_abs]
        exact (ℓ.le_opNorm ζ).trans (mul_le_mul_of_nonneg_right hℓ (norm_nonneg _))
      have htot : |f (ζ + k) - f k - ℓ ζ| ≤ (Cf + 1 + L₁) * f k * (1 + ‖ζ‖) ^ (Mf + 1) := by
        calc |f (ζ + k) - f k - ℓ ζ| ≤ |f (ζ + k) - f k| + |ℓ ζ| := abs_sub _ _
          _ ≤ (Cf + 1) * (1 + ‖ζ‖) ^ Mf * f k + L₁ * f k * ‖ζ‖ := add_le_add habs hlz
          _ ≤ (Cf + 1) * (1 + ‖ζ‖) ^ (Mf + 1) * f k + L₁ * f k * (1 + ‖ζ‖) ^ (Mf + 1) := by
              gcongr
          _ = _ := by ring
      have : 0 ≤ L₂ * f k * w2 ζ := by positivity
      calc |f (ζ + k) - f k - ℓ ζ| * ‖F ζ‖ ^ 2 ≤ (Cf + 1 + L₁) * f k * (1 + ‖ζ‖) ^ (Mf + 1) * ‖F ζ‖ ^ 2 := by
            gcongr
        _ = (Cf + 1 + L₁) * f k * w ζ := by simp only [w]; ring
        _ ≤ _ := by linarith
  have hdiff : qnorm f F k - f k * ∫ ζ, ‖F ζ‖ ^ 2 = ∫ ζ, (f (ζ + k) - f k - ℓ ζ) * ‖F ζ‖ ^ 2 := by
    have e : (fun ζ => (f (ζ + k) - f k - ℓ ζ) * ‖F ζ‖ ^ 2) =
        fun ζ => (f (ζ + k) * ‖F ζ‖ ^ 2 - f k * ‖F ζ‖ ^ 2) - ℓ ζ * ‖F ζ‖ ^ 2 := by
      funext ζ; ring
    have hA : Integrable (fun ζ => f (ζ + k) * ‖F ζ‖ ^ 2 - f k * ‖F ζ‖ ^ 2) := hI1.sub (hF2.const_mul _)
    rw [e, integral_sub hA hIℓ, hlin, sub_zero, integral_sub hI1 (hF2.const_mul _),
      integral_const_mul, hq]
  rw [hdiff]
  calc |∫ ζ, (f (ζ + k) - f k - ℓ ζ) * ‖F ζ‖ ^ 2| ≤ ∫ ζ, |(f (ζ + k) - f k - ℓ ζ) * ‖F ζ‖ ^ 2| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ζ, Bd ζ := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) hBd
        (Filter.Eventually.of_forall hpt)
    _ = L₂ * f k * (∫ ζ, w2 ζ) + (Cf + 1 + L₁) * f k * ∫ ζ in S, w ζ := by
        simp only [Bd]
        rw [integral_add (hw2.const_mul _) ((hw.indicator hS).const_mul _), integral_const_mul,
          integral_const_mul, integral_indicator hS]
    _ = _ := by ring

/-- For a real `χ`, `angFT χ(-ξ) = conj(angFT χ(ξ))`. -/
lemma angFT_cplx_neg (χ : V → ℝ) (ξ : V) :
    angFT (cplx χ) (-ξ) = (starRingEnd ℂ) (angFT (cplx χ) ξ) := by
  unfold angFT cplx
  rw [← integral_conj]
  congr 1; funext x
  rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I,
    inner_neg_right]
  push_cast; ring_nf

/-- `|angFT χ|` is even for a real `χ` (so `|χ̂|²` is an even window, as `qnorm_sub_le_taylor2` needs). -/
lemma norm_angFT_cplx_neg (χ : V → ℝ) (ξ : V) : ‖angFT (cplx χ) (-ξ)‖ = ‖angFT (cplx χ) ξ‖ := by
  rw [angFT_cplx_neg, Complex.norm_conj]

end GaussianLean.Taper
