import GaussianLean.Tapers.Spectral

/-!
# `‖q_k‖²` versus `f(k)∫|F|²` under a local Lipschitz bound on `f`

`qnorm_sub_le_lip`: if `|f(k+ζ) - f(k)| ≤ L|ζ| f(k)` for `|ζ| ≤ R`, then
`|‖q_k‖² - f(k)∫|F|²| ≤ f(k) (L ∫(1+|ζ|)|F|² + (C_f+1) τ_R)`, `τ_R = ∫_{|ζ|>R}(1+|ζ|)^{M_f}|F|²`.
With `L = Ch` (a gradient bound `|∇ log f| ≤ Ch` near `k`) and `R ≍ 1/h` both terms are `O(h)`: the quantitative
form of `qnorm_sub_le` (which takes a uniform relative error `ε` on the ball) behind the `O(h)` diagonal error of
`lem:far-sparse`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.Taper

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Lipschitz form of `qnorm_sub_le`**: if `|f(ζ+k) - f(k)| ≤ L|ζ| f(k)` for `|ζ| ≤ R`, then
`|‖q_k‖² - f(k) ∫|F|²| ≤ f(k) (L ∫(1+|ζ|)|F|² + (C_f+1) τ_R)`. -/
theorem qnorm_sub_le_lip {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {F : V → ℂ} (hF : RapidDecay F)
    (hc : Continuous F) (k : V) (R L : ℝ) (hL : 0 ≤ L)
    (hε : ∀ ζ : V, ‖ζ‖ ≤ R → |f (ζ + k) - f k| ≤ L * ‖ζ‖ * f k) :
    |qnorm f F k - f k * ∫ ζ, ‖F ζ‖ ^ 2| ≤
      f k * (L * (∫ ζ, (1 + ‖ζ‖) ^ (1 : ℝ) * ‖F ζ‖ ^ 2) +
        (Cf + 1) * ∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2) := by
  have hfk := hf.pos k
  have hCf := hf.one_le_Cf
  set S := {ζ : V | R < ‖ζ‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  set w : V → ℝ := fun ζ => (1 + ‖ζ‖) ^ Mf * ‖F ζ‖ ^ 2
  have hw : Integrable w := hF.integrable_weight_sq hc Mf
  set w1 : V → ℝ := fun ζ => (1 + ‖ζ‖) ^ (1 : ℝ) * ‖F ζ‖ ^ 2
  have hw1 : Integrable w1 := hF.integrable_weight_sq hc 1
  have hF2 : Integrable (fun ζ => ‖F ζ‖ ^ 2) := hF.integrable_sq hc
  have hI1 : Integrable (fun ζ => f (ζ + k) * ‖F ζ‖ ^ 2) := by
    have := (hf.integrable_qnorm hF hc k).comp_add_right k
    simpa using this
  have hq : qnorm f F k = ∫ ζ, f (ζ + k) * ‖F ζ‖ ^ 2 := by
    unfold qnorm
    have := integral_sub_right_eq_self (μ := (volume : Measure V)) (fun ζ => f (ζ + k) * ‖F ζ‖ ^ 2) k
    simp only [sub_add_cancel] at this
    exact this
  set Bd : V → ℝ := fun ζ => L * f k * w1 ζ + (Cf + 1) * f k * S.indicator w ζ
  have hBd : Integrable Bd :=
    (hw1.const_mul (L * f k)).add ((hw.indicator hS).const_mul ((Cf + 1) * f k))
  have hpt : ∀ ζ, |(f (ζ + k) - f k) * ‖F ζ‖ ^ 2| ≤ Bd ζ := by
    intro ζ
    have hw0 : 0 ≤ w ζ := by have := one_add_norm_pos ζ; positivity
    have hw10 : 0 ≤ w1 ζ := by have := one_add_norm_pos ζ; positivity
    have hle1 : ‖ζ‖ * ‖F ζ‖ ^ 2 ≤ w1 ζ := by
      simp only [w1, Real.rpow_one]; gcongr; linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖F ζ‖ ^ 2)]
    by_cases hζ : ‖ζ‖ ≤ R
    · have hind : 0 ≤ S.indicator w ζ := Set.indicator_nonneg (fun _ _ => hw0) ζ
      calc |f (ζ + k) - f k| * ‖F ζ‖ ^ 2 ≤ L * ‖ζ‖ * f k * ‖F ζ‖ ^ 2 := by gcongr; exact hε ζ hζ
        _ = L * f k * (‖ζ‖ * ‖F ζ‖ ^ 2) := by ring
        _ ≤ L * f k * w1 ζ := by gcongr
        _ ≤ Bd ζ := by
          simp only [Bd]
          have : 0 ≤ (Cf + 1) * f k * S.indicator w ζ := by positivity
          linarith
    · have hmem : ζ ∈ S := by simp only [S, Set.mem_ofPred_eq]; linarith
      rw [show Bd ζ = L * f k * w1 ζ + (Cf + 1) * f k * w ζ by simp [Bd, Set.indicator_of_mem hmem]]
      have hone : 1 ≤ (1 + ‖ζ‖) ^ Mf := Real.one_le_rpow (one_le_one_add_norm ζ) hf.Mf_nonneg
      have hr := hf.ratio (ζ + k) k
      simp only [add_sub_cancel_right] at hr
      have hfz := (hf.pos (ζ + k)).le
      have habs : |f (ζ + k) - f k| ≤ (Cf + 1) * (1 + ‖ζ‖) ^ Mf * f k := by
        rw [abs_le]; constructor <;> nlinarith
      have : 0 ≤ L * f k * w1 ζ := by positivity
      calc |f (ζ + k) - f k| * ‖F ζ‖ ^ 2 ≤ (Cf + 1) * (1 + ‖ζ‖) ^ Mf * f k * ‖F ζ‖ ^ 2 := by gcongr
        _ = (Cf + 1) * f k * w ζ := by simp only [w]; ring
        _ ≤ _ := by linarith
  have hdiff : qnorm f F k - f k * ∫ ζ, ‖F ζ‖ ^ 2 = ∫ ζ, (f (ζ + k) - f k) * ‖F ζ‖ ^ 2 := by
    rw [hq, ← integral_const_mul, ← integral_sub hI1 (hF2.const_mul _)]
    congr 1; ext ζ; ring
  rw [hdiff]
  calc |∫ ζ, (f (ζ + k) - f k) * ‖F ζ‖ ^ 2| ≤ ∫ ζ, |(f (ζ + k) - f k) * ‖F ζ‖ ^ 2| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ζ, Bd ζ := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) hBd
        (Filter.Eventually.of_forall hpt)
    _ = L * f k * (∫ ζ, w1 ζ) + (Cf + 1) * f k * ∫ ζ in S, w ζ := by
        simp only [Bd]
        rw [integral_add (hw1.const_mul _) ((hw.indicator hS).const_mul _), integral_const_mul,
          integral_const_mul, integral_indicator hS]
    _ = _ := by ring

end GaussianLean.Taper
