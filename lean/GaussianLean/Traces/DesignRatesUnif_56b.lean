import GaussianLean.Traces.DesignRatesUnif

/-!
# `gd-cor:rates`(a), (b) in measure form, uniformly over a family of spectral densities

As `design_rate_eq_unif` for (c): the constants of `design_rate_gt` (`γ > d/2`) and `design_rate_lt` (`γ < d/2`) depend on
the spectral density only through `C_F`, `M` and `δ_R` (`SlowUnif`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Christoffel

open MeasureTheory Set Module Metric Filter
open scoped ENNReal Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `design_rate_gt`, constant uniform over the family. -/
theorem design_rate_gt_unif_56b {ι : Type*} [Nontrivial V] {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M : ℝ) (hCF : 0 ≤ CF) (F : ι → V → ℝ) (hF : ∀ i x, 0 < F i x)
    (hFm : ∀ i, Measurable (F i)) (hratio : ∀ i ω ζ, F i ω ≤ CF * (1 + ‖ζ‖) ^ M * F i (ω - ζ))
    (hslow : SlowUnif F)
    {A γ : ℝ} (hA : 0 ≤ A) (hγ : (finrank ℝ V : ℝ) < 2 * γ) {G : V → ℝ≥0∞} (hGm : Measurable G)
    (hG : ∀ x : V, 1 ≤ ‖x‖ → G x ≤ ENNReal.ofReal (A * ‖x‖ ^ (-2 * γ)))
    (h1 : ∫⁻ x in {x : V | ‖x‖ < 1}, G x ≠ ∞) :
    ∃ C : ℝ, ∀ i, ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ n : ℝ, 0 ≤ n → ∀ k : V → ℝ≥0∞, Measurable k → (∀ x, k x ≤ christDens (F i) T x) → ∫⁻ x, k x ≤ ENNReal.ofReal n →
      ∫⁻ x, G x ∂(volume.withDensity k) ≤ ENNReal.ofReal C := by
  have hγ0 : 0 ≤ γ := by have := (Nat.cast_nonneg (finrank ℝ V) : (0 : ℝ) ≤ _); linarith
  obtain ⟨C₀, ρ₀, hC₀, h⟩ := design_rate_bound_unif hD hD0 CF M hCF F hF hFm hratio hslow 1 one_pos
  set ρ := max ρ₀ 1
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hρ : 0 < ρ := by linarith
  set c := cEps D 1
  have hc := cEps_pos hD0 zero_le_one (D := D)
  set d : ℝ := (finrank ℝ V : ℝ)
  have hB := ball_real_pos (V := V)
  set L := ∫⁻ x in {x : V | ‖x‖ < ρ}, G x
  have hL : L ≠ ∞ := lintegral_lt_norm_ne_top hγ0 hG h1 ρ
  refine ⟨C₀ * L.toReal + c * (A * (d * volume.real (ball (0 : V) 1) * (ρ ^ (d - 2 * γ) / (2 * γ - d)))),
    fun i T hT n hn k hk hkc hmass => ?_⟩
  refine (h i ρ (le_max_left _ _) hρ A γ hA hγ0 G hGm (fun x hx => hG x (hρ1.trans hx)) T hT n hn k hk hkc hmass).trans ?_
  rw [show (∫⁻ x in {x : V | ‖x‖ < ρ}, G x) = ENNReal.ofReal L.toReal from (ENNReal.ofReal_toReal hL).symm,
    ← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_add (by positivity)
    (mul_nonneg hc.le (mul_nonneg hA (setIntegral_nonneg (GaussianLean.measurableSet_annulus _ _)
      fun x _ => by positivity)))]
  refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA) hc.le
  rw [integral_annulus_rateRadius hc hn hρ (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hX : 0 ≤ (n / (c * volume.real (ball (0 : V) 1)) + ρ ^ finrank ℝ V) ^ ((d - 2 * γ) / d) := by positivity
  rw [← neg_div_neg_eq, neg_sub, neg_sub]
  gcongr
  · linarith

/-- `design_rate_lt`, constant uniform over the family. -/
theorem design_rate_lt_unif_56b {ι : Type*} [Nontrivial V] {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M : ℝ) (hCF : 0 ≤ CF) (F : ι → V → ℝ) (hF : ∀ i x, 0 < F i x)
    (hFm : ∀ i, Measurable (F i)) (hratio : ∀ i ω ζ, F i ω ≤ CF * (1 + ‖ζ‖) ^ M * F i (ω - ζ))
    (hslow : SlowUnif F)
    {A γ : ℝ} (hA : 0 ≤ A) (hγ0 : 0 ≤ γ) (hγ : 2 * γ < finrank ℝ V) {G : V → ℝ≥0∞} (hGm : Measurable G)
    (hG : ∀ x : V, 1 ≤ ‖x‖ → G x ≤ ENNReal.ofReal (A * ‖x‖ ^ (-2 * γ)))
    (h1 : ∫⁻ x in {x : V | ‖x‖ < 1}, G x ≠ ∞) :
    ∃ C : ℝ, ∀ i, ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ n : ℝ, 1 ≤ n → ∀ k : V → ℝ≥0∞, Measurable k → (∀ x, k x ≤ christDens (F i) T x) → ∫⁻ x, k x ≤ ENNReal.ofReal n →
      ∫⁻ x, G x ∂(volume.withDensity k) ≤
        ENNReal.ofReal (C * n ^ (1 - 2 * γ / finrank ℝ V)) := by
  obtain ⟨C₀, ρ₀, hC₀, h⟩ := design_rate_bound_unif hD hD0 CF M hCF F hF hFm hratio hslow 1 one_pos
  set ρ := max ρ₀ 1
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hρ : 0 < ρ := by linarith
  set c := cEps D 1
  have hc := cEps_pos hD0 zero_le_one (D := D)
  set d : ℝ := (finrank ℝ V : ℝ)
  have hd0 : 0 < d := Nat.cast_pos.2 finrank_pos
  have hB := ball_real_pos (V := V)
  set B₁ := volume.real (ball (0 : V) 1)
  set L := ∫⁻ x in {x : V | ‖x‖ < ρ}, G x
  have hL : L ≠ ∞ := lintegral_lt_norm_ne_top hγ0 hG h1 ρ
  set p := (d - 2 * γ) / d
  have hp : p = 1 - 2 * γ / d := by simp only [p]; field_simp
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hd0.le
  set K := 1 / (c * B₁) + ρ ^ finrank ℝ V
  refine ⟨C₀ * L.toReal + c * A * (d * B₁ / (d - 2 * γ)) * K ^ p, fun i T hT n hn k hk hkc hmass => ?_⟩
  have hn0 : 0 ≤ n := by linarith
  refine (h i ρ (le_max_left _ _) hρ A γ hA hγ0 G hGm (fun x hx => hG x (hρ1.trans hx)) T hT n hn0 k hk hkc hmass).trans ?_
  rw [show (∫⁻ x in {x : V | ‖x‖ < ρ}, G x) = ENNReal.ofReal L.toReal from (ENNReal.ofReal_toReal hL).symm,
    ← ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_add (by positivity)
    (mul_nonneg hc.le (mul_nonneg hA (setIntegral_nonneg (GaussianLean.measurableSet_annulus _ _)
      fun x _ => by positivity))), ← hp]
  refine ENNReal.ofReal_le_ofReal ?_
  have hnp : 1 ≤ n ^ p := Real.one_le_rpow hn hp0
  rw [add_mul]
  refine add_le_add (le_mul_of_one_le_right (mul_nonneg hC₀ ENNReal.toReal_nonneg) hnp) ((annulus_term_le_lt hc hn0 hρ hA hγ).trans ?_)
  rw [mul_assoc (c * A * (d * B₁ / (d - 2 * γ)))]
  have hδ : 0 < d - 2 * γ := by linarith
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hp0
  have hρd : 0 ≤ ρ ^ finrank ℝ V := by positivity
  simp only [K, mul_add]
  have : n / (c * B₁) = n * (1 / (c * B₁)) := by ring
  rw [this]
  nlinarith


end GaussianLean.Christoffel
