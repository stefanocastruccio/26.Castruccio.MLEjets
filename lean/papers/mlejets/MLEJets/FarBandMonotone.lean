import GaussianLean.Lattice.AnnulusCells

/-!
# The band condition `eq:far-bandK` for radially monotone log-ratios (FR3 of `cor:far`)

Paper: `supp/tool_far.tex`, `eq:far-bandK` in (FR3) of the proof of `cor:far`: `K^{-d}∫_{K/2≤|ω|≤K} min{x², 1} ≥ c_b/L²`
for the log-ratio `x = log(f_θ/f₀)` of a far parameter. General: if on the band `x(ω) = α + βψ(|ω|)` with `ψ`
nondecreasing and `ψ(r₂) - ψ(r₁) ≥ δ₀` for an inner sub-annulus `[r₀, r₁]` and an outer one `[r₂, r₃]`, then `|x| ≥
|β|δ₀/2` on all of one of them (radial monotonicity), so the band integral of `min{x², 1}` is at least
`min{(βδ₀/2)², 1}·min(vol inner, vol outer)`.

* `band_min_sq_lower_monotone`: the bound above (any measure finite on compacts).
* `volume_real_closedAnnulus`: `vol{r₁ ≤ |ω| ≤ r₂} = (r₂^d - r₁^d)|B₁|` (additive Haar measure, `0 ≤ r₁ ≤ r₂`).
* `log_add_sq_gap`: `log(a + r₂²) - log(a + r₁²) ≥ log(3/2)` if `0 ≤ a ≤ r₁²`, `2r₁² ≤ r₂²` (the affine-link symbol
  `ψ(r) = log(a + r²)`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Set Metric

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- **`eq:far-bandK` for radially monotone log-ratios.** -/
theorem band_min_sq_lower_monotone (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {x : E → ℝ} (hx : Measurable x)
    {α β δ₀ r₀ r₁ r₂ r₃ : ℝ} {ψ : ℝ → ℝ} (hxψ : ∀ ω ∈ (closedAnnulus r₀ r₃ : Set E), x ω = α + β * ψ ‖ω‖)
    (hψ : MonotoneOn ψ (Icc r₀ r₃)) (h01 : r₀ ≤ r₁) (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃) (hδ : δ₀ ≤ ψ r₂ - ψ r₁)
    (hδ0 : 0 ≤ δ₀) :
    min ((β * δ₀ / 2) ^ 2) 1 * min (μ.real (closedAnnulus r₀ r₁ : Set E)) (μ.real (closedAnnulus r₂ r₃ : Set E)) ≤
      ∫ ω in (closedAnnulus r₀ r₃ : Set E), min (x ω ^ 2) 1 ∂μ := by
  set A : Set E := closedAnnulus r₀ r₃
  set A₁ : Set E := closedAnnulus r₀ r₁
  set A₂ : Set E := closedAnnulus r₂ r₃
  set m : ℝ := |β| * δ₀ / 2
  set c : ℝ := min ((β * δ₀ / 2) ^ 2) 1
  set g : E → ℝ := fun ω => min (x ω ^ 2) 1
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => le_min (sq_nonneg _) zero_le_one
  have hgm : Measurable g := (hx.pow_const 2).min measurable_const
  have hA1 : A₁ ⊆ A := fun ω hω => ⟨hω.1, hω.2.trans (h12.trans h23)⟩
  have hA2 : A₂ ⊆ A := fun ω hω => ⟨h01.trans (h12.trans hω.1), hω.2⟩
  have hint : IntegrableOn g A μ := by
    refine Measure.integrableOn_of_bounded (M := 1) (closedAnnulus_isCompact r₀ r₃).measure_lt_top.ne
      hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 ω)]
    exact min_le_right _ _
  have hc : ∀ ω, m ≤ |x ω| → c ≤ g ω := fun ω h => by
    have hm0 : 0 ≤ m := by positivity
    have h2 : (β * δ₀ / 2) ^ 2 ≤ x ω ^ 2 := by
      have : (β * δ₀ / 2) ^ 2 = m ^ 2 := by
        simp only [m]; rw [mul_div_assoc, mul_div_assoc, mul_pow, mul_pow, sq_abs]
      rw [this, ← sq_abs (x ω)]
      exact pow_le_pow_left₀ hm0 h 2
    exact min_le_min h2 le_rfl
  have key : (∀ ω ∈ A₁, m ≤ |x ω|) ∨ (∀ ω ∈ A₂, m ≤ |x ω|) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨ω₁, h1, hx1⟩, ⟨ω₂, h2, hx2⟩⟩ := hcon
    have hI1 : ‖ω₁‖ ∈ Icc r₀ r₃ := ⟨h1.1, h1.2.trans (h12.trans h23)⟩
    have hI2 : ‖ω₂‖ ∈ Icc r₀ r₃ := ⟨h01.trans (h12.trans h2.1), h2.2⟩
    have hr1 : r₁ ∈ Icc r₀ r₃ := ⟨h01, h12.trans h23⟩
    have hr2 : r₂ ∈ Icc r₀ r₃ := ⟨h01.trans h12, h23⟩
    have e1 := hψ hI1 hr1 h1.2
    have e2 := hψ hr2 hI2 h2.1
    have hdiff : δ₀ ≤ ψ ‖ω₂‖ - ψ ‖ω₁‖ := by linarith
    have hxd : x ω₂ - x ω₁ = β * (ψ ‖ω₂‖ - ψ ‖ω₁‖) := by
      rw [hxψ ω₂ (hA2 h2), hxψ ω₁ (hA1 h1)]; ring
    have hab : |β| * δ₀ ≤ |x ω₂ - x ω₁| := by
      rw [hxd, abs_mul, abs_of_nonneg (hδ0.trans hdiff)]
      exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg β)
    have htri : |x ω₂ - x ω₁| ≤ |x ω₂| + |x ω₁| := abs_sub _ _
    simp only [m] at hx1 hx2
    linarith
  have hlow : ∀ (B : Set E), B ⊆ A → MeasurableSet B → (∀ ω ∈ B, m ≤ |x ω|) →
      c * μ.real B ≤ ∫ ω in A, g ω ∂μ := by
    intro B hBA hBm hB
    have hBfin : μ B ≠ ⊤ := (measure_mono hBA).trans_lt (closedAnnulus_isCompact r₀ r₃).measure_lt_top |>.ne
    calc c * μ.real B = ∫ _ in B, c ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in B, g ω ∂μ := by
          refine setIntegral_mono_on (integrableOn_const hBfin) (hint.mono_set hBA) hBm fun ω hω => hc ω (hB ω hω)
      _ ≤ ∫ ω in A, g ω ∂μ :=
          setIntegral_mono_set hint (Filter.Eventually.of_forall fun ω => hg0 ω) (Filter.Eventually.of_forall hBA)
  have hc0 : 0 ≤ c := le_min (sq_nonneg _) zero_le_one
  rcases key with h | h
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hc0).trans
      (hlow A₁ hA1 (closedAnnulus_measurableSet _ _) h)
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hc0).trans
      (hlow A₂ hA2 (closedAnnulus_measurableSet _ _) h)

/-- `vol{r₁ ≤ |ω| ≤ r₂} = (r₂^d - r₁^d)|B₁|` for an additive Haar measure, `0 ≤ r₁ ≤ r₂`. -/
theorem volume_real_closedAnnulus [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁)
    (h12 : r₁ ≤ r₂) :
    μ.real (closedAnnulus r₁ r₂ : Set E) =
      (r₂ ^ Module.finrank ℝ E - r₁ ^ Module.finrank ℝ E) * μ.real (ball (0 : E) 1) := by
  have he : (closedAnnulus r₁ r₂ : Set E) = closedBall 0 r₂ \ ball 0 r₁ := by
    ext ω; simp [closedAnnulus, mem_closedBall, mem_ball, dist_zero_right, and_comm]
  have hsub : ball (0 : E) r₁ ⊆ closedBall 0 r₂ := ball_subset_closedBall.trans (closedBall_subset_closedBall h12)
  rw [he, measureReal_sdiff hsub measurableSet_ball measure_closedBall_lt_top.ne,
    Measure.real, Measure.real, Measure.addHaar_closedBall μ 0 (h0.trans h12), Measure.addHaar_ball μ 0 h0,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (h0.trans h12) _),
    ENNReal.toReal_ofReal (pow_nonneg h0 _), ← Measure.real]
  ring

/-- `log(a + r₂²) - log(a + r₁²) ≥ log(3/2)` if `0 ≤ a ≤ r₁²`, `2r₁² ≤ r₂²`, `r₁ ≠ 0`. -/
theorem log_add_sq_gap {a r₁ r₂ : ℝ} (ha : 0 ≤ a) (har : a ≤ r₁ ^ 2) (hr : 2 * r₁ ^ 2 ≤ r₂ ^ 2) (hr1 : 0 < r₁ ^ 2) :
    Real.log (3 / 2) ≤ Real.log (a + r₂ ^ 2) - Real.log (a + r₁ ^ 2) := by
  have h1 : 0 < a + r₁ ^ 2 := by linarith
  rw [← Real.log_div (by linarith) h1.ne']
  refine Real.log_le_log (by norm_num) ?_
  rw [le_div_iff₀ h1]
  nlinarith

end Band

end GaussianLean
