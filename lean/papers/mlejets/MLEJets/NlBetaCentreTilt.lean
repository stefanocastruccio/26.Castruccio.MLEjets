import MLEJets.NlBetaCentre

/-!
# The logarithmic moment with an exponential tilt: `∫ m_β² e^{δm_β} k dω ≤ CN^d` for `δ log N ≤ Λ`

Paper: `supp/part2.tex`, proof of `prop:nlkl`, *Envelopes and (ID2)*: `∫ r²dμ ≤ C(Q + 1)` by `lem:gdhs`(d). For the
field symbol `r = e^{s} − 1`, `s = v₀ + v₁(2L − λ)`, `|e^s − 1| ≤ |s|e^{|s|}` and `|s| ≤ |v₀| + M|v₁|m_β`, so
`r² ≤ e^{2|v₀|}(|v₀| + M|v₁|)²m_β²e^{2M|v₁|m_β}`. On the near region `|v₁| ≤ C/L`, `L = log N`, so the tilt
`e^{δm_β}`, `δ = 2M|v₁|`, has `δ log N ≤ Λ`; it is bounded by `e^{δ}N^δ ≤ e^{δ+Λ}` below `N` and grows only like
`((1+|ω|)/N)^δ` above `N`, which the noise bound `k ≤ A(1+|ω|)^{-2β}` absorbs.

* `tilt_density_le`: the pointwise bounds `k e^{δm_β} ≤ C'` and `k e^{δm_β} ≤ C'e^{-2β' t}`, `t = log((1+|ω|)/N)`,
  `2β' = β + d/2`, `δ ≤ β − d/2`;
* **`logEnv_sq_exp_moment`**: `∫ m_β² e^{δm_β} k dμ ≤ CN^d`, from `logEnv_sq_moment` applied to the tilted
  measure `k e^{δm_β} dμ` with exponent `β'`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean

section Tilt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

local notation "dE" => (Module.finrank ℝ E : ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The tilted density, pointwise**: with `t = log((1+|ω|)/N)`, `k ≤ C₀`, `k ≤ A(1+|ω|)^{-2β}`,
`A ≤ C_AN^{2β}`, `0 ≤ δ ≤ δ₀`, `δ ≤ 2β − b`, `δ log N ≤ Λ`:
`k e^{δm_β} ≤ e^{δ₀}max(C₀e^Λ, C_A)·min(1, e^{-bt})`. -/
lemma tilt_density_le {β b C₀ CA Λ δ₀ N A δ kω : ℝ} (hb : 0 ≤ b) (hC₀ : 0 ≤ C₀) (hCA : 0 ≤ CA) (hN : 1 ≤ N)
    (hA : A ≤ CA * N ^ (2 * β)) (hδ : 0 ≤ δ) (hδ₀ : δ ≤ δ₀) (hδb : δ ≤ 2 * β - b) (hΛ : δ * Real.log N ≤ Λ)
    (hk0 : 0 ≤ kω) (ω : E) (hkC : kω ≤ C₀) (hkA : kω ≤ A * (1 + ‖ω‖) ^ (-(2 * β))) :
    kω * Real.exp (δ * lamE N⁻¹ ω) ≤ Real.exp δ₀ * max (C₀ * Real.exp Λ) CA ∧
      kω * Real.exp (δ * lamE N⁻¹ ω) ≤
        Real.exp δ₀ * max (C₀ * Real.exp Λ) CA * Real.exp (-(b * Real.log ((1 + ‖ω‖) / N))) := by
  have hN0 : 0 < N := by linarith
  have hx : 0 < 1 + ‖ω‖ := by positivity
  set t := Real.log ((1 + ‖ω‖) / N) with ht
  have hlam : lamE N⁻¹ ω = 1 + |t| := lamE_inv_eq ω
  have hsplit : Real.exp (δ * lamE N⁻¹ ω) = Real.exp δ * Real.exp (δ * |t|) := by
    rw [hlam, ← Real.exp_add]; ring_nf
  have hM : 0 ≤ max (C₀ * Real.exp Λ) CA := le_max_of_le_right hCA
  have he : Real.exp δ ≤ Real.exp δ₀ := Real.exp_le_exp.2 hδ₀
  have htlog : t = Real.log (1 + ‖ω‖) - Real.log N := by rw [ht, Real.log_div hx.ne' hN0.ne']
  have hlx : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  -- the core bound `k e^{δ|t|} ≤ max(C₀e^Λ, C_A)·min(1, e^{-bt})`
  have hcore : kω * Real.exp (δ * |t|) ≤ max (C₀ * Real.exp Λ) CA ∧
      kω * Real.exp (δ * |t|) ≤ max (C₀ * Real.exp Λ) CA * Real.exp (-(b * t)) := by
    rcases le_total t 0 with h | h
    · -- below `N`: `e^{δ|t|} ≤ N^δ ≤ e^Λ`
      have h1 : δ * |t| ≤ Λ := by
        rw [abs_of_nonpos h]
        have : -t ≤ Real.log N := by rw [htlog]; linarith
        nlinarith
      have h2 : kω * Real.exp (δ * |t|) ≤ C₀ * Real.exp Λ :=
        mul_le_mul hkC (Real.exp_le_exp.2 h1) (Real.exp_pos _).le hC₀
      have h3 : 1 ≤ Real.exp (-(b * t)) := Real.one_le_exp (by nlinarith)
      refine ⟨h2.trans (le_max_left _ _), ?_⟩
      calc kω * Real.exp (δ * |t|) ≤ max (C₀ * Real.exp Λ) CA := h2.trans (le_max_left _ _)
        _ ≤ _ := le_mul_of_one_le_right hM h3
    · -- above `N`: `k ≤ C_Ae^{-2βt}`
      have hxr : (1 + ‖ω‖) ^ (-(2 * β)) = Real.exp (-(2 * β) * Real.log (1 + ‖ω‖)) := by
        rw [Real.rpow_def_of_pos hx]; ring_nf
      have hNr : N ^ (2 * β) = Real.exp (2 * β * Real.log N) := by
        rw [Real.rpow_def_of_pos hN0]; ring_nf
      have hk2 : kω ≤ CA * Real.exp (-(2 * β * t)) := by
        refine hkA.trans ?_
        have hxp : 0 ≤ (1 + ‖ω‖) ^ (-(2 * β)) := by positivity
        calc A * (1 + ‖ω‖) ^ (-(2 * β)) ≤ CA * N ^ (2 * β) * (1 + ‖ω‖) ^ (-(2 * β)) :=
              mul_le_mul_of_nonneg_right hA hxp
          _ = CA * Real.exp (-(2 * β * t)) := by
              rw [hNr, hxr, mul_assoc, ← Real.exp_add, htlog]; ring_nf
      have h4 : kω * Real.exp (δ * |t|) ≤ CA * Real.exp (-(b * t)) := by
        rw [abs_of_nonneg h]
        calc kω * Real.exp (δ * t) ≤ CA * Real.exp (-(2 * β * t)) * Real.exp (δ * t) :=
              mul_le_mul_of_nonneg_right hk2 (Real.exp_pos _).le
          _ = CA * Real.exp (-(2 * β * t) + δ * t) := by rw [mul_assoc, ← Real.exp_add]
          _ ≤ CA * Real.exp (-(b * t)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCA
              nlinarith
      have h5 : Real.exp (-(b * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      refine ⟨h4.trans ((mul_le_of_le_one_right hCA h5).trans (le_max_right _ _)), ?_⟩
      exact h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  rw [hsplit]
  have e : kω * (Real.exp δ * Real.exp (δ * |t|)) = Real.exp δ * (kω * Real.exp (δ * |t|)) := by ring
  rw [e]
  have hp := Real.exp_pos δ
  refine ⟨?_, ?_⟩
  · calc Real.exp δ * (kω * Real.exp (δ * |t|)) ≤ Real.exp δ * max (C₀ * Real.exp Λ) CA :=
          mul_le_mul_of_nonneg_left hcore.1 hp.le
      _ ≤ _ := mul_le_mul_of_nonneg_right he hM
  · calc Real.exp δ * (kω * Real.exp (δ * |t|)) ≤ Real.exp δ * (max (C₀ * Real.exp Λ) CA * Real.exp (-(b * t))) :=
          mul_le_mul_of_nonneg_left hcore.2 hp.le
      _ ≤ Real.exp δ₀ * (max (C₀ * Real.exp Λ) CA * Real.exp (-(b * t))) :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by ring

/-- **`∫ m_β² e^{δm_β} k dμ ≤ CN^d`** for a density `0 ≤ k ≤ C₀`, `k ≤ A(1+|ω|)^{-2β}`, `A ≤ C_AN^{2β}`,
`0 ≤ δ ≤ β − d/2` and `δ log N ≤ Λ`; `C` depends only on `β, C₀, C_A, Λ` and `μ`. -/
theorem logEnv_sq_exp_moment (hd : 1 ≤ Module.finrank ℝ E) {β C₀ CA Λ : ℝ} (hβ : dE < 2 * β) (hC₀ : 0 ≤ C₀)
    (hCA : 0 ≤ CA) :
    ∃ C : ℝ, ∀ (k : E → ℝ) (N A δ : ℝ), Measurable k → (∀ ω, 0 ≤ k ω) → 1 ≤ N → A ≤ CA * N ^ (2 * β) →
      0 ≤ δ → δ ≤ β - dE / 2 → δ * Real.log N ≤ Λ → (∀ ω, k ω ≤ C₀) →
      (∀ ω, k ω ≤ A * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 2 * Real.exp (δ * lamE N⁻¹ ω) * k ω) ∂μ ≤
        ENNReal.ofReal (C * N ^ dE) := by
  set b : ℝ := β + dE / 2 with hbdef
  set δ₀ : ℝ := β - dE / 2
  set C' : ℝ := Real.exp δ₀ * max (C₀ * Real.exp Λ) CA
  have hdE : (0 : ℝ) ≤ dE := Nat.cast_nonneg _
  have hb0 : 0 ≤ b := by simp only [b]; linarith
  have hC' : 0 ≤ C' := mul_nonneg (Real.exp_pos _).le (le_max_of_le_right hCA)
  have hβ' : dE < 2 * (b / 2) := by simp only [b]; linarith
  obtain ⟨C, hC⟩ := logEnv_sq_moment μ hd hβ' hC' hC'
  refine ⟨C, fun k N A δ hkm hk0 hN hA hδ hδ₀ hΛ hkC hkA => ?_⟩
  have hN0 : 0 < N := by linarith
  have hδb : δ ≤ 2 * β - b := by simp only [b]; linarith
  have hlm : Measurable fun ω : E => lamE N⁻¹ ω := by
    have := (continuous_lamE_sq (E := E) (inv_pos.2 hN0)).measurable
    have h2 : (fun ω : E => lamE N⁻¹ ω) = fun ω => Real.sqrt (lamE N⁻¹ ω ^ 2) := by
      funext ω; rw [Real.sqrt_sq (by linarith [one_le_lamE N⁻¹ ω])]
    rw [h2]; exact this.sqrt
  set w : E → ℝ := fun ω => k ω * Real.exp (δ * lamE N⁻¹ ω)
  have hwm : Measurable w := hkm.mul ((hlm.const_mul δ).exp)
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω => mul_nonneg (hk0 ω) (Real.exp_pos _).le
  have hpt := fun ω : E => tilt_density_le hb0 hC₀ hCA hN hA hδ hδ₀ hδb hΛ (hk0 ω) ω (hkC ω) (hkA ω)
  set μT := μ.withDensity fun ω => ENNReal.ofReal (w ω)
  have hlo : ∀ S, MeasurableSet S → μT S ≤ ENNReal.ofReal C' * μ S := fun S hS => by
    rw [withDensity_apply _ hS]
    calc ∫⁻ ω in S, ENNReal.ofReal (w ω) ∂μ ≤ ∫⁻ ω in S, ENNReal.ofReal C' ∂μ :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω).1
      _ = _ := setLIntegral_const _ _
  have hhi : ∀ S, MeasurableSet S → μT S ≤
      ∫⁻ ω in S, ENNReal.ofReal (C' * N ^ (2 * (b / 2)) * (1 + ‖ω‖) ^ (-(2 * (b / 2)))) ∂μ := fun S hS => by
    rw [withDensity_apply _ hS]
    refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ((hpt ω).2.trans (le_of_eq ?_))
    have hx : 0 < 1 + ‖ω‖ := by positivity
    rw [show 2 * (b / 2) = b by ring, Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hx, Real.log_div hx.ne' hN0.ne']
    have e : Real.exp (-(b * (Real.log (1 + ‖ω‖) - Real.log N))) =
        Real.exp (Real.log N * b) * Real.exp (Real.log (1 + ‖ω‖) * -b) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]; simp only [C']; ring
  have hmom := hC μT N (C' * N ^ (2 * (b / 2))) hN le_rfl hlo hhi
  refine le_trans (le_of_eq ?_) hmom
  rw [lintegral_withDensity_eq_lintegral_mul₀ (f := fun ω => ENNReal.ofReal (w ω))
    (ENNReal.measurable_ofReal.comp hwm).aemeasurable (g := fun ω => ENNReal.ofReal (lamE N⁻¹ ω ^ 2))
    (ENNReal.measurable_ofReal.comp (hlm.pow_const 2)).aemeasurable]
  refine lintegral_congr fun ω => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hw0 ω)]
  congr 1
  simp only [w]; ring

end Tilt

end MLEJets.NlBeta
