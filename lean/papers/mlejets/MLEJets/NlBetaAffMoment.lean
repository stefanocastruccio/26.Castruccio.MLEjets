import MLEJets.NlBetaCentre

/-!
# Moments of the logarithmic envelope against a density (`prop:nlbeta`(b), the `L²`/(V3) field integrals)

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b): "`Δ²∫m_β² min{C₀, nf₀/σ²} ≲ N^{-d}·N^d`" and
"`Δ⁴∫m_β⁴ min{…} ≲ N^{-2d}·N^d log²N → 0`".

General statements (any finite-dimensional `E` with an additive Haar measure):
* **`logEnv_four_moment`**: the fourth-moment analogue of `logEnv_sq_moment`,
  `∫ m_β⁴ dμ_T ≤ C(2 + log N)²N^d` (on `|ω| ≤ N`, `m_β ≤ 2 + log N`; the high part via `quorders_moment`, `k = 4`);
* **`logEnv_moments_density`**: both moments for `μ_T = W·μ` with `0 ≤ W ≤ C₀` and `W ≤ C_A N^{2β}(1+|ω|)^{-2β}`;
* **`eventually_mul_log_le_one`**, **`tendsto_two_add_log_sq_div`**: the scalar orders used with them.

Reuse: `logEnv_sq_moment`, `quorders_moment`, `intS_one`, `lamE_le_ball`, `lintegral_tail_rpow_le`,
`tendsto_pow_log_div_mul_add_atTop`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean

section Moment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

local notation "dE" => (Module.finrank ℝ E : ℝ)

/-- **`∫ m_β⁴ dμ_T ≤ C(2 + log N)²N^d`** under the hypotheses of `logEnv_sq_moment`. -/
theorem logEnv_four_moment (hd : 1 ≤ Module.finrank ℝ E) {β₀ C₀ CA : ℝ} (hβ : dE < 2 * β₀) (hC₀ : 0 ≤ C₀)
    (hCA : 0 ≤ CA) :
    ∃ C : ℝ, ∀ (μT : Measure E) (N A : ℝ), 1 ≤ N → A ≤ CA * N ^ (2 * β₀) →
      (∀ S, MeasurableSet S → μT S ≤ ENNReal.ofReal C₀ * μ S) →
      (∀ S, MeasurableSet S → μT S ≤ ∫⁻ ω in S, ENNReal.ofReal (A * (1 + ‖ω‖) ^ (-(2 * β₀))) ∂μ) →
      ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 4) ∂μT ≤ ENNReal.ofReal (C * (2 + Real.log N) ^ 2 * N ^ dE) := by
  have hdE : (0 : ℝ) < dE := by exact_mod_cast hd
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set V := μ.real (ball (0 : E) 1)
  set Cm := CA * (dE * V / (2 * β₀ - dE))
  set Clow := C₀ * intSConst μ 1
  have hClow : 0 ≤ Clow := mul_nonneg hC₀ (by
    unfold intSConst
    exact setIntegral_nonneg measurableSet_closedBall fun w _ => by positivity)
  set S4 := ∑' j : ℕ, ((j : ℝ) + 1) ^ 4 * ((2 : ℝ) ^ (dE - 2 * β₀)) ^ j
  have hS4 : 0 ≤ S4 := tsum_nonneg fun j => by positivity
  refine ⟨Clow + 3 ^ 4 * Cm * S4, fun μT N A hN hA hlo hhi => ?_⟩
  have hN0 : 0 < N := by linarith
  have hNd : 1 ≤ N ^ dE := Real.one_le_rpow hN hdE.le
  have hroot : (N ^ dE) ^ (1 / dE) = N := by
    rw [← Real.rpow_mul hN0.le, mul_one_div_cancel hdE.ne', Real.rpow_one]
  have hV : 0 ≤ V := measureReal_nonneg
  have hCm : 0 ≤ Cm := mul_nonneg hCA (div_nonneg (mul_nonneg hdE.le hV) (by linarith))
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  set Λ := (2 + Real.log N) ^ 2
  have hΛ1 : 1 ≤ Λ := by simp only [Λ]; nlinarith
  have hint : ∫ ω in closedBall (0 : E) N, lamE N⁻¹ ω ^ 2 ∂μ ≤ intSConst μ 1 * N ^ dE := by
    have h := (intS_one μ hd one_pos (inv_pos.2 hN0) (inv_le_one_of_one_le₀ hN) (S := closedBall (0 : E) N)
      measurableSet_closedBall (by rw [one_div, inv_inv]) (by rw [one_div, inv_inv])).2
    rw [inv_pow, inv_inv] at h
    simpa [Real.rpow_natCast] using h
  have hmeas2 : Measurable fun ω : E => ENNReal.ofReal (lamE N⁻¹ ω ^ 2) :=
    ENNReal.measurable_ofReal.comp (continuous_lamE_sq (inv_pos.2 hN0)).measurable
  have hlow2 : ∫⁻ ω in closedBall (0 : E) N, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT ≤
      ENNReal.ofReal (Clow * N ^ dE) := by
    have hle : μT.restrict (closedBall (0 : E) N) ≤ ENNReal.ofReal C₀ • μ.restrict (closedBall (0 : E) N) := by
      refine Measure.le_iff.2 fun S hS => ?_
      rw [Measure.restrict_apply hS, smul_apply, Measure.restrict_apply hS, smul_eq_mul]
      exact hlo _ (hS.inter measurableSet_closedBall)
    calc ∫⁻ ω in closedBall (0 : E) N, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT
        ≤ ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂(ENNReal.ofReal C₀ • μ.restrict (closedBall (0 : E) N)) :=
          lintegral_mono' hle le_rfl
      _ = ENNReal.ofReal C₀ * ∫⁻ ω in closedBall (0 : E) N, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μ :=
          lintegral_smul_measure _ _
      _ = ENNReal.ofReal C₀ * ENNReal.ofReal (∫ ω in closedBall (0 : E) N, lamE N⁻¹ ω ^ 2 ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_lamE_sq μ (inv_pos.2 hN0) N)
            (Eventually.of_forall fun ω => sq_nonneg _)]
      _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (intSConst μ 1 * N ^ dE) := by gcongr
      _ = ENNReal.ofReal (Clow * N ^ dE) := by
          rw [← ENNReal.ofReal_mul hC₀]; congr 1; simp only [Clow]; ring
  -- on `|ω| ≤ N`: `m_β ≤ 2 + log N`, so `m_β⁴ ≤ (2 + log N)²m_β²`
  have hlow : ∫⁻ ω in {ω : E | ‖ω‖ ≤ (N ^ dE) ^ (1 / dE)},
      ENNReal.ofReal (MLEJets.Part1Partials.mBeta (N ^ dE) dE ω ^ 4) ∂μT ≤ ENNReal.ofReal (Clow * Λ * N ^ dE) := by
    have hset : {ω : E | ‖ω‖ ≤ (N ^ dE) ^ (1 / dE)} = closedBall (0 : E) N := by
      rw [hroot]; ext ω; simp
    simp_rw [hset, mBeta_pow_eq hdE hN0]
    have hpt : ∀ ω ∈ closedBall (0 : E) N, ENNReal.ofReal (lamE N⁻¹ ω ^ 4) ≤
        ENNReal.ofReal Λ * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) := fun ω hω => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hω' : ‖ω‖ ≤ 1 / N⁻¹ := by rw [one_div, inv_inv]; simpa using hω
      have hb := lamE_le_ball (inv_pos.2 hN0) (inv_le_one_of_one_le₀ hN) zero_le_one hω'
      rw [one_div, inv_inv] at hb
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      norm_num at hb
      have h1 := one_le_lamE N⁻¹ ω
      have hb' : lamE N⁻¹ ω ≤ 2 + Real.log N := by linarith
      have hsq : lamE N⁻¹ ω ^ 2 ≤ Λ := by
        simp only [Λ]; exact pow_le_pow_left₀ (by linarith) hb' 2
      have : lamE N⁻¹ ω ^ 4 = lamE N⁻¹ ω ^ 2 * lamE N⁻¹ ω ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc ∫⁻ ω in closedBall (0 : E) N, ENNReal.ofReal (lamE N⁻¹ ω ^ 4) ∂μT
        ≤ ∫⁻ ω in closedBall (0 : E) N, ENNReal.ofReal Λ * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT :=
          setLIntegral_mono (measurable_const.mul hmeas2) hpt
      _ = ENNReal.ofReal Λ * ∫⁻ ω in closedBall (0 : E) N, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT :=
          lintegral_const_mul _ hmeas2
      _ ≤ ENNReal.ofReal Λ * ENNReal.ofReal (Clow * N ^ dE) := by gcongr
      _ = ENNReal.ofReal (Clow * Λ * N ^ dE) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hmass : ∀ M : ℝ, 1 ≤ M → μT {ω | M * (N ^ dE) ^ (1 / dE) < ‖ω‖} ≤
      ENNReal.ofReal (Cm * M ^ (dE - 2 * β₀) * N ^ dE) := by
    intro M hM
    rw [hroot]
    have hMN : 0 < M * N := by positivity
    refine (hhi _ (measurableSet_lt measurable_const measurable_norm)).trans ?_
    have hA0 : A ≤ max A 0 := le_max_left _ _
    calc ∫⁻ ω in {ω : E | M * N < ‖ω‖}, ENNReal.ofReal (A * (1 + ‖ω‖) ^ (-(2 * β₀))) ∂μ
        ≤ ∫⁻ ω in {ω : E | M * N < ‖ω‖}, ENNReal.ofReal (max A 0) * ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * β₀))) ∂μ := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (le_max_right _ _)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA0 (by positivity))
      _ = ENNReal.ofReal (max A 0) * ∫⁻ ω in {ω : E | M * N < ‖ω‖}, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * β₀))) ∂μ :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            ((measurable_const.add measurable_norm).pow_const _))
      _ ≤ ENNReal.ofReal (max A 0) * ENNReal.ofReal (dE * V * ((M * N) ^ (dE - 2 * β₀) / (2 * β₀ - dE))) := by
          gcongr; exact lintegral_tail_rpow_le μ hβ hMN
      _ = ENNReal.ofReal (max A 0 * (dE * V * ((M * N) ^ (dE - 2 * β₀) / (2 * β₀ - dE)))) :=
          (ENNReal.ofReal_mul (le_max_right _ _)).symm
      _ ≤ ENNReal.ofReal (Cm * M ^ (dE - 2 * β₀) * N ^ dE) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hmax : max A 0 ≤ CA * N ^ (2 * β₀) := max_le hA (by positivity)
          have hpos : 0 ≤ dE * V * ((M * N) ^ (dE - 2 * β₀) / (2 * β₀ - dE)) :=
            mul_nonneg (mul_nonneg hdE.le hV) (div_nonneg (by positivity) (by linarith))
          calc max A 0 * (dE * V * ((M * N) ^ (dE - 2 * β₀) / (2 * β₀ - dE)))
              ≤ CA * N ^ (2 * β₀) * (dE * V * ((M * N) ^ (dE - 2 * β₀) / (2 * β₀ - dE))) :=
                mul_le_mul_of_nonneg_right hmax hpos
            _ = Cm * M ^ (dE - 2 * β₀) * (N ^ (2 * β₀) * N ^ (dE - 2 * β₀)) := by
                rw [Real.mul_rpow (by linarith) hN0.le]; simp only [Cm]; ring
            _ = Cm * M ^ (dE - 2 * β₀) * N ^ dE := by
                rw [← Real.rpow_add hN0]; congr 2; ring
  have hlow' : ∫⁻ ω in {ω : E | ‖ω‖ ≤ (N ^ dE) ^ (1 / dE)},
      ENNReal.ofReal (MLEJets.Part1Partials.mBeta (N ^ dE) dE ω ^ 4) ∂μT ≤
        ENNReal.ofReal ((Clow * Λ) * N ^ dE) := hlow
  have hmom := MLEJets.Part1Partials.quorders_moment (C := Cm) (Clow := Clow * Λ) μT 4 hNd hdE hβ hCm
    (by positivity) hmass hlow'
  simp_rw [mBeta_pow_eq hdE hN0] at hmom
  refine hmom.trans (ENNReal.ofReal_le_ofReal ?_)
  have hX : 0 ≤ 3 ^ 4 * Cm * S4 := by positivity
  have hNd0 : 0 ≤ N ^ dE := by positivity
  have : (Clow * Λ + 3 ^ 4 * Cm * S4) ≤ (Clow + 3 ^ 4 * Cm * S4) * Λ := by nlinarith
  exact mul_le_mul_of_nonneg_right this hNd0

/-- **Both moments against a density**: for `0 ≤ W ≤ C₀` and `W ≤ C_A N^{2β}(1+|ω|)^{-2β}` (`d < 2β`, `N ≥ 1`),
`∫ m_β² W ≤ CN^d` and `∫ m_β⁴ W ≤ C(2 + log N)²N^d` (lower integrals). -/
theorem logEnv_moments_density (hd : 1 ≤ Module.finrank ℝ E) {β C₀ CA : ℝ} (hβ : dE < 2 * β) (hC₀ : 0 ≤ C₀)
    (hCA : 0 ≤ CA) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℝ) (W : E → ℝ), 1 ≤ N → Measurable W → (∀ ω, 0 ≤ W ω) → (∀ ω, W ω ≤ C₀) →
      (∀ ω, W ω ≤ CA * N ^ (2 * β) * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 2 * W ω) ∂μ ≤ ENNReal.ofReal (C * N ^ dE) ∧
      ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 4 * W ω) ∂μ ≤ ENNReal.ofReal (C * (2 + Real.log N) ^ 2 * N ^ dE) := by
  obtain ⟨C2, hC2⟩ := logEnv_sq_moment μ hd hβ hC₀ hCA
  obtain ⟨C4, hC4⟩ := logEnv_four_moment μ hd hβ hC₀ hCA
  refine ⟨max (max C2 C4) 0, le_max_right _ _, fun N W hN hWm hW0 hWC hWA => ?_⟩
  have hN0 : 0 < N := by linarith
  set μT := μ.withDensity fun ω => ENNReal.ofReal (W ω)
  have hfm : Measurable fun ω => ENNReal.ofReal (W ω) := ENNReal.measurable_ofReal.comp hWm
  have hlo : ∀ S, MeasurableSet S → μT S ≤ ENNReal.ofReal C₀ * μ S := fun S hS => by
    rw [withDensity_apply _ hS, ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun ω _ => ENNReal.ofReal_le_ofReal (hWC ω)
  have hhi : ∀ S, MeasurableSet S → μT S ≤
      ∫⁻ ω in S, ENNReal.ofReal (CA * N ^ (2 * β) * (1 + ‖ω‖) ^ (-(2 * β))) ∂μ := fun S hS => by
    rw [withDensity_apply _ hS]
    exact setLIntegral_mono (by fun_prop : Measurable fun ω : E =>
      ENNReal.ofReal (CA * N ^ (2 * β) * (1 + ‖ω‖) ^ (-(2 * β)))) fun ω _ => ENNReal.ofReal_le_ofReal (hWA ω)
  have hconv : ∀ k : ℕ, Continuous (fun ω : E => lamE N⁻¹ ω ^ k) → ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ k * W ω) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ k) ∂μT := fun k hk => by
    rw [lintegral_withDensity_eq_lintegral_mul μ hfm (g := fun ω => ENNReal.ofReal (lamE N⁻¹ ω ^ k))
      (ENNReal.measurable_ofReal.comp hk.measurable)]
    refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hW0 ω), mul_comm]
  have hcont : ∀ k : ℕ, Continuous (fun ω : E => lamE N⁻¹ ω ^ k) := fun k => by
    unfold lamE
    have : ∀ ω : E, N⁻¹ * (1 + ‖ω‖) ≠ 0 := fun ω => by positivity
    fun_prop (disch := exact this _)
  have hNd : 0 ≤ N ^ dE := by positivity
  have hlog : 0 ≤ (2 + Real.log N) ^ 2 := sq_nonneg _
  constructor
  · rw [hconv 2 (hcont 2)]
    refine (hC2 μT N _ hN le_rfl hlo hhi).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hNd
  · rw [hconv 4 (hcont 4)]
    refine (hC4 μT N _ hN le_rfl hlo hhi).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hlog) hNd
    exact (le_max_right _ _).trans (le_max_left _ _)

end Moment

/-! ### Scalar orders -/

/-- If `ε ≥ 0`, `ε² ≤ Δ` and `Δ²N^d ≤ C` with `N → ∞`, `d ≥ 1`, then eventually `ε·log(1+N) ≤ 1`. -/
theorem eventually_mul_log_le_one {d : ℕ} (hd : 1 ≤ d) {N ε Δ : ℕ → ℝ} {C : ℝ} (hN : Tendsto N atTop atTop)
    (hε0 : ∀ n, 0 ≤ ε n) (hεΔ : ∀ n, ε n ^ 2 ≤ Δ n) (hΔ : ∀ᶠ n in atTop, Δ n ^ 2 * N n ^ d ≤ C) :
    ∀ᶠ n in atTop, ε n * Real.log (1 + N n) ≤ 1 := by
  have hg : Tendsto (fun x : ℝ => Real.log x ^ 4 / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
  have hT : Tendsto (fun n => 1 + N n) atTop atTop := tendsto_atTop_add_const_left _ _ hN
  have hlim : Tendsto (fun n => (2 * max C 0) * (Real.log (1 + N n) ^ 4 / (1 * (1 + N n) + 0))) atTop (𝓝 0) := by
    simpa using (hg.comp hT).const_mul (2 * max C 0)
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one), hΔ, hN.eventually_ge_atTop 1] with n hn hΔn hN1
  have hN0 : 0 < N n := by linarith
  have hl : 0 ≤ Real.log (1 + N n) := Real.log_nonneg (by linarith)
  have hε4 : ε n ^ 4 ≤ Δ n ^ 2 := by
    have : ε n ^ 4 = (ε n ^ 2) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ (sq_nonneg _) (hεΔ n) 2
  have hNd : N n ≤ N n ^ d := by
    calc N n = N n ^ 1 := (pow_one _).symm
      _ ≤ N n ^ d := pow_le_pow_right₀ hN1 hd
  have hΔ2 : Δ n ^ 2 ≤ max C 0 / N n := by
    rw [le_div_iff₀ hN0]
    calc Δ n ^ 2 * N n ≤ Δ n ^ 2 * N n ^ d := mul_le_mul_of_nonneg_left hNd (sq_nonneg _)
      _ ≤ C := hΔn
      _ ≤ max C 0 := le_max_left _ _
  have hinv : 1 / N n ≤ 2 / (1 + N n) := by
    rw [div_le_div_iff₀ hN0 (by linarith)]; linarith
  have h4 : (ε n * Real.log (1 + N n)) ^ 4 < 1 := by
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    calc (ε n * Real.log (1 + N n)) ^ 4 = ε n ^ 4 * Real.log (1 + N n) ^ 4 := by ring
      _ ≤ (max C 0 / N n) * Real.log (1 + N n) ^ 4 :=
          mul_le_mul_of_nonneg_right (hε4.trans hΔ2) (by positivity)
      _ = max C 0 * (1 / N n) * Real.log (1 + N n) ^ 4 := by ring
      _ ≤ max C 0 * (2 / (1 + N n)) * Real.log (1 + N n) ^ 4 := by gcongr
      _ = (2 * max C 0) * (Real.log (1 + N n) ^ 4 / (1 * (1 + N n) + 0)) := by ring
      _ < 1 := hn
  have h0 : 0 ≤ ε n * Real.log (1 + N n) := mul_nonneg (hε0 n) hl
  by_contra hc
  push Not at hc
  have : 1 ≤ (ε n * Real.log (1 + N n)) ^ 4 := one_le_pow₀ hc.le
  linarith

/-- `(2 + log N)²/N → 0` as `N → ∞`. -/
theorem tendsto_two_add_log_sq_div : Tendsto (fun x : ℝ => (2 + Real.log x) ^ 2 / x) atTop (𝓝 0) := by
  have h0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hsum := ((h0.const_mul 4).add (h1.const_mul 4)).add h2
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun x => ?_)
  simp only [one_mul, add_zero, pow_zero, pow_one]
  ring

end MLEJets.NlBeta
