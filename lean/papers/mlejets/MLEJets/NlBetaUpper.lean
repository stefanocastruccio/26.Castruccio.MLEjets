import MLEJets.NlBetaFamily
import GaussianLean.Traces.NoisyDesignChristoffel
import GaussianLean.Traces.DesignMeasureChristoffel

/-!
# `prop:nlbeta`(a), upper bounds: `I_{n,ββ} ≤ CN_n^d` and `I_{n,τ^cτ^c} ≤ CN_n^d` on the noisy model

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a):

> "*Upper bounds.* By Lemma `gd-lem:bessel`(c), `eq:tr-noisyk` and `|s_β^c| ≤ Cm_β` (Assumption F(i)),
> `I_{n,ββ} ≤ C∫m_β² min{1, n(1+|ω|)^{-2β₀}} ≤ CN_n^d`, and `I_{n,τ^cτ^c} ≤ ½μ^ε_T(ℝ^d) ≤ CN_n^d`."

On `NlBetaFamily.noisyCov` centred at `Lₙ = log N_n`, `N_n = K_n^{1/(2β₀)}` (`K_n` observations, locations in a
bounded set):

* `noisy_dF_div`: `Δₙₐ⁻¹∂_{u_a}f = Dℓ₀(uncentreCLM_{Lₙ}eₐ)·f₀`; `centred_symb_β`: `= (s_β + 2Lₙ)f₀` for `β`;
  `centred_symb_τ`: `= f₀` for `τ`.
* `ratio0`: the ratio bound of `ass:tr-density`(i) at the truth (Peetre).
* **`info_upper_env`**: for every jet coordinate whose centred symbol has `|s^c| ≤ B m_β`,
  `m_β = 1 + |log{(1+|ω|)/N_n}|`, `I_{n,aa} ≤ B²CN_n^d` (`info_le_integral_L2`, `eq:tr-noisyk` through
  `gramDensEps_le_christDens`, `christDens_le` and `gramDensEps_le_noise`, then `logEnv_sq_moment`).
* **`info_β_upper`**, **`info_τ_upper`**: the two upper bounds of `prop:nlbeta`(a).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module
open MLEJets.Bridge GaussianLean.Skeleton
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- `f₀ = exp ℓ_{ϑ₀,η₀}`. -/
def f0 (ω : E) : ℝ := Real.exp (P.ℓ P.ϑ0 P.η0 ω)

lemma f0_meas : Measurable P.f0 := Real.measurable_exp.comp (P.meas _ _)

/-- **The ratio bound at the truth** (`ass:tr-density`(i)): `f₀(ω) ≤ (C₀/c₀)(1+|ζ|)^{2β₀}f₀(ω−ζ)`. -/
lemma ratio0 (ω ζ : E) : P.f0 ω ≤ P.C0 / P.c0 * (1 + ‖ζ‖) ^ (2 * P.β0) * P.f0 (ω - ζ) := by
  have hs : 0 ≤ 2 * P.β0 := (Nat.cast_nonneg d).trans P.dim_lt.le
  have hp := GaussianLean.peetre_rpow ω (ω - ζ) hs
  rw [sub_sub_cancel] at hp
  have hlo := P.lo (ω - ζ)
  have hc := P.c0_pos
  have hC := P.C0_pos
  calc P.f0 ω ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0)) := P.hi ω
    _ ≤ P.C0 * ((1 + ‖ζ‖) ^ (2 * P.β0) * (1 + ‖ω - ζ‖) ^ (-(2 * P.β0))) :=
        mul_le_mul_of_nonneg_left hp hC.le
    _ = P.C0 / P.c0 * (1 + ‖ζ‖) ^ (2 * P.β0) * (P.c0 * (1 + ‖ω - ζ‖) ^ (-(2 * P.β0))) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

lemma noisy_F_zero (n : ℕ) : (P.noisyCov L K xd Δ hΔ σ0sq hσ).F n 0 (P.noisyCov L K xd Δ hΔ σ0sq hσ).η0 = P.f0 := by
  funext ω; show Real.exp (P.ℓ (P.cpt L Δ n 0) P.η0 ω) = _; rw [P.cpt_zero]; rfl

/-- `Δₙₐ⁻¹∂_{u_a}f = Dℓ₀(uncentreCLM_{Lₙ}eₐ)·f₀` for a jet coordinate. -/
lemma noisy_dF_div (n : ℕ) (a : Fin q) (ω : E) :
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Δ n (Fin.castSucc a))⁻¹ *
        (P.noisyCov L K xd Δ hΔ σ0sq hσ).dF n (P.noisyCov L K xd Δ hΔ σ0sq hσ).η0 (Fin.castSucc a) ω =
      P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1)) * P.f0 ω := by
  show (Δ n (Fin.castSucc a))⁻¹ * P.noisyDF L Δ n P.η0 (Fin.castSucc a) ω = _
  have hne : Fin.castSucc a ≠ Fin.last q := Fin.castSucc_ne_last a
  simp only [noisyDF, hne, dite_false, Fin.castPred_castSucc, cdir, map_smul, smul_eq_mul]
  have := (hΔ n (Fin.castSucc a)).ne'
  simp only [P1ScoreFamily.jetΔ, f0]
  field_simp

/-- The centred `β`-symbol: `Dℓ₀(uncentreCLM_L e_β) = s_β + 2L`. -/
lemma centred_symb_β (Ln : ℝ) (ω : E) :
    P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) Ln (Pi.single P.iβ 1)) =
      P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) + 2 * Ln := by
  rw [uncentreCLM_apply, map_add, map_smul, P.score_τ, smul_eq_mul]
  simp

/-- The centred `τ`-symbol: `Dℓ₀(uncentreCLM_L e_τ) = 1`. -/
lemma centred_symb_τ (Ln : ℝ) (ω : E) :
    P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) Ln (Pi.single P.iτ 1)) = 1 := by
  have := centred_score_ne (iτ := P.iτ) (iβ := P.iβ) (Dℓ := P.Dℓ P.ϑ0 P.η0 ω) Ln P.τβ
  rw [ContinuousLinearMap.comp_apply] at this
  rw [this, P.score_τ]

lemma lamE_inv_le (N : ℝ) (ω : E) :
    lamE N⁻¹ ω ≤ (1 + |Real.log N|) * (1 + Real.log (1 + ‖ω‖)) := by
  rw [lamE_inv_eq]
  have h1 : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have hl := Real.log_nonneg h1
  have hpos : 0 < 1 + ‖ω‖ := by linarith
  rcases eq_or_ne N 0 with hN | hN
  · subst hN; simp [abs_of_nonneg hl]; nlinarith
  rw [Real.log_div hpos.ne' hN]
  have := abs_sub (Real.log (1 + ‖ω‖)) (Real.log N)
  rw [abs_of_nonneg hl] at this
  nlinarith [abs_nonneg (Real.log N)]

/-- **`I_{n,aa} ≤ B²CN_n^d` for a centred symbol with the logarithmic envelope** (`prop:nlbeta`(a), upper bound,
every design in a bounded set, `d ≥ 1`): if `|Dℓ₀(uncentreCLM_{Lₙ}eₐ)| ≤ B m_β`, `m_β = 1 + |log{(1+|ω|)/N_n}|`,
`Lₙ = log N_n`, `N_n = K_n^{1/(2β₀)}`, then `I_{n,aa} ≤ B²CN_n^d`, `C` depending only on the family, `D` and `σ₀²`. -/
theorem info_upper_env (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) (A : P2Atoms (q + 1) r K) :
    ∃ C : ℝ, ∀ (a : Fin q) (B : ℝ), 0 ≤ B → ∀ n, 1 ≤ K n →
      (∀ ω, |P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))| ≤
        B * lamE (noiseFreq P.β0 (K n))⁻¹ ω) →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc a) (Fin.castSucc a) ≤ B ^ 2 * C * noiseFreq P.β0 (K n) ^ (d : ℝ) := by
  have hfr : (finrank ℝ E : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hd' : 1 ≤ finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hd
  have hβ : (finrank ℝ E : ℝ) < 2 * P.β0 := by rw [hfr]; exact P.dim_lt
  have hβ0 : 0 < P.β0 := by have : (0 : ℝ) < d := by exact_mod_cast hd
                            linarith [P.dim_lt]
  have hc := P.c0_pos
  have hC := P.C0_pos
  obtain ⟨C₀, hC₀, hch⟩ := Christoffel.christDens_le hD (P.C0 / P.c0) (2 * P.β0) (by positivity)
  obtain ⟨Cm, hCm⟩ := logEnv_sq_moment (volume : Measure E) hd' hβ hC₀ (CA := P.C0 / σ0sq) (by positivity)
  refine ⟨max Cm 0 / 2, fun a B hB n hn hsym => ?_⟩
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  set N := noiseFreq P.β0 (K n)
  set s : E → ℝ := fun ω => P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))
  have hsm : Measurable s := P.measurable_Dℓ _ _ _
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hf0 : ∀ ω, 0 < P.f0 ω := fun ω => Real.exp_pos _
  have hfe : ∀ ω, P.f0 (-ω) = P.f0 ω := fun ω => by simp only [f0]; rw [P.even]
  have hKn : (1 : ℝ) ≤ K n := by exact_mod_cast hn
  have hN1 : 1 ≤ N := Real.one_le_rpow hKn (by positivity)
  have hNpow : N ^ (2 * P.β0) = K n := by
    simp only [N, noiseFreq]
    rw [← Real.rpow_mul (by positivity)]
    rw [show 1 / (2 * P.β0) * (2 * P.β0) = 1 by field_simp, Real.rpow_one]
  -- `s²f₀ ∈ L¹`
  have hs2 : Integrable (fun ω => s ω ^ 2 * P.f0 ω) := by
    have hint := (integrable_logPow_mul (d := d) 2 P.dim_lt).const_mul
      ((B * (1 + |Real.log N|)) ^ 2 * P.C0)
    refine hint.mono' ((hsm.pow_const 2).mul P.f0_meas).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have hl0 : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
      have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1 : ℝ) ≤ 1 + ‖ω‖); linarith
    have h1 : |s ω| ≤ B * (1 + |Real.log N|) * (1 + Real.log (1 + ‖ω‖)) :=
      (hsym ω).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (lamE_inv_le (d := d) N ω) hB)
    have h2 : s ω ^ 2 ≤ (B * (1 + |Real.log N|)) ^ 2 * (1 + Real.log (1 + ‖ω‖)) ^ 2 := by
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf0 ω).le)]
    calc s ω ^ 2 * P.f0 ω ≤ (B * (1 + |Real.log N|)) ^ 2 * (1 + Real.log (1 + ‖ω‖)) ^ 2 *
          (P.C0 * (1 + ‖ω‖) ^ (-(2 * P.β0))) := mul_le_mul h2 (P.hi ω) (hf0 ω).le (by positivity)
      _ = _ := by ring
  have hI := P2CovData.info_le_integral_L2 (C := C) A n (P.noisy_F_zero L K xd Δ hΔ σ0sq hσ n) hf0 P.f0_meas
    (Fin.castSucc_ne_last a) hsm (fun ω => P.noisy_dF_div L K xd Δ hΔ σ0sq hσ n a ω) hs2
  refine hI.trans ?_
  -- the noisy design measure
  set k : E → ℝ := fun ω => gramDensEps volume (xd n) P.f0 σ0sq ω
  have hk0 : ∀ ω, 0 ≤ k ω := gramDensEps_nonneg (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ
  have hkm : Measurable k := measurable_gramDensEps (xd n) P.f0_meas σ0sq
  have hkm' : Measurable fun ω => ENNReal.ofReal (k ω) := ENNReal.measurable_ofReal.comp hkm
  set μT := (volume : Measure E).withDensity fun ω => ENNReal.ofReal (k ω)
  have hkC : ∀ ω, ENNReal.ofReal (k ω) ≤ ENNReal.ofReal C₀ := fun ω =>
    (gramDensEps_le_christDens (xd n) hfi (fun ω => (hf0 ω).le) hfe hσ ω).trans
      (hch P.f0 hf0 P.f0_meas P.ratio0 _ (fun t ht => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j) ω)
  set Aₙ := (K n : ℝ) * P.C0 / σ0sq
  have hkA : ∀ ω, k ω ≤ Aₙ * (1 + ‖ω‖) ^ (-(2 * P.β0)) := fun ω => by
    refine (gramDensEps_le_noise (μ := volume) (xd n) (fun ω => (hf0 ω).le) hfi hσ ω).trans ?_
    have := P.hi ω
    simp only [Aₙ, f0] at this ⊢
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hlo : ∀ S, MeasurableSet S → μT S ≤ ENNReal.ofReal C₀ * volume S := fun S hS => by
    rw [withDensity_apply _ hS]
    calc ∫⁻ ω in S, ENNReal.ofReal (k ω) ≤ ∫⁻ ω in S, ENNReal.ofReal C₀ := lintegral_mono fun ω => hkC ω
      _ = _ := setLIntegral_const _ _
  have hhi : ∀ S, MeasurableSet S → μT S ≤
      ∫⁻ ω in S, ENNReal.ofReal (Aₙ * (1 + ‖ω‖) ^ (-(2 * P.β0))) := fun S hS => by
    rw [withDensity_apply _ hS]
    exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hkA ω)
  have hAN : Aₙ ≤ P.C0 / σ0sq * N ^ (2 * P.β0) := by rw [hNpow]; simp only [Aₙ]; ring_nf; rfl
  have hmom := hCm μT N Aₙ hN1 hAN hlo hhi
  rw [hfr] at hmom
  -- `∫ s²k ≤ B²∫ m_β² dμ_T`
  have hL' : L n = Real.log N := by rw [hL]; rfl
  have hpt : ∀ ω, ENNReal.ofReal (s ω ^ 2) ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) := fun ω => by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsym ω) 2
  have hlint : ∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂μT ≤ ENNReal.ofReal (B ^ 2 * (Cm * N ^ (d : ℝ))) := by
    calc ∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂μT
        ≤ ∫⁻ ω, ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT := lintegral_mono hpt
      _ = ENNReal.ofReal (B ^ 2) * ∫⁻ ω, ENNReal.ofReal (lamE N⁻¹ ω ^ 2) ∂μT :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (continuous_lamE_sq (inv_pos.2 (by linarith))).measurable)
      _ ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (Cm * N ^ (d : ℝ)) := by gcongr
      _ = _ := (ENNReal.ofReal_mul (sq_nonneg _)).symm
  have hCm0 : 0 ≤ B ^ 2 * (max Cm 0 * N ^ (d : ℝ)) := by positivity
  have hlint' : ∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂μT ≤ ENNReal.ofReal (B ^ 2 * (max Cm 0 * N ^ (d : ℝ))) :=
    hlint.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (sq_nonneg _)))
  have hint_eq : ∫ ω, s ω ^ 2 * k ω = (∫⁻ ω, ENNReal.ofReal (s ω ^ 2) ∂μT).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
      ((hsm.pow_const 2).mul hkm).aestronglyMeasurable]
    congr 1
    rw [lintegral_withDensity_eq_lintegral_mul _ hkm' (hsm.pow_const 2).ennreal_ofReal]
    refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  change (∫ ω, s ω ^ 2 * k ω) / 2 ≤ _
  rw [hint_eq]
  have ht := ENNReal.toReal_le_of_le_ofReal hCm0 hlint'
  calc _ ≤ B ^ 2 * (max Cm 0 * N ^ (d : ℝ)) / 2 := by gcongr
    _ = _ := by ring

/-- **`prop:nlbeta`(a), upper bound for the smoothness**: `I_{n,ββ} ≤ CN_n^d` on every design in a bounded set
(`|s^c_β| = |s_β + 2Lₙ| ≤ max(C_β,2)m_β`, `centredScore_env`). -/
theorem info_β_upper (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) (A : P2Atoms (q + 1) r K) :
    ∃ C : ℝ, ∀ n, 1 ≤ K n →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc P.iβ) (Fin.castSucc P.iβ) ≤ C * noiseFreq P.β0 (K n) ^ (d : ℝ) := by
  obtain ⟨C, hC⟩ := P.info_upper_env L K xd Δ hΔ σ0sq hσ hd hL hD hxD A
  refine ⟨max P.Cβ 2 ^ 2 * C, fun n hn => ?_⟩
  have hN0 : 0 < noiseFreq P.β0 (K n) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  refine hC P.iβ (max P.Cβ 2) (le_trans (by norm_num) (le_max_right _ _)) n hn fun ω => ?_
  rw [P.centred_symb_β, hL n, Lsc]
  exact centredScore_env hN0 P.score_β ω

/-- **`prop:nlbeta`(a), upper bound for the centred scale**: `I_{n,τ^cτ^c} ≤ CN_n^d` on every design in a bounded
set (`s^c_τ = 1 ≤ m_β`). -/
theorem info_τ_upper (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) (A : P2Atoms (q + 1) r K) :
    ∃ C : ℝ, ∀ n, 1 ≤ K n →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc P.iτ) (Fin.castSucc P.iτ) ≤ C * noiseFreq P.β0 (K n) ^ (d : ℝ) := by
  obtain ⟨C, hC⟩ := P.info_upper_env L K xd Δ hΔ σ0sq hσ hd hL hD hxD A
  refine ⟨1 ^ 2 * C, fun n hn => hC P.iτ 1 zero_le_one n hn fun ω => ?_⟩
  rw [P.centred_symb_τ, abs_one, one_mul]
  exact one_le_lamE _ ω

end NlBetaFamily

end MLEJets.NlBeta
