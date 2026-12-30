import MLEJets.NlBetaMaternEnv
import MLEJets.NlPbConcrete

/-!
# `prop:nlbeta`(a) for a Matérn-type family with jet `(τ, β)` on designs without large gaps

The scales of the proof of `prop:nlbeta`(a), as in `noisy_nlPbInputs` (NlPbConcrete): `h_n = C'K_n^{-1/d}` (fill
distance), an LPR degree `m` with `closeExp d m < 1 − d/(2β₀)` and `2β₀ < 2m+2` (`exists_lpr_degree`, enlarged),
`K'_n = max(K_n,1)^{1/(2β₀)}` (`= N_n`, the paper's `K' = N_n/M` with `M = 1`; `kp_scale_le`), and
`ρ_n = max(2, log K'_n)`.

* `polylog_ratio_tendsto`: `max(2,log x)^d(1 + log x + log(1+max(2,log x)))²/x^d → 0`.
* **`nlbeta_infoConcl_matern2_design`**: `NlBetaInfoConcl` (`prop:nlbeta`(a)) on the noisy model for a family with
  jet `(τ, β)` and `s_β = −log(a₀+|ω|²)` (Matérn with the range a nuisance), on designs in a bounded set with nonempty
  interior, distinct points and fill distance `≤ CK_n^{-1/d}`, `K_n → ∞`, `SlowVar f₀`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `max(2,log x)^d(1 + log x + log(1+max(2,log x)))²/x^d → 0`. -/
lemma polylog_ratio_tendsto (hd : 1 ≤ d) :
    Tendsto (fun x : ℝ => max 2 (Real.log x) ^ d * (1 + Real.log x + Real.log (1 + max 2 (Real.log x))) ^ 2 /
      x ^ d) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop ((d : ℝ) + 2) one_pos).tendsto_div_nhds_zero
  have h9 := h1.const_mul 9
  rw [mul_zero] at h9
  refine squeeze_zero' ?_ ?_ h9
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have : 0 ≤ Real.log (1 + max 2 (Real.log x)) := Real.log_nonneg (by linarith [le_max_left 2 (Real.log x)])
    have : 0 ≤ Real.log x := Real.log_nonneg hx
    positivity
  · filter_upwards [eventually_ge_atTop (Real.exp 2)] with x hx
    have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx
    have hx0 : 0 < x := by linarith
    have hl2 : 2 ≤ Real.log x := by rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos _) hx
    have hmax : max 2 (Real.log x) = Real.log x := max_eq_right hl2
    rw [hmax]
    set ρ := Real.log x
    have hρ1 : 1 ≤ ρ := by linarith
    have hlog : Real.log (1 + ρ) ≤ ρ := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ρ); linarith
    have hlog0 : 0 ≤ Real.log (1 + ρ) := Real.log_nonneg (by linarith)
    have hb : (1 + ρ + Real.log (1 + ρ)) ^ 2 ≤ 9 * ρ ^ 2 := by
      have : 1 + ρ + Real.log (1 + ρ) ≤ 3 * ρ := by linarith
      nlinarith
    have hxd : x ≤ x ^ d := by
      calc x = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ d := pow_le_pow_right₀ hx1 hd
    have hpow : ρ ^ (((d : ℝ) + 2)) = ρ ^ d * ρ ^ 2 := by
      rw [show ((d : ℝ) + 2) = ((d + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_add]
    rw [Real.rpow_one, hpow, div_le_iff₀ (by positivity)]
    have hρd : 0 ≤ ρ ^ d := by positivity
    calc ρ ^ d * (1 + ρ + Real.log (1 + ρ)) ^ 2 ≤ ρ ^ d * (9 * ρ ^ 2) := mul_le_mul_of_nonneg_left hb hρd
      _ = 9 * (ρ ^ d * ρ ^ 2 / x) * x := by field_simp
      _ ≤ 9 * (ρ ^ d * ρ ^ 2 / x) * x ^ d := by
          refine mul_le_mul_of_nonneg_left hxd (by positivity)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option maxHeartbeats 1000000 in
/-- **`prop:nlbeta`(a) for a Matérn-type family with jet `(τ, β)` on designs without large gaps.** -/
theorem nlbeta_infoConcl_matern2_design_K2r (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2)) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d := by
  have hd0 : 0 < d := hd
  have hβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hβ0 : 0 < P.β0 := by have : (0 : ℝ) < d := by exact_mod_cast hd0
                            linarith
  -- the LPR degree
  obtain ⟨m0, hmd0, -, ham0⟩ := MLEJets.Bridge.P1ScoreFamily.exists_lpr_degree (d := d) hβ
  set m := m0 + Nat.ceil P.β0
  have hmd : d ≤ m := le_trans hmd0 (Nat.le_add_right _ _)
  have hβm : 2 * P.β0 < 2 * (m : ℝ) + 2 := by
    have := Nat.le_ceil P.β0
    have : (Nat.ceil P.β0 : ℝ) ≤ m := by simp only [m]; push_cast; linarith [(Nat.cast_nonneg m0 : (0 : ℝ) ≤ m0)]
    linarith
  have ham : closeExp d m < 1 - d / (2 * P.β0) := by
    refine lt_of_le_of_lt ?_ ham0
    unfold closeExp
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : (m0 : ℝ) ≤ m := by exact_mod_cast Nat.le_add_right m0 _
    linarith
  -- the design scale and `K'`
  set Ch' : ℝ := max Ch 1
  have hCh' : 0 < Ch' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Km : ℕ → ℝ := fun n => max ((K n : ℕ) : ℝ) 1
  have hKm1 : ∀ n, 1 ≤ Km n := fun n => le_max_right _ _
  have hKm0 : ∀ n, 0 < Km n := fun n => lt_of_lt_of_le one_pos (hKm1 n)
  have hKmT : Tendsto Km atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left _ _) (tendsto_natCast_atTop_atTop.comp hK)
  set h : ℕ → ℝ := fun n => Ch' * Km n ^ (-(1 / (d : ℝ)))
  have hh : ∀ n, 0 < h n := fun n => mul_pos hCh' (Real.rpow_pos_of_pos (hKm0 n) _)
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / d)).comp hKmT).const_mul Ch'
    simpa [h] using this
  set Kp : ℕ → ℝ := fun n => Km n ^ (1 / (2 * P.β0))
  have hKp1 : ∀ n, 1 ≤ Kp n := fun n => Real.one_le_rpow (hKm1 n) (by positivity)
  have hKp0 : ∀ n, 0 < Kp n := fun n => lt_of_lt_of_le one_pos (hKp1 n)
  have hKpT : Tendsto Kp atTop atTop := (tendsto_rpow_atTop (by positivity)).comp hKmT
  have hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m)) :=
    hKmT.eventually (MLEJets.Bridge.P1ScoreFamily.kp_scale_le (d := d) hd0 hβ0 hCh' ham)
  have hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ Ch' ^ d * 2 ^ (2 * P.β0) := by
    refine Eventually.of_forall fun n => ?_
    have hhd : h n ^ d = Ch' ^ d * (Km n)⁻¹ := by
      simp only [h]
      rw [mul_pow, ← Real.rpow_natCast (Km n ^ (-(1 / (d : ℝ)))), ← Real.rpow_mul (hKm0 n).le]
      rw [show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one]
    have hKpp : Kp n ^ (2 * P.β0) = Km n := by
      simp only [Kp]; rw [← Real.rpow_mul (hKm0 n).le]
      rw [show 1 / (2 * P.β0) * (2 * P.β0) = 1 by field_simp, Real.rpow_one]
    have h1 : (1 + Kp n) ^ (2 * P.β0) ≤ (2 * Kp n) ^ (2 * P.β0) :=
      Real.rpow_le_rpow (by positivity) (by linarith [hKp1 n]) (by positivity)
    rw [Real.mul_rpow (by norm_num) (hKp0 n).le, hKpp] at h1
    rw [hhd]
    calc Ch' ^ d * (Km n)⁻¹ * (1 + Kp n) ^ (2 * P.β0) ≤ Ch' ^ d * (Km n)⁻¹ * (2 ^ (2 * P.β0) * Km n) :=
          mul_le_mul_of_nonneg_left h1 (by have := hKm0 n; positivity)
      _ = Ch' ^ d * 2 ^ (2 * P.β0) := by
          have := (hKm0 n).ne'
          field_simp
  have hKpN' : ∀ᶠ n in atTop, 1 * noiseFreq P.β0 (K n) ≤ Kp n := Eventually.of_forall fun n => by
    rw [one_mul]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_left _ _) (by positivity)
  have hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ 0 := fun n => by
    rw [hL n]
    have : Lsc P.β0 (K n) = Real.log (Kp n) := by
      unfold Lsc noiseFreq
      rcases Nat.eq_zero_or_pos (K n) with h0 | h0
      · simp only [Kp, Km, h0, Nat.cast_zero, max_eq_right (zero_le_one' ℝ), Real.one_rpow, Real.log_one]
        rw [Real.zero_rpow (by positivity), Real.log_zero]
      · have : (1 : ℝ) ≤ K n := by exact_mod_cast h0
        simp only [Kp, Km, max_eq_left this]
    rw [this, sub_self, mul_zero, abs_zero]
  -- `ρ_n = max(2, log K'_n)`
  set ρ : ℕ → ℝ := fun n => max 2 (Real.log (Kp n))
  have hρT : Tendsto ρ atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (Real.tendsto_log_atTop.comp hKpT)
  have hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n := by
    filter_upwards [hKpT.eventually_ge_atTop 2] with n hn
    refine max_le hn ?_
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < Kp n); linarith
  have hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0) :=
    (polylog_ratio_tendsto (d := d) hd).comp hKpT
  -- the fill distance in terms of `h`
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n := by
    filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hn1 y hy
    obtain ⟨i, hi⟩ := hn y hy
    refine ⟨i, hi.trans ?_⟩
    have : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hn1
    simp only [h, Km, max_eq_left this]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  exact P.nlbeta_infoConcl_matern2_scales_K2r L K xd Δ hΔ σ0sq hσ hd hL hD hDi hxD hx A hK hii m hmd hβm h hh hh0
    hfill' Kp hKp hKpT hKpN one_pos hKpN' hLK ρ hρT hρK hρr hKp0 h2 ha₀ hsβ

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option linter.unusedVariables false in
/-- **`prop:nlbeta`(a) for a Matérn-type family with jet `(τ, β)` on designs without large gaps.** -/
theorem nlbeta_infoConcl_matern2_design (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2)) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d :=
  nlbeta_infoConcl_matern2_design_K2r P L K xd Δ hΔ σ0sq hσ hd hL hD hDi hxD trivial A hK hii hfill h2 ha₀ hsβ

end NlBetaFamily

end MLEJets.NlBeta
