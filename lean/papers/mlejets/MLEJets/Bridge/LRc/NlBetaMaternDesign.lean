import MLEJets.NlBetaMaternDesign
import MLEJets.Bridge.LRc.Data
import MLEJets.Bridge.LRc.NlBetaMaternEnv

/-! Generated (version 51m): the theorems of `NlBetaMaternDesign.lean` used by
`thm:part2`(c) (a)(iii)+(b) (`affFamilyK_nlbeta_b`), restated on locally regular designs (`ass:nlregular`, bundled as
`NlRegData`; Construction 4 via `constr4_mixed_concrete`); names `…_LR51`. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option maxHeartbeats 1000000 in
/-- **`prop:nlbeta`(a) for a Matérn-type family with jet `(τ, β)` on designs without large gaps.** -/
theorem nlbeta_infoConcl_matern2_design_LR51 (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0) (hLR : MLEJets.Part1Lower.NlRegData (2 * P.β0) K xd)
    (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2)) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d := by
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hβ0 : 0 < P.β0 := by linarith
  obtain ⟨m, hmd, hβm, ham, K₁, hK₁c, hK₁i, h, hh, hh0, hrate, c₁, C₁, hc₁, hreg⟩ := hLR
  -- `K'_n = K_n^{1/(2β₀)}`
  have hKR : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  set Km : ℕ → ℝ := fun n => max ((K n : ℕ) : ℝ) 1
  have hKm1 : ∀ n, 1 ≤ Km n := fun n => le_max_right _ _
  have hKm0 : ∀ n, 0 < Km n := fun n => lt_of_lt_of_le one_pos (hKm1 n)
  have hKmT : Tendsto Km atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left _ _) (tendsto_natCast_atTop_atTop.comp hK)
  set Kp : ℕ → ℝ := fun n => Km n ^ (1 / (2 * P.β0))
  have hKp1 : ∀ n, 1 ≤ Kp n := fun n => Real.one_le_rpow (hKm1 n) (by positivity)
  have hKp0 : ∀ n, 0 < Kp n := fun n => lt_of_lt_of_le one_pos (hKp1 n)
  have hKpT : Tendsto Kp atTop atTop := (tendsto_rpow_atTop (by positivity)).comp hKmT
  have ha1 : 0 < 1 - closeExp d m := by
    have : 0 < d / (2 * P.β0) := by positivity
    linarith
  set δ : ℝ := ((1 - closeExp d m) / d - 1 / (2 * P.β0)) / (1 - closeExp d m)
  have hδ : 0 < δ := by
    refine div_pos ?_ ha1
    have h3 : (d : ℝ) / (2 * P.β0) < 1 - closeExp d m := by linarith
    have h4 : (d : ℝ) < (1 - closeExp d m) * (2 * P.β0) := by rwa [div_lt_iff₀ (by positivity)] at h3
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hdR]
    linarith
  have hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m)) := by
    filter_upwards [hrate δ hδ, hKR.eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ ((K n : ℕ) : ℝ) := hn1
    have hKm : Km n = K n := max_eq_left hn1'
    have h0 : (0 : ℝ) < ((K n : ℕ) : ℝ) := by linarith
    have h2' := Real.rpow_le_rpow_of_nonpos (hh n) hn (neg_nonpos.2 ha1.le)
    rw [← Real.rpow_mul h0.le] at h2'
    have hexp : (-(1 / (d : ℝ)) + δ) * -(1 - closeExp d m) = 1 / (2 * P.β0) := by
      simp only [δ]; field_simp; ring
    rw [hexp] at h2'
    simpa only [Kp, hKm] using h2'
  have hKpN : ∀ᶠ n in atTop, (1 + Kp n) ^ (2 * P.β0) / ((K n : ℕ) : ℝ) ≤ 2 ^ (2 * P.β0) := by
    filter_upwards [hKR.eventually_ge_atTop 1] with n hn1
    have hn1' : (1 : ℝ) ≤ ((K n : ℕ) : ℝ) := hn1
    have hKm : Km n = K n := max_eq_left hn1'
    have h0 : (0 : ℝ) < ((K n : ℕ) : ℝ) := by linarith
    have hKpp : Kp n ^ (2 * P.β0) = ((K n : ℕ) : ℝ) := by
      simp only [Kp]; rw [← Real.rpow_mul (hKm0 n).le]
      rw [show 1 / (2 * P.β0) * (2 * P.β0) = 1 by field_simp, Real.rpow_one, hKm]
    have h1' : (1 + Kp n) ^ (2 * P.β0) ≤ (2 * Kp n) ^ (2 * P.β0) :=
      Real.rpow_le_rpow (by positivity) (by linarith [hKp1 n]) (by positivity)
    rw [Real.mul_rpow (by norm_num) (hKp0 n).le, hKpp] at h1'
    rw [div_le_iff₀ h0]
    exact h1'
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
  exact P.nlbeta_infoConcl_matern2_scales_LR51 L K xd Δ hΔ σ0sq hσ hd hL hD hK₁c hK₁i hxD hx A hK hii m hmd hβm h hh
    hh0 hc₁ hreg Kp hKp hKpT hKpN one_pos hKpN' hLK ρ hρT hρK hρr (fun n => hKp0 n) h2 ha₀ hsβ


end NlBetaFamily
end MLEJets.NlBeta
end
