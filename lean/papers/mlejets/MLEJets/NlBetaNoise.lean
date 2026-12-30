import MLEJets.NlBetaUpper
import MLEJets.Bridge.P2NlMass

/-!
# `prop:nlbeta`(a): the noise information on the noisy model with the smoothness as a coordinate

Paper: `supp/part2.tex`, `prop:nlnoise`(i) (`I_{n,εε} = n/(2σ⁴){1+o(1)}`, from `lem:nlmass`): on every design in a
bounded set, `0 ≤ n/(2σ⁴) − I_{n,εε} ≤ σ^{-4}tr{Σ_f(Σ^ε)^{-1}} ≤ CN_n^d/σ⁴` (`nlnoise_finite`, `lem_nlmass_paper`), and
`N_n^d = o(n)`.

* **`nlbeta_noise_lower`**: `I_{n,ee} ≥ n/(4σ⁴)` eventually on `NlBetaFamily.noisyCov` — the input `hee` of
  `nlbeta_infoConcl_of_jet` / `nlbeta_infoConcl_paper`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton MLEJets.NlMass

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ)
  (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **The noise information is of order `n`**: `I_{n,ee} ≥ n/(4σ⁴)` eventually, designs in a bounded set. -/
theorem nlbeta_noise_lower (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop) :
    ∀ᶠ n in atTop, 1 / (4 * σ0sq ^ 2) * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ) ≤
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.last q) (Fin.last q) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set C := P.noisyCov L K xd Δ hΔ σ0sq hσ
  set M := C.toModel A
  have hNK : ∀ n, M.N n = K n := fun n => rfl
  have hfi : Integrable P.f0 := P.integrable_exp _ _
  have hdE : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 * P.β0 := by
    rw [finrank_euclideanSpace_fin]; exact P.dim_lt
  obtain ⟨C0, hC0, hL⟩ := lem_nlmass_paper hD (P.C0 / P.c0) (2 * P.β0) (by
      have : 0 < P.C0 := by
        have h := (P.lo 0).trans (P.hi 0)
        have : (0 : ℝ) < (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ (-(2 * P.β0)) := by positivity
        nlinarith [P.c0_pos]
      exact (div_pos this P.c0_pos).le) (Cf := P.C0) hσ hdE
  set Cm := C0 * nlmassK (finrank ℝ (EuclideanSpace ℝ (Fin d))) (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    P.β0 0 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  set e := (2 * P.β0)⁻¹ * (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)
  have he1 : e < 1 := by
    have hβ0 : 0 < P.β0 := by
      have : (0 : ℝ) ≤ finrank ℝ (EuclideanSpace ℝ (Fin d)) := Nat.cast_nonneg _
      linarith
    simp only [e]; rw [inv_mul_lt_iff₀ (by linarith), mul_one]; exact hdE
  -- `K^{e-1} → 0`
  have hKr : Tendsto (fun n => ((K n : ℕ) : ℝ) ^ (-(1 - e))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hsmall : ∀ᶠ n in atTop, |Cm| * ((K n : ℕ) : ℝ) ^ (-(1 - e)) ≤ 1 / 4 := by
    have := hKr.const_mul |Cm|
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hsmall, hK.eventually_ge_atTop 1] with n hsn hn
  obtain ⟨-, h2, -⟩ := hL P.f0 (fun ω => Real.exp_pos _) (fun ω => by show Real.exp _ = Real.exp _; rw [P.even]) P.f0_meas hfi P.ratio0 P.hi (xd n) (hxD n) hn
  have hfin := (C.nlnoise_finite A n).1.2.2
  have hKn : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hn
  have hK0 : (0 : ℝ) < (K n : ℝ) := by linarith
  -- the mass bound
  have hSf : C.Sf n = specCov volume (xd n) P.f0 := by
    show specCov volume (xd n) (C.F n 0 C.η0) = _
    rw [P.noisy_F_zero L K xd Δ hΔ σ0sq hσ n]
  have hSig : C.Sig n 0 C.η0 = specCov volume (xd n) P.f0 + σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) := by
    rw [C.Sig_zero, hSf]; rfl
  have hmass : (C.Sf n * (C.Sig n 0 C.η0)⁻¹).trace ≤ Cm * ((K n : ℝ) ^ (2 * P.β0)⁻¹) ^
      finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hSig, hSf]; exact h2
  have hpow : ((K n : ℝ) ^ (2 * P.β0)⁻¹) ^ finrank ℝ (EuclideanSpace ℝ (Fin d)) =
      (K n : ℝ) * (K n : ℝ) ^ (-(1 - e)) := by
    rw [← Real.rpow_mul_natCast hK0.le,
      show (K n : ℝ) * (K n : ℝ) ^ (-(1 - e)) = (K n : ℝ) ^ ((1 : ℝ) + -(1 - e)) by
        rw [Real.rpow_add hK0, Real.rpow_one]]
    congr 1; simp only [e]; ring
  have hCm : Cm * ((K n : ℝ) ^ (2 * P.β0)⁻¹) ^ finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ (K n : ℝ) / 4 := by
    rw [hpow]
    have := mul_le_mul_of_nonneg_left hsn hK0.le
    have h' : Cm * ((K n : ℝ) * (K n : ℝ) ^ (-(1 - e))) ≤ |Cm| * (K n : ℝ) ^ (-(1 - e)) * (K n : ℝ) := by
      have hr : 0 ≤ (K n : ℝ) ^ (-(1 - e)) := Real.rpow_nonneg hK0.le _
      nlinarith [le_abs_self Cm, mul_nonneg hr hK0.le]
    linarith
  have hσ2 : 0 < σ0sq ^ 2 := by positivity
  have hs : C.σ0sq = σ0sq := rfl
  have hee : C.e = Fin.last q := rfl
  rw [hs, hee] at hfin
  rw [hNK]
  rw [hNK] at hfin
  have h3 : (K n : ℝ) / (2 * σ0sq ^ 2) - (K n : ℝ) / 4 / σ0sq ^ 2 ≤
      M.Info n 0 M.η0 (Fin.last q) (Fin.last q) := by
    have := hmass.trans hCm
    have h4 : (C.Sf n * (C.Sig n 0 C.η0)⁻¹).trace / σ0sq ^ 2 ≤ (K n : ℝ) / 4 / σ0sq ^ 2 :=
      div_le_div_of_nonneg_right this hσ2.le
    linarith
  refine le_trans (le_of_eq ?_) h3
  field_simp
  ring

end NlBetaFamily

end MLEJets.NlBeta
