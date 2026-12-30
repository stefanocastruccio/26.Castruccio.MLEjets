import MLEJets.GridTaper.Companion5bPilotBias
/-!
# Companion Theorem 5(b), conclusion (4), under the paper's regularity (`Thm5b'`)

* `GM.b0_rate2`: under `RegC2`, the second-order smoothing lemma for `b_0`:
  `|B^h_0(k) - (2π)^d‖χ‖²(b_0)_h(k)| ≤ C|k|^{-2β-2}` (`gridB_smooth_rate2` with `basis_deriv_bound`, `basis_taylor2`).
* `thm5b'_pilot`: **conclusion (4) of `Thm5b'`** (exactly the fourth conjunct of `Thm5b`), from the model, `AssD`
  (only `β ∈ 𝓑` is used) and `RegC2`, with no further hypothesis: `GM.ratioDet_bias` gives the input `hdet` of
  `thm5b_pilot_of_det`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Set
open scoped Real Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace Microergodic.C5b

open GridModelPaper CompanionLoc

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **The second-order smoothing lemma for `b_0`** under the paper's regularity. -/
theorem GM.b0_rate2 (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (R : RegC2 bβ eβ f lo hi)
    (hβ : β ∈ Ioo lo hi) :
    ∃ C X, ∀ N, D.h N ≤ 1 → ∀ k ∈ D.K N, X ≤ ‖freqPt D.L k‖ →
      |gridB (bβ β 0) D.χ (D.h N) (D.t N) (freqPt D.L k) -
        (2 * π) ^ d * (∫ x, D.χ x ^ 2) * foldE (D.h N) (gE (bβ β 0)) (freqPt D.L k)| ≤
          C * ‖freqPt D.L k‖ ^ (-(2 * β + 2)) := by
  obtain ⟨c₁, c₂, hc₁, hb0⟩ := Mo.basis.b0_asymp
  have hβ0 := Mo.beta_nonneg
  obtain ⟨K, hK0, hK⟩ := basis_deriv_bound Mo.basis Mo.gamma_nonneg Mo.gammaR_nonneg (R.e_C2 β hβ)
    (R.b_C2 β hβ) 0 (k := 1) (by norm_num)
  obtain ⟨A₂, hA₂0, hA₂⟩ := basis_taylor2 Mo.basis Mo.beta_nonneg Mo.gamma_nonneg Mo.gammaR_nonneg
    (R.e_C2 β hβ) (R.b_C2 β hβ) 0
  have hD : ∀ ω : Freq d, 4 ≤ ‖ω‖ →
      ‖fderiv ℝ (bβ β 0) ω‖ ≤ K * 2 ^ (2 * β + 1) * (1 + ‖ω‖) ^ (-(2 * β + 1)) := by
    intro ω hω
    have h1 := hK ω (by linarith)
    rw [norm_iteratedFDeriv_one] at h1
    have h2 := GridModelPaper.rpow_le_two_rpow_bracket (x := ‖ω‖) (s := 2 * β + 1) (by linarith)
      (by linarith)
    have e : -(2 * β) - ((1 : ℕ) : ℝ) = -(2 * β + 1) := by push_cast; ring
    rw [e] at h1
    calc _ ≤ K * ‖ω‖ ^ (-(2 * β + 1)) := h1
      _ ≤ K * (2 ^ (2 * β + 1) * (1 + ‖ω‖) ^ (-(2 * β + 1))) := mul_le_mul_of_nonneg_left h2 hK0
      _ = _ := by ring
  exact Mo.gridB_smooth_rate2 (g := bβ β 0) (s := 2 * β) (X₀ := 4) Mo.two_beta (Mo.basis.meas 0)
    (Mo.basis.even 0) hc₁ (fun ω => (hb0 ω).1) (fun ω => (hb0 ω).2) (by positivity) hA₂0
    (fderiv ℝ (bβ β 0)) hD hA₂

/-- **Conclusion (4) of `Thm5b'`** (the fourth conjunct of `Thm5b`, under the hypotheses of `Thm5b'`): the gridded
ratio pilot satisfies the pilot condition `β̃ - β = o_P(h^{d/4}{log(1/h)}^{-3/2})` whenever
`d/(8β) < η < min(1/2, 1 - d/(4 min(γ_1, 2)))`. -/
theorem thm5b'_pilot (R : RegC2 bβ eβ f lo hi) (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (HD : AssD bβ eβ ℓ lo hi β γ γR) :
    ∀ η : ℝ, (d : ℝ) / (8 * β) < η → η < min (1 / 2) (1 - d / (4 * min (gam1 γ γR) 2)) →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        AsymptoticStats.IsLittleOP P atTop (fun N ω => ratioPilot D η N (ξ N ω).ofLp - β) (pilotRateH D) := by
  have hβ : β ∈ Ioo lo hi := HD.mem
  have H2 := GM.b0_rate2 Mo R hβ
  refine thm5b_pilot_of_det Mo fun η h1 h2 => ?_
  have hd : (0 : ℝ) < d := by exact_mod_cast Mo.d_pos
  have hβ0 : 0 < β := by have := Mo.two_beta; linarith
  have hη0 : 0 < η := lt_trans (by positivity) h1
  have hη1 : η < 1 := lt_of_lt_of_le h2 (min_le_left _ _) |>.trans (by norm_num)
  exact GM.ratioDet_bias (D := withBasis D (bβ β)) Mo H2 hη0 hη1

end Microergodic.C5b
