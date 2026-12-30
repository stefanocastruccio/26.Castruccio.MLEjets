import MLEJets.Bridge.P1CorVerifyDQumleWitnessIV
import MLEJets.NlBetaQuFar
import MLEJets.FarSepLogAffine

/-!
# The far-region hypotheses `QuFarF` hold for the witness `w2fam`

`w2fam` (`d = 1`, `log f_{τ,β} = τ − b(β)log(1+|ω|²)`, `b(β) = β` for `β ≥ 7/8`, no nuisance) on
`Θ_c = ball(ϑ₀, 1/16)`, `Θₙ = ball(ϑ₀, 1/32)`, `H = H₁ = {0}`:

* two-sided power bounds `e^{-1}(1+|ω|)^{-2β} ≤ f ≤ 4e(1+|ω|)^{-2β}` (`(1+|ω|)²/2 ≤ 1+|ω|² ≤ (1+|ω|)²`),
  `β ∈ [15/16, 17/16]`;
* `|∇_ωlog f| ≤ 5(1+|ω|)^{-1}` off the origin;
* the band condition `eq:far-bandK` (`ass:nlbeta`(iii)) for every level `a`, from `band_log_affine_lower`
  (the log ratio is log-affine: `(τ − a) − (β − 1)log(1+|ω|²)`), `c_b = c_v(log(3/2)/2)²`, `K ≥ 2`.

* **`w2_QuFarF`**. So every hypothesis of `cor_verify_d_qumle_51k` other than `LikThm` and `QuFR2` (`lem:nlsparse`(b))
  is checked on the witness (`w2_model_inputs` for the near region).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta.Witness

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.Skeleton
open scoped InnerProductSpace

local notation "E1" => EuclideanSpace ℝ (Fin 1)

lemma Θcw_coords {θ : Fin 2 → ℝ} (hθ : θ ∈ Θcw) : |θ 0| < 1 / 16 ∧ |θ 1 - 1| < 1 / 16 := by
  have h : ∀ a, |θ a - (![0, 1] : Fin 2 → ℝ) a| < 1 / 16 := fun a => by
    have := (dist_le_pi_dist θ ![0, 1] a).trans_lt (mem_ball.1 hθ)
    rwa [Real.dist_eq] at this
  have h0 := h 0
  have h1 := h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h0 h1
  exact ⟨h0, h1⟩

lemma b2_of_Θcw {θ : Fin 2 → ℝ} (hθ : θ ∈ Θcw) : b2 (θ 1) = θ 1 := by
  simp only [b2, ite_eq_left (Θcw_beta hθ).le]

/-- The `ω`-gradient of `log f` for `w2fam`. -/
def w2Lω (θ : Fin 2 → ℝ) (_η : P2Vec 0) (ω : E1) : E1 →L[ℝ] ℝ :=
  (-b2 (θ 1)) • ((1 + ‖ω‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ ω))

lemma w2_exp_eq (θ : Fin 2 → ℝ) (η : P2Vec 0) (ω : E1) :
    Real.exp (w2fam.ℓ θ η ω) = Real.exp (θ 0) * (1 + ‖ω‖ ^ 2) ^ (-b2 (θ 1)) := by
  show Real.exp (w2ℓ θ η ω) = _
  have hp : 0 < 1 + ‖ω‖ ^ 2 := by positivity
  rw [w2ℓ, sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hp]; ring_nf

/-- **The far-region hypotheses for the witness.** -/
theorem w2_QuFarF :
    w2fam.QuFarF Θcw Θnw {0} {0} (15 / 16) (17 / 16) (Real.exp (-1)) (4 * Real.exp 1) 0 5
      (bandCv 1 * (Real.log (3 / 2) / 2) ^ 2) 2 w2Lω where
  sub := ball_subset_ball (by norm_num)
  sub1 := subset_rfl
  βlo := by norm_num
  βrange θ hθ := by
    show 15 / 16 ≤ θ 1 ∧ θ 1 ≤ 17 / 16
    have := (Θcw_coords hθ).2
    exact ⟨by linarith [(abs_lt.1 this).1], by linarith [(abs_lt.1 this).2]⟩
  cP_pos := Real.exp_pos _
  lo θ hθ η _ ω := by
    show Real.exp (-1) * (1 + ‖ω‖) ^ (-(2 * θ 1)) ≤ Real.exp (w2fam.ℓ θ η ω)
    obtain ⟨h0, h1⟩ := Θcw_coords hθ
    rw [w2_exp_eq, b2_of_Θcw hθ]
    have hβ0 : 0 ≤ θ 1 := by linarith [(abs_lt.1 h1).1]
    have hp : 0 < 1 + ‖ω‖ := by positivity
    have hle : 1 + ‖ω‖ ^ 2 ≤ (1 + ‖ω‖) ^ 2 := by nlinarith [norm_nonneg ω]
    have e : (1 + ‖ω‖) ^ (-(2 * θ 1)) = ((1 + ‖ω‖) ^ 2) ^ (-θ 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; congr 1; push_cast; ring
    rw [e]
    have h2 : ((1 + ‖ω‖) ^ 2) ^ (-θ 1) ≤ (1 + ‖ω‖ ^ 2) ^ (-θ 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    have h3 : Real.exp (-1) ≤ Real.exp (θ 0) := Real.exp_le_exp.2 (by linarith [(abs_lt.1 h0).1])
    exact mul_le_mul h3 h2 (by positivity) (Real.exp_pos _).le
  hi θ hθ η _ ω := by
    show Real.exp (w2fam.ℓ θ η ω) ≤ 4 * Real.exp 1 * (1 + ‖ω‖) ^ (-(2 * θ 1))
    obtain ⟨h0, h1⟩ := Θcw_coords hθ
    rw [w2_exp_eq, b2_of_Θcw hθ]
    have hβ0 : 0 ≤ θ 1 := by linarith [(abs_lt.1 h1).1]
    have hβ1 : θ 1 ≤ 2 := by linarith [(abs_lt.1 h1).2]
    have hp : 0 < 1 + ‖ω‖ := by positivity
    have hle : (1 + ‖ω‖) ^ 2 / 2 ≤ 1 + ‖ω‖ ^ 2 := by nlinarith [norm_nonneg ω, sq_nonneg (1 - ‖ω‖)]
    have h2 : (1 + ‖ω‖ ^ 2) ^ (-θ 1) ≤ ((1 + ‖ω‖) ^ 2 / 2) ^ (-θ 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    have e : ((1 + ‖ω‖) ^ 2 / 2) ^ (-θ 1) = (2 : ℝ) ^ θ 1 * (1 + ‖ω‖) ^ (-(2 * θ 1)) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul hp.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      push_cast; ring_nf
    have h22 : (2 : ℝ) ^ θ 1 ≤ 4 := by
      calc (2 : ℝ) ^ θ 1 ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
        _ = 4 := by norm_num
    have h3 : Real.exp (θ 0) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [(abs_lt.1 h0).2])
    have hq : 0 ≤ (1 + ‖ω‖) ^ (-(2 * θ 1)) := by positivity
    calc Real.exp (θ 0) * (1 + ‖ω‖ ^ 2) ^ (-θ 1) ≤ Real.exp 1 * ((2 : ℝ) ^ θ 1 * (1 + ‖ω‖) ^ (-(2 * θ 1))) := by
          rw [← e]; exact mul_le_mul h3 h2 (by positivity) (Real.exp_pos _).le
      _ ≤ Real.exp 1 * (4 * (1 + ‖ω‖) ^ (-(2 * θ 1))) := by gcongr
      _ = 4 * Real.exp 1 * (1 + ‖ω‖) ^ (-(2 * θ 1)) := by ring
  nuis θ _ η hη η' hη' ω := by
    rw [mem_singleton_iff.1 hη, mem_singleton_iff.1 hη']; simp
  grad θ hθ η _ ω hω := by
    have hP : (1 : ℝ) + ‖ω‖ ^ 2 ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · have h := hasFDerivAt_log_affine (θ 0) (b2 (θ 1)) 1 hP
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun ξ => rfl)
    · have h1 := (Θcw_coords hθ).2
      have hβ0 : 0 ≤ θ 1 := by linarith [(abs_lt.1 h1).1]
      have hβ1 : θ 1 ≤ 5 / 4 := by linarith [(abs_lt.1 h1).2]
      have hn : ‖innerSL ℝ ω‖ = ‖ω‖ := innerSL_apply_norm ℝ ω
      have hp : 0 < 1 + ‖ω‖ ^ 2 := by positivity
      have hq : 0 < 1 + ‖ω‖ := by positivity
      rw [w2Lω, b2_of_Θcw hθ, norm_smul, norm_smul, norm_smul, hn, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg hβ0, abs_of_pos (inv_pos.2 hp), abs_of_pos two_pos]
      have key : 2 * ‖ω‖ * (1 + ‖ω‖) ≤ 4 * (1 + ‖ω‖ ^ 2) := by nlinarith [norm_nonneg ω, sq_nonneg (‖ω‖ - 1)]
      have h2 : (1 + ‖ω‖ ^ 2)⁻¹ * (2 * ‖ω‖) ≤ 4 * (1 + ‖ω‖)⁻¹ := by
        rw [inv_mul_eq_div, div_le_iff₀ hp,
          show 4 * (1 + ‖ω‖)⁻¹ * (1 + ‖ω‖ ^ 2) = 4 * (1 + ‖ω‖ ^ 2) / (1 + ‖ω‖) by field_simp,
          le_div_iff₀ hq]
        linarith
      calc θ 1 * ((1 + ‖ω‖ ^ 2)⁻¹ * (2 * ‖ω‖)) ≤ θ 1 * (4 * (1 + ‖ω‖)⁻¹) := by gcongr
        _ ≤ 5 / 4 * (4 * (1 + ‖ω‖)⁻¹) := by gcongr
        _ = 5 * (1 + ‖ω‖)⁻¹ := by ring
  cb_pos := mul_pos (bandCv_pos one_pos) (by
    have : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    positivity)
  band θ hθ η hη K hK _ a := by
    show bandCv 1 * (Real.log (3 / 2) / 2) ^ 2 * min ((θ 1 - 1) ^ 2) 1 ≤
      (∫ ω in closedAnnulus (K / 2) K, min ((w2fam.ℓ θ η ω - w2fam.ℓ w2fam.ϑ0 w2fam.η0 ω - a) ^ 2) 1) / K ^ 1
    have hθc : θ ∈ Θcw := ball_subset_ball (by norm_num) hθ
    have hK0 : 0 < K := by linarith
    have hη0 : η = 0 := mem_singleton_iff.1 hη
    have h := band_log_affine_lower (d := 1) one_pos hK0 (θ 0 - a) (θ 1 - 1) (a := 1) zero_le_one
      (by nlinarith)
    have hfun : (fun ω : E1 => min ((w2fam.ℓ θ η ω - w2fam.ℓ w2fam.ϑ0 w2fam.η0 ω - a) ^ 2) 1) =
        fun ω => min ((θ 0 - a - (θ 1 - 1) * Real.log (1 + ‖ω‖ ^ 2)) ^ 2) 1 := by
      funext ω
      show min ((w2ℓ θ η ω - w2ℓ ![0, 1] 0 ω - a) ^ 2) 1 = _
      simp only [w2ℓ, b2_of_Θcw hθc, Matrix.cons_val_zero, Matrix.cons_val_one, b2_one]
      congr 2
      show _ = θ 0 - a - (θ 1 - 1) * Real.log (1 + ‖ω‖ ^ 2)
      ring
    rw [hfun]
    refine le_trans ?_ h
    have hc : Real.log (3 / 2) / 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); linarith
    have hc0 : 0 ≤ Real.log (3 / 2) / 2 := by
      have : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num); positivity
    have hmin : (Real.log (3 / 2) / 2) ^ 2 * min ((θ 1 - 1) ^ 2) 1 ≤
        min (((θ 1 - 1) * Real.log (3 / 2) / 2) ^ 2) 1 := by
      have hc2 : (Real.log (3 / 2) / 2) ^ 2 ≤ 1 := by nlinarith
      refine le_min ?_ ?_
      · calc (Real.log (3 / 2) / 2) ^ 2 * min ((θ 1 - 1) ^ 2) 1
            ≤ (Real.log (3 / 2) / 2) ^ 2 * (θ 1 - 1) ^ 2 :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
          _ = ((θ 1 - 1) * Real.log (3 / 2) / 2) ^ 2 := by ring
      · calc (Real.log (3 / 2) / 2) ^ 2 * min ((θ 1 - 1) ^ 2) 1 ≤ 1 * 1 :=
            mul_le_mul hc2 (min_le_right _ _) (le_min (sq_nonneg _) zero_le_one) zero_le_one
          _ = 1 := one_mul 1
    have hcv := (bandCv_pos (d := 1) one_pos).le
    calc bandCv 1 * (Real.log (3 / 2) / 2) ^ 2 * min ((θ 1 - 1) ^ 2) 1
        = bandCv 1 * ((Real.log (3 / 2) / 2) ^ 2 * min ((θ 1 - 1) ^ 2) 1) := by ring
      _ ≤ bandCv 1 * min (((θ 1 - 1) * Real.log (3 / 2) / 2) ^ 2) 1 :=
          mul_le_mul_of_nonneg_left hmin hcv

end MLEJets.NlBeta.Witness
