import MLEJets.Bridge.P1CorVerifyDQumleWitness
import MLEJets.NlBetaQuEnvR
import MLEJets.NlBetaQuGrad

/-!
# The witness `w2fam` satisfies `QuNearG` (the ω-gradient input of (ID1) for `r^≤`)

For `w2fam` (`ℓ_θ(ω) = θ_τ − b(θ_β)log(1+|ω|²)`, `d = 1`, `b(β) = β` on `Θ_c = ball(ϑ₀, 1/16)`), the centred log
ratio is `Φ_θ(ω) = θ_τ − (θ_β − 1)G(|ω|)`, `G(s) = log(1+s²) − 2log(1+s)`, with `|G'(s)| ≤ 4(1+s)⁻¹`. Hence
**`w2_QuNearG`**: `QuNearG Θ_c γ 4 L_g` with `L_g = −(θ_β−1)G'(|ω|)·∇|ω|` — the hypothesis `QuNearG` of
`cor_verify_d_qumle_ball` (and `_qlow`, `_band`) is satisfiable, jointly with `w2_QuNearF`, `w2_QuNearF2`; and
**`w2_QuNearF3`**: the joint `C²` regularity and F(iii) at every point (`QuNearF3`, the input of the final
`cor_verify_d_qumle_F3`) hold too (`w2_near_inputs_F3`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta.Witness

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1 MLEJets.Part1Lower
  GaussianLean.Skeleton

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- `G(s) = log(1+s²) − 2log(1+s)`. -/
def Gw (s : ℝ) : ℝ := Real.log (1 + s ^ 2) - 2 * Real.log (1 + s)

/-- `G'(s) = 2s/(1+s²) − 2/(1+s)`. -/
def Gw' (s : ℝ) : ℝ := 2 * s / (1 + s ^ 2) - 2 / (1 + s)

lemma hasDerivAt_Gw {s : ℝ} (hs : 0 ≤ s) : HasDerivAt Gw (Gw' s) s := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_pow 2 s).const_add 1)
  have h2 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := by simpa using (hasDerivAt_id s).const_add 1
  have h1' := h1.log (by positivity)
  have h2' := (h2.log (by linarith)).const_mul 2
  have := h1'.sub h2'
  convert this using 1
  · funext x; simp only [Gw, Pi.sub_apply]
  · rw [Gw']; ring

lemma abs_Gw'_le {s : ℝ} (hs : 0 ≤ s) : |Gw' s| ≤ 4 * (1 + s)⁻¹ := by
  have hs1 : 0 < 1 + s := by linarith
  have hs2 : 0 < 1 + s ^ 2 := by positivity
  have a1 : 0 ≤ 2 * s / (1 + s ^ 2) := by positivity
  have a2 : 2 * s / (1 + s ^ 2) ≤ 4 * (1 + s)⁻¹ := by
    rw [div_le_iff₀ hs2, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hs1]
    nlinarith
  have b1 : 0 ≤ 2 / (1 + s) := by positivity
  have b2 : 2 / (1 + s) ≤ 4 * (1 + s)⁻¹ := by
    rw [div_eq_mul_inv]; have := inv_pos.2 hs1; nlinarith
  unfold Gw'
  rw [abs_le]; constructor <;> linarith

/-- The ω-gradient of the centred log ratio of `w2fam`. -/
def Lgw (θ : Fin 2 → ℝ) (ω : E1) : E1 →L[ℝ] ℝ :=
  (-(θ 1 - 1) * Gw' ‖ω‖) • fderiv ℝ (fun x : E1 => ‖x‖) ω

lemma b2_near {θ : Fin 2 → ℝ} (hθ : θ ∈ Θcw) : b2 (θ 1) = θ 1 := by
  simp only [b2, ite_eq_left (Θcw_beta hθ).le]

/-- **`w2fam` satisfies `QuNearG`** on `Θ_c` with `C_G = 4` (any `γ`). -/
theorem w2_QuNearG (γ : Fin 2 → ℝ) : w2fam.QuNearG Θcw γ 4 Lgw where
  nonneg := by norm_num
  deriv θ hθ ω hω := by
    have hfun : (fun ω : E1 => w2fam.ℓ θ w2fam.η0 ω - w2fam.ℓ w2fam.ϑ0 w2fam.η0 ω +
        2 * (θ w2fam.iβ - w2fam.ϑ0 w2fam.iβ) * Real.log (1 + ‖ω‖)) =
        fun ω => θ 0 + (-(θ 1 - 1)) * Gw ‖ω‖ := by
      funext ω
      show w2ℓ θ 0 ω - w2ℓ ![0, 1] 0 ω + 2 * (θ 1 - (![0, 1] : Fin 2 → ℝ) 1) * Real.log (1 + ‖ω‖) = _
      simp only [w2ℓ, b2_near hθ, Gw]
      have e0 : (![0, 1] : Fin 2 → ℝ) 0 = 0 := rfl
      have e1 : (![0, 1] : Fin 2 → ℝ) 1 = 1 := rfl
      rw [e0, e1, b2_one]; ring
    rw [hfun]
    have hn : HasFDerivAt (fun x : E1 => ‖x‖) (fderiv ℝ (fun x : E1 => ‖x‖) ω) ω :=
      (differentiableAt_id.norm ℝ hω).hasFDerivAt
    have hG := (hasDerivAt_Gw (norm_nonneg ω)).comp_hasFDerivAt ω hn
    have := (hG.const_mul (-(θ 1 - 1))).const_add (θ 0)
    refine this.congr_fderiv ?_
    unfold Lgw
    rw [smul_smul]
  bound θ hθ ω hω := by
    have hn1 : ‖fderiv ℝ (fun x : E1 => ‖x‖) ω‖ = 1 := norm_fderiv_norm (differentiableAt_id.norm ℝ hω)
    have hsum : ∑ j : Fin 2, (if j = w2fam.iτ ∨ j = w2fam.iβ then 0 else |θ j - w2fam.ϑ0 j|) *
        wP (γ j + 1) ω = 0 := by
      rw [Fin.sum_univ_two]
      have h0 : (0 : Fin 2) = w2fam.iτ := rfl
      have h1 : (1 : Fin 2) = w2fam.iβ := rfl
      simp [← h0, ← h1]
    rw [hsum, add_zero]
    have e1 : w2fam.ϑ0 w2fam.iβ = 1 := rfl
    have e2 : θ w2fam.iβ = θ 1 := rfl
    rw [e1, e2]
    simp only [Lgw]
    rw [norm_smul, hn1, mul_one, Real.norm_eq_abs, abs_mul, abs_neg]
    have := abs_Gw'_le (norm_nonneg ω)
    have h0 := abs_nonneg (θ 1 - 1)
    calc |θ 1 - 1| * |Gw' ‖ω‖| ≤ |θ 1 - 1| * (4 * (1 + ‖ω‖)⁻¹) := mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring

/-- **`w2fam` satisfies `QuNearF3`** (joint `C²` regularity and F(iii) at every point of `Θ_c`), `C_G = 4`. -/
theorem w2_QuNearF3 (γ : Fin 2 → ℝ) : w2fam.QuNearF3 Θcw γ 4 where
  nonneg := by norm_num
  smooth θ hθ ω hω := by
    have hloc : w2fam.Fj =ᶠ[𝓝 (θ, ω)] fun p : (Fin 2 → ℝ) × E1 =>
        p.1 0 - p.1 1 * Real.log (1 + ‖p.2‖ ^ 2) := by
      have hopen : IsOpen {p : (Fin 2 → ℝ) × E1 | 7 / 8 < p.1 1} :=
        isOpen_lt continuous_const ((continuous_apply 1).comp continuous_fst)
      filter_upwards [hopen.mem_nhds (show (θ, ω) ∈ {p : (Fin 2 → ℝ) × E1 | 7 / 8 < p.1 1} from Θcw_beta hθ)]
        with p hp
      show w2ℓ p.1 w2fam.η0 p.2 = _
      simp only [w2ℓ, b2, ite_eq_left (le_of_lt hp)]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
    have h1 : ContDiff ℝ 2 fun p : (Fin 2 → ℝ) × E1 => p.1 0 := by fun_prop
    have h2 : ContDiff ℝ 2 fun p : (Fin 2 → ℝ) × E1 => p.1 1 := by fun_prop
    have h3 : ContDiff ℝ 2 fun p : (Fin 2 → ℝ) × E1 => 1 + ‖p.2‖ ^ 2 :=
      contDiff_const.add (contDiff_norm_sq ℝ |>.comp contDiff_snd)
    have h4 : ContDiffAt ℝ 2 (fun p : (Fin 2 → ℝ) × E1 => Real.log (1 + ‖p.2‖ ^ 2)) (θ, ω) :=
      h3.contDiffAt.log (by positivity)
    exact h1.contDiffAt.sub (h2.contDiffAt.mul h4)
  gradβ θ hθ ω hω := by
    have hfun : (fun ω' => w2fam.Dℓ θ w2fam.η0 ω' (Pi.single w2fam.iβ 1)) = w2fam.sc w2fam.iβ := by
      funext ω'
      show w2Dℓ θ 0 ω' (Pi.single 1 1) = w2Dℓ ![0, 1] 0 ω' (Pi.single 1 1)
      rw [w2Dℓ_apply, w2Dℓ_apply, b2'_near (Θcw_beta hθ)]
      have e1 : (![0, 1] : Fin 2 → ℝ) 1 = 1 := rfl
      rw [e1, b2'_one]
    rw [hfun]
    exact w2_hβgrad ω
  gradj θ hθ j h0 h1 ω hω := (w2_vac h0 h1).elim

/-- **The model inputs of the near region and of (ID1) on the witness**: `QuNearF`, `QuNearF2` and `QuNearG` hold
jointly for `w2fam` on `Θ_c = ball(ϑ₀, 1/16)`, `H = {0}`. -/
theorem w2_near_inputs :
    w2fam.QuNearF Θcw {0} (fun j => wP ((fun _ : Fin 2 => (0 : ℝ)) j)) (1 / 8) (Real.log 2) 0 ∧
      w2fam.QuNearF2 Θcw {0} (fun j => wP ((fun _ : Fin 2 => (0 : ℝ)) j)) (Real.log 2) (fun _ _ _ _ => 0) ∧
      w2fam.QuNearG Θcw (fun _ => 0) 4 Lgw :=
  ⟨w2_QuNearF, w2_QuNearF2, w2_QuNearG _⟩

/-- **All model inputs of the final `cor_verify_d_qumle_F3` on the witness**: `QuNearF ∧ QuNearF2 ∧ QuNearF3`. -/
theorem w2_near_inputs_F3 :
    w2fam.QuNearF Θcw {0} (fun j => wP ((fun _ : Fin 2 => (0 : ℝ)) j)) (1 / 8) (Real.log 2) 0 ∧
      w2fam.QuNearF2 Θcw {0} (fun j => wP ((fun _ : Fin 2 => (0 : ℝ)) j)) (Real.log 2) (fun _ _ _ _ => 0) ∧
      w2fam.QuNearF3 Θcw (fun _ => 0) 4 :=
  ⟨w2_QuNearF, w2_QuNearF2, w2_QuNearF3 _⟩

end MLEJets.NlBeta.Witness
