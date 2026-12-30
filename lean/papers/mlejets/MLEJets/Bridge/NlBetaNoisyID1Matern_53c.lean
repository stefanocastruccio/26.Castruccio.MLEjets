import MLEJets.Bridge.NlBetaNoisyID1Rho_53c
import MLEJets.Bridge.MaternNlBetaBundle_52t

/-!
# `QuNearF3w` (`ass:F`(iii) at every point) for the Matérn `(τ, a, β)` family

Satisfiability of the package extension `QuNearF3w` used by `nlbeta_c_eta0_paper_J_53c`: for any
`P : NlBetaFamily 3 r d` that is the Matérn family `ℓ = τ − β log(a + |ω|²)` on `Θ'` with
`a ≥ a_l > 0` and `|β| ≤ B` on `Θ'`, the `ω`-gradients of the scores satisfy
`|∇_ω∂_βℓ| = 2|ω|/(a+|ω|²) ≤ 2(2 + 1/a_l)(1+|ω|)⁻¹` and `|∇_ω∂_aℓ| = 2|β||ω|/(a+|ω|²)² ≤ C(1+|ω|)^{-3}`
(`w_{γ_a+1}`, `γ_a = 2`).

* **`maternOn_quNearF3w_53c`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.MaternNlBetaR53c

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1 MLEJets.NlBeta GaussianLean.Skeleton
open MLEJets.Bridge.MaternNlBetaR52t

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The `ω`-derivative of `−log(a + |ω|²)`, with `‖G‖ ≤ 2(2 + 1/a_l)(1+|ω|)⁻¹`. -/
lemma grad_neglog_53c {al a : ℝ} (hal : 0 < al) (ha : al ≤ a) (ω : E) :
    ∃ G : E →L[ℝ] ℝ, HasFDerivAt (fun x : E => -Real.log (a + ‖x‖ ^ 2)) G ω ∧
      ‖G‖ ≤ 2 * (2 + 1 / al) * (1 + ‖ω‖)⁻¹ := by
  have ha0 : 0 < a := hal.trans_le ha
  have hX : 0 < a + ‖ω‖ ^ 2 := by positivity
  have hn : HasFDerivAt (fun x : E => a + ‖x‖ ^ 2) (2 • innerSL ℝ ω) ω :=
    (hasStrictFDerivAt_norm_sq ω).hasFDerivAt.const_add _
  have hf := (hn.log hX.ne').neg
  have hY : 0 < 1 + ‖ω‖ := by positivity
  have key : ‖ω‖ * (1 + ‖ω‖) ≤ (2 + 1 / al) * (a + ‖ω‖ ^ 2) := by
    have h1 : ‖ω‖ ≤ (1 + ‖ω‖ ^ 2) := by nlinarith [sq_nonneg (‖ω‖ - 1)]
    have h3 : 1 ≤ a / al := by rw [le_div_iff₀ hal]; linarith
    have e : (2 + 1 / al) * (a + ‖ω‖ ^ 2) = 2 * a + 2 * ‖ω‖ ^ 2 + a / al + ‖ω‖ ^ 2 / al := by ring
    rw [e]
    have : 0 ≤ ‖ω‖ ^ 2 / al := by positivity
    nlinarith [norm_nonneg ω]
  have hfrac : ‖ω‖ * (a + ‖ω‖ ^ 2)⁻¹ ≤ (2 + al⁻¹) * (1 + ‖ω‖)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hX, ← div_eq_mul_inv, mul_comm, ← mul_div_assoc, le_div_iff₀ hY, ← one_div]
    linarith
  refine ⟨_, hf, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  simp
  rw [abs_of_pos hX]
  have hi := abs_real_inner_le_norm ω v
  calc (a + ‖ω‖ ^ 2)⁻¹ * (2 * |inner ℝ ω v|) ≤ (a + ‖ω‖ ^ 2)⁻¹ * (2 * (‖ω‖ * ‖v‖)) := by gcongr
    _ = 2 * (‖ω‖ * (a + ‖ω‖ ^ 2)⁻¹) * ‖v‖ := by ring
    _ ≤ 2 * ((2 + al⁻¹) * (1 + ‖ω‖)⁻¹) * ‖v‖ := by gcongr
    _ = _ := by ring

/-- `2x(1+x)³ ≤ 16max(1, a_l⁻²)(a + x²)²` for `x ≥ 0`, `a ≥ a_l > 0`. -/
lemma poly_ineq_53c {al a x : ℝ} (hal : 0 < al) (ha : al ≤ a) (hx : 0 ≤ x) :
    2 * x * (1 + x) ^ 3 ≤ 16 * max 1 (1 / al ^ 2) * (a + x ^ 2) ^ 2 := by
  have ha0 : 0 < a := hal.trans_le ha
  have hM : 1 ≤ max 1 (1 / al ^ 2) := le_max_left _ _
  rcases le_total x 1 with h1 | h1
  · have hL : 2 * x * (1 + x) ^ 3 ≤ 16 := by
      have : (1 + x) ^ 3 ≤ 8 := by nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 1 + x) (by linarith : 1 + x ≤ 2) 3]
      nlinarith
    have hR : 16 ≤ 16 * max 1 (1 / al ^ 2) * (a + x ^ 2) ^ 2 := by
      have h2 : al ^ 2 ≤ (a + x ^ 2) ^ 2 := pow_le_pow_left₀ hal.le (by nlinarith) 2
      have h3 : 1 / al ^ 2 * al ^ 2 = 1 := by field_simp
      have h4 : 1 ≤ max 1 (1 / al ^ 2) * (a + x ^ 2) ^ 2 := by
        calc (1 : ℝ) = 1 / al ^ 2 * al ^ 2 := h3.symm
          _ ≤ max 1 (1 / al ^ 2) * (a + x ^ 2) ^ 2 :=
              mul_le_mul (le_max_right _ _) h2 (by positivity) (by positivity)
      nlinarith
    linarith
  · have h2 : (1 + x) ^ 3 ≤ 8 * x ^ 3 := by
      have : 1 + x ≤ 2 * x := by linarith
      calc (1 + x) ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
        _ = 8 * x ^ 3 := by ring
    have h3 : 2 * x * (1 + x) ^ 3 ≤ 16 * x ^ 4 := by nlinarith
    have h4 : x ^ 4 ≤ (a + x ^ 2) ^ 2 := by nlinarith
    have h5 : 16 * x ^ 4 ≤ 16 * max 1 (1 / al ^ 2) * (a + x ^ 2) ^ 2 := by
      have : (a + x ^ 2) ^ 2 ≤ max 1 (1 / al ^ 2) * (a + x ^ 2) ^ 2 :=
        le_mul_of_one_le_left (by positivity) hM
      nlinarith
    linarith

/-- The `ω`-derivative of `−c/(a + |ω|²)`, with `‖G‖ ≤ |c|·16max(1,a_l⁻²)(1+|ω|)^{-3}`. -/
lemma grad_negInv_53c {al a : ℝ} (hal : 0 < al) (ha : al ≤ a) (c : ℝ) (ω : E) :
    ∃ G : E →L[ℝ] ℝ, HasFDerivAt (fun x : E => -(c / (a + ‖x‖ ^ 2))) G ω ∧
      ‖G‖ ≤ |c| * (16 * max 1 (1 / al ^ 2)) * GaussianLean.R1.wP 3 ω := by
  have ha0 : 0 < a := hal.trans_le ha
  have hX : 0 < a + ‖ω‖ ^ 2 := by positivity
  have hn : HasFDerivAt (fun x : E => a + ‖x‖ ^ 2) (2 • innerSL ℝ ω) ω :=
    (hasStrictFDerivAt_norm_sq ω).hasFDerivAt.const_add _
  have hinv := (hasDerivAt_inv hX.ne').comp_hasFDerivAt ω hn
  have hf0 := (hinv.const_mul c).neg
  have hf := hf0.congr_of_eventuallyEq (f₁ := fun x : E => -(c / (a + ‖x‖ ^ 2)))
    (Eventually.of_forall fun x => by simp [Function.comp, div_eq_mul_inv])
  have hY : 0 < 1 + ‖ω‖ := by positivity
  have hw : GaussianLean.R1.wP 3 ω = ((1 + ‖ω‖) ^ 3)⁻¹ := by
    unfold GaussianLean.R1.wP
    rw [Real.rpow_neg hY.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hP := poly_ineq_53c hal ha (norm_nonneg ω)
  set Cm := 16 * max 1 (1 / al ^ 2)
  have hfrac : 2 * ‖ω‖ * ((a + ‖ω‖ ^ 2) ^ 2)⁻¹ ≤ Cm * ((1 + ‖ω‖) ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨_, hf, ContinuousLinearMap.opNorm_le_bound _ (by rw [hw]; positivity) fun v => ?_⟩
  simp
  have hi := abs_real_inner_le_norm ω v
  rw [hw]
  calc |c| * (((a + ‖ω‖ ^ 2) ^ 2)⁻¹ * (2 * |inner ℝ ω v|))
      ≤ |c| * (((a + ‖ω‖ ^ 2) ^ 2)⁻¹ * (2 * (‖ω‖ * ‖v‖))) := by gcongr
    _ = |c| * (2 * ‖ω‖ * ((a + ‖ω‖ ^ 2) ^ 2)⁻¹) * ‖v‖ := by ring
    _ ≤ |c| * (Cm * ((1 + ‖ω‖) ^ 3)⁻¹) * ‖v‖ := by gcongr
    _ = _ := by ring

open MLEJets.NlBeta.NlBetaFamily in
set_option maxHeartbeats 2000000 in
/-- **`ass:F`(iii) at every point for the Matérn family** (`QuNearF3w` with `γ ≡ 2`), on any `Θ'` where
`MaternOn_52t` holds with `a ≥ a_l > 0` and `|β| ≤ B`. -/
theorem maternOn_quNearF3w_53c {r : ℕ} {P : NlBetaFamily 3 r d} {Θ' : Set (Fin 3 → ℝ)}
    (h : MaternOn_52t P Θ') {al B : ℝ} (hal : 0 < al) (hA : ∀ θ ∈ Θ', al ≤ θ 1) (hB : ∀ θ ∈ Θ', |θ 2| ≤ B) :
    P.QuNearF3w Θ' (fun _ => 2) (max (2 * (2 + 1 / al)) (max B 0 * (16 * max 1 (1 / al ^ 2)))) := by
  have hfun : ∀ θ ∈ Θ', ∀ a : Fin 3, (fun ω' => P.Dℓ θ P.η0 ω' (Pi.single a 1)) =
      fun ω' => (Pi.single a (1 : ℝ) : Fin 3 → ℝ) 0 -
        Real.log (θ 1 + ‖ω'‖ ^ 2) * (Pi.single a (1 : ℝ) : Fin 3 → ℝ) 2 -
        θ 2 / (θ 1 + ‖ω'‖ ^ 2) * (Pi.single a (1 : ℝ) : Fin 3 → ℝ) 1 := fun θ hθ a => by
    funext ω'; rw [h.Dℓ_eq_52t hθ, mDℓ_apply]
  have h2f : ∀ θ ∈ Θ', (fun ω' => P.Dℓ θ P.η0 ω' (Pi.single 2 1)) = fun ω' : E => -Real.log (θ 1 + ‖ω'‖ ^ 2) :=
    fun θ hθ => by rw [hfun θ hθ]; funext ω'; simp [Pi.single_apply]
  have h1f : ∀ θ ∈ Θ', (fun ω' => P.Dℓ θ P.η0 ω' (Pi.single 1 1)) = fun ω' : E => -(θ 2 / (θ 1 + ‖ω'‖ ^ 2)) :=
    fun θ hθ => by rw [hfun θ hθ]; funext ω'; simp [Pi.single_apply]
  have h0f : ∀ θ ∈ Θ', (fun ω' => P.Dℓ θ P.η0 ω' (Pi.single 0 1)) = fun _ : E => (1 : ℝ) :=
    fun θ hθ => by rw [hfun θ hθ]; funext ω'; simp [Pi.single_apply]
  set Cm := 16 * max 1 (1 / al ^ 2)
  refine ⟨by positivity, fun θ hθ a ω _ => ?_, fun θ hθ ω _ => ?_, fun θ hθ j hjτ hjβ ω _ => ?_⟩
  · fin_cases a
    · rw [show ((⟨0, by norm_num⟩ : Fin 3)) = 0 from rfl, h0f θ hθ]; exact differentiableAt_const _
    · rw [show ((⟨1, by norm_num⟩ : Fin 3)) = 1 from rfl, h1f θ hθ]
      obtain ⟨G, hG, -⟩ := grad_negInv_53c (d := d) hal (hA θ hθ) (θ 2) ω
      exact hG.differentiableAt
    · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, h2f θ hθ]
      obtain ⟨G, hG, -⟩ := grad_neglog_53c (d := d) hal (hA θ hθ) ω
      exact hG.differentiableAt
  · rw [h.iβ, h2f θ hθ]
    obtain ⟨G, hG, hGn⟩ := grad_neglog_53c (d := d) hal (hA θ hθ) ω
    rw [hG.fderiv]
    exact hGn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [h.iτ] at hjτ
    rw [h.iβ] at hjβ
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1
    rw [h1f θ hθ]
    obtain ⟨G, hG, hGn⟩ := grad_negInv_53c (d := d) hal (hA θ hθ) (θ 2) ω
    rw [hG.fderiv]
    have hw0 : 0 ≤ GaussianLean.R1.wP 3 ω := by unfold GaussianLean.R1.wP; positivity
    have h23 : ((fun _ : Fin 3 => (2 : ℝ)) 1 + 1) = 3 := by norm_num
    rw [h23]
    have hBt : |θ 2| ≤ max B 0 := (hB θ hθ).trans (le_max_left _ _)
    calc ‖G‖ ≤ |θ 2| * Cm * GaussianLean.R1.wP 3 ω := hGn
      _ ≤ max B 0 * Cm * GaussianLean.R1.wP 3 ω := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hw0

end MLEJets.Bridge.MaternNlBetaR53c
