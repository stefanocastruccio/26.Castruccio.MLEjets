import MLEJets.QuFarFR1W
import MLEJets.NlSparseRowsBandB

/-!
# The smoothed upper brackets are in the class of `lem:nlsparse`(b)

Paper: `supp/tool_far.tex`, the class `𝒢` before `lem:nlsparse` ("the bounds at the beginning of
`sec:far-brackets`, some smoothness in `[b₋, β₊ + 1]` and fixed constants; it contains `f₀` and the upper brackets").
General: a density `f = e^ℓ` with `ℓ` differentiable, `|∇ℓ| ≤ G(1+|ω|)^{-1}`, even, with two-sided power bounds of
exponent `2β`; its smoothed bracket `g = fe^{aX̃}`, `X̃ = 2 + ½log(1+|ω|²)`, `0 ≤ a ≤ 1`:

* `densityRatio_of_power`: `DensityRatio` from two-sided power bounds (Peetre's inequality).
* `hasFDerivAt_brS`, `norm_fderiv_brS_le`: `∇X̃ = (1+|ω|²)^{-1}⟨ω,·⟩`, `|∇X̃| ≤ 2(1+|ω|)^{-1}`.
* **`bracket_class`**: `g` has the two-sided power bound with exponent `2(β - a/2)` and constants `c_P/2`, `C_Pe²`,
  `DensityRatio` with `M = 2β₊`, `LogGrad` with `G + 2`, and is even.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.QuFar

open MeasureTheory Real GaussianLean GaussianLean.Taper
open scoped InnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`DensityRatio` from two-sided power bounds** (Peetre: `1+|η| ≤ (1+|ω|)(1+|ω-η|)`). -/
lemma densityRatio_of_power {g : E → ℝ} (hpos : ∀ ω, 0 < g ω) (hm : Measurable g) {cl Cu b Mr : ℝ}
    (hcl : 0 < cl) (hb : 0 ≤ b) (hbM : 2 * b ≤ Mr) (hlo : ∀ ω, cl * (1 + ‖ω‖) ^ (-(2 * b)) ≤ g ω)
    (hhi : ∀ ω, g ω ≤ Cu * (1 + ‖ω‖) ^ (-(2 * b))) : DensityRatio g (Cu / cl) Mr where
  pos := hpos
  meas := hm
  Mf_nonneg := by linarith
  ratio ω η := by
    have h1 : 0 < 1 + ‖ω‖ := by positivity
    have h2 : 0 < 1 + ‖η‖ := by positivity
    have h3 : 1 ≤ 1 + ‖ω - η‖ := by linarith [norm_nonneg (ω - η)]
    have hCu : 0 ≤ Cu := by
      have := (hpos ω).le.trans (hhi ω)
      exact nonneg_of_mul_nonneg_left this (by positivity)
    have hpe : 1 + ‖η‖ ≤ (1 + ‖ω‖) * (1 + ‖ω - η‖) := by
      have : ‖η‖ ≤ ‖ω‖ + ‖ω - η‖ := by
        have := norm_sub_le ω (ω - η); simp only [sub_sub_cancel] at this; linarith
      nlinarith [norm_nonneg ω, norm_nonneg (ω - η)]
    have hpow : (1 + ‖η‖) ^ (2 * b) ≤ (1 + ‖ω‖) ^ (2 * b) * (1 + ‖ω - η‖) ^ Mr := by
      calc (1 + ‖η‖) ^ (2 * b) ≤ ((1 + ‖ω‖) * (1 + ‖ω - η‖)) ^ (2 * b) :=
            rpow_le_rpow h2.le hpe (by linarith)
        _ = (1 + ‖ω‖) ^ (2 * b) * (1 + ‖ω - η‖) ^ (2 * b) := mul_rpow h1.le (by linarith)
        _ ≤ (1 + ‖ω‖) ^ (2 * b) * (1 + ‖ω - η‖) ^ Mr := by
            gcongr
    have hgη : (1 + ‖η‖) ^ (-(2 * b)) ≤ g η / cl := by
      rw [le_div_iff₀ hcl, mul_comm]; exact hlo η
    have e1 : (1 + ‖ω‖) ^ (-(2 * b)) = ((1 + ‖ω‖) ^ (2 * b))⁻¹ := rpow_neg h1.le _
    have e2 : (1 + ‖η‖) ^ (-(2 * b)) = ((1 + ‖η‖) ^ (2 * b))⁻¹ := rpow_neg h2.le _
    have hA : 0 < (1 + ‖ω‖) ^ (2 * b) := rpow_pos_of_pos h1 _
    have hB : 0 < (1 + ‖η‖) ^ (2 * b) := rpow_pos_of_pos h2 _
    have key : (1 + ‖ω‖) ^ (-(2 * b)) ≤ (1 + ‖ω - η‖) ^ Mr * (1 + ‖η‖) ^ (-(2 * b)) := by
      rw [e1, e2, inv_le_iff_one_le_mul₀ hA]
      have e3 : (1 + ‖ω - η‖) ^ Mr * ((1 + ‖η‖) ^ (2 * b))⁻¹ * (1 + ‖ω‖) ^ (2 * b) =
          (1 + ‖ω‖) ^ (2 * b) * (1 + ‖ω - η‖) ^ Mr / (1 + ‖η‖) ^ (2 * b) := by field_simp
      rw [e3, one_le_div hB]; exact hpow
    calc g ω ≤ Cu * (1 + ‖ω‖) ^ (-(2 * b)) := hhi ω
      _ ≤ Cu * ((1 + ‖ω - η‖) ^ Mr * (1 + ‖η‖) ^ (-(2 * b))) := mul_le_mul_of_nonneg_left key hCu
      _ ≤ Cu * ((1 + ‖ω - η‖) ^ Mr * (g η / cl)) := by gcongr
      _ = Cu / cl * (1 + ‖ω - η‖) ^ Mr * g η := by ring

lemma hasFDerivAt_brS (ω : E) :
    HasFDerivAt (brS (d := d)) ((1 + ‖ω‖ ^ 2)⁻¹ • innerSL ℝ ω) ω := by
  have hP : (1 : ℝ) + ‖ω‖ ^ 2 ≠ 0 := by positivity
  have hd := (((hasStrictFDerivAt_norm_sq ω).hasFDerivAt.const_add 1).log hP).const_mul (1 / 2 : ℝ)
  have := hd.const_add 2
  have hfun : (brS (d := d)) = fun x => 2 + 1 / 2 * Real.log (1 + ‖x‖ ^ 2) := by
    funext x; unfold brS; ring
  rw [hfun]
  convert this using 1
  ext v
  simp
  ring

lemma differentiable_brS : Differentiable ℝ (brS (d := d)) := fun ω => (hasFDerivAt_brS ω).differentiableAt

lemma norm_fderiv_brS_le (ω : E) : ‖(1 + ‖ω‖ ^ 2)⁻¹ • innerSL ℝ ω‖ ≤ 2 * (1 + ‖ω‖)⁻¹ := by
  have hp : 0 < 1 + ‖ω‖ ^ 2 := by positivity
  have hq : 0 < 1 + ‖ω‖ := by positivity
  rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), inv_mul_eq_div,
    div_le_iff₀ hp, show 2 * (1 + ‖ω‖)⁻¹ * (1 + ‖ω‖ ^ 2) = 2 * (1 + ‖ω‖ ^ 2) / (1 + ‖ω‖) by field_simp,
    le_div_iff₀ hq]
  nlinarith [norm_nonneg ω, sq_nonneg (‖ω‖ - 1)]

/-- **The smoothed bracket `fe^{aX̃}` is in the class of `lem:nlsparse`(b)** (see the module docstring). -/
theorem bracket_class {ℓ : E → ℝ} (hℓd : Differentiable ℝ ℓ) {G : ℝ}
    (hG : ∀ ω, ‖fderiv ℝ ℓ ω‖ ≤ G * (1 + ‖ω‖)⁻¹) (hev : ∀ ω, ℓ (-ω) = ℓ ω) {cP CP β Mr a : ℝ} (hcP : 0 < cP)
    (hlo : ∀ ω, cP * (1 + ‖ω‖) ^ (-(2 * β)) ≤ Real.exp (ℓ ω))
    (hhi : ∀ ω, Real.exp (ℓ ω) ≤ CP * (1 + ‖ω‖) ^ (-(2 * β)))
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hab : a ≤ 2 * β) (hβM : 2 * β ≤ Mr) :
    DensityRatio (fun ω => Real.exp (ℓ ω) * Real.exp (a * brS ω)) (CP * Real.exp 2 / cP) Mr ∧
      LogGrad (fun ω => Real.exp (ℓ ω) * Real.exp (a * brS ω)) (G + 2) ∧
      (∀ ω, (fun ω => Real.exp (ℓ ω) * Real.exp (a * brS ω)) (-ω) =
        (fun ω => Real.exp (ℓ ω) * Real.exp (a * brS ω)) ω) ∧
      (∀ ω, cP * (1 + ‖ω‖) ^ (-(2 * (β - a / 2))) ≤ Real.exp (ℓ ω) * Real.exp (a * brS ω)) ∧
      (∀ ω, Real.exp (ℓ ω) * Real.exp (a * brS ω) ≤ CP * Real.exp 2 * (1 + ‖ω‖) ^ (-(2 * (β - a / 2)))) := by
  set g : E → ℝ := fun ω => Real.exp (ℓ ω) * Real.exp (a * brS ω) with hg
  have hgpos : ∀ ω, 0 < g ω := fun ω => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hgd : Differentiable ℝ g := (hℓd.exp).mul ((differentiable_brS.const_mul a).exp)
  have hlo' : ∀ ω, cP * (1 + ‖ω‖) ^ (-(2 * (β - a / 2))) ≤ g ω := by
    intro ω
    have h1 : 0 < 1 + ‖ω‖ := by positivity
    have hl0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
    have hexp : (1 + ‖ω‖) ^ a ≤ Real.exp (a * brS ω) := by
      rw [rpow_def_of_pos h1]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (brW_le_brS ω) ha0
      unfold brW at this; nlinarith
    rw [show -(2 * (β - a / 2)) = -(2 * β) + a by ring, rpow_add h1]
    calc cP * ((1 + ‖ω‖) ^ (-(2 * β)) * (1 + ‖ω‖) ^ a) = cP * (1 + ‖ω‖) ^ (-(2 * β)) * (1 + ‖ω‖) ^ a := by ring
      _ ≤ g ω := mul_le_mul (hlo ω) hexp (by positivity) (Real.exp_pos _).le
  have hhi' : ∀ ω, g ω ≤ CP * Real.exp 2 * (1 + ‖ω‖) ^ (-(2 * (β - a / 2))) := by
    intro ω
    have h1 : 0 < 1 + ‖ω‖ := by positivity
    have hexp : Real.exp (a * brS ω) ≤ Real.exp 2 * (1 + ‖ω‖) ^ a := by
      rw [rpow_def_of_pos h1, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (brS_le ω) ha0
      nlinarith
    have hCP : 0 ≤ CP := by
      have := (Real.exp_pos (ℓ ω)).le.trans (hhi ω)
      exact nonneg_of_mul_nonneg_left this (by positivity)
    rw [show -(2 * (β - a / 2)) = -(2 * β) + a by ring, rpow_add h1]
    calc g ω ≤ CP * (1 + ‖ω‖) ^ (-(2 * β)) * (Real.exp 2 * (1 + ‖ω‖) ^ a) :=
          mul_le_mul (hhi ω) hexp (Real.exp_pos _).le (by positivity)
      _ = CP * Real.exp 2 * ((1 + ‖ω‖) ^ (-(2 * β)) * (1 + ‖ω‖) ^ a) := by ring
  refine ⟨?_, ⟨hgd, fun ω => ?_⟩, fun ω => ?_, hlo', hhi'⟩
  · have hb0 : 0 ≤ β - a / 2 := by linarith
    have hbM : 2 * (β - a / 2) ≤ Mr := by linarith
    exact densityRatio_of_power hgpos hgd.continuous.measurable hcP hb0 hbM hlo' hhi'
  · have hfun : (fun x => Real.log (g x)) = fun x => ℓ x + a * brS x := by
      funext x; simp only [hg]
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    rw [hfun]
    have hd := ((hℓd ω).hasFDerivAt).add ((hasFDerivAt_brS ω).const_mul a)
    rw [show (fun x => ℓ x + a * brS x) = ℓ + fun y => a * brS y from rfl, hd.fderiv]
    have hq : 0 ≤ (1 + ‖ω‖)⁻¹ := by positivity
    calc ‖fderiv ℝ ℓ ω + a • ((1 + ‖ω‖ ^ 2)⁻¹ • innerSL ℝ ω)‖
        ≤ ‖fderiv ℝ ℓ ω‖ + a * ‖(1 + ‖ω‖ ^ 2)⁻¹ • innerSL ℝ ω‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
      _ ≤ G * (1 + ‖ω‖)⁻¹ + 1 * (2 * (1 + ‖ω‖)⁻¹) := by
          gcongr
          · exact hG ω
          · exact norm_fderiv_brS_le ω
      _ = (G + 2) * (1 + ‖ω‖)⁻¹ := by ring
  · simp only [hg, hev, brS, norm_neg]

end MLEJets.QuFar
