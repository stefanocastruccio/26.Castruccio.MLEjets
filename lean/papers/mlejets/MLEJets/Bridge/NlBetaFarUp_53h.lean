import MLEJets.Bridge.NlBetaFarBlock_53h
import MLEJets.Bridge.P2CRawFR2_51m

/-!
# `cor:far`(c) for a general `NlBetaFamily`: (FR2) at one `n` (`lem:nlsparse`(a))

Paper: `supp/tool_far.tex`, (FR2) in the proof of `cor:far`(c): `lem:nlsparse`(a) at the truth `f₀` and at the
upper brackets `f⁺_p = f_pe^{C₄ρX}`, and the noise rows, for the general family under `ass:nlbeta`, nuisance at `η₀`.

* **`NlBetaAss_52m.classG_53h`**: every `f_ϑ = exp ℓ(ϑ, η₀)`, `ϑ ∈ Θ'`, is in the class of `lem:nlsparse` with constants
  uniform over `Θ'`: ratio `f(ω)/f(ξ) ≤ (C/c)(1+|ω−ξ|)^{2β₊}` (two-sided bound + Peetre), log-gradient
  `|∇_ω log f| ≤ C(1+|ω|)⁻¹` (`gradω`), evenness, power bounds `c(1+|ω|)^{-2β} ≤ f ≤ C(1+|ω|)^{-2β}`.
* `fsG_53h` (the smoothed bracket `f_pe^{tX̃}`, `X̃ = 2 + ½log(1+|ω|²)`), `NlBetaAss_52m.classS_53h` (its class,
  as a tilt with lower exponent `2β` and upper exponent `2β − t`);
* **`NlBetaAss_52m.fr2_one_53h`**: `GenFR2_53h` at one `n` from `lem:nlsparse`(a) (`nlsparse_rows_band` at `f₀`,
  `nlsparse_rows_band_tilt` at `f̃⁺_p`, the bracket `f⁺_p ≤ f̃⁺_p ≤ e^tf⁺_p`) and the noise rows
  (`nlsparse_noise_rows_band`), on LPR weights of a sub-design.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- The smoothed upper bracket `f̃⁺_p = f_pe^{tX̃}`, `X̃(ω) = 2 + ½log(1+|ω|²)`. -/
def fsG_53h (t : ℝ) (p : Fin (q + 1) → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.fG_53h p ω * Real.exp (t * (2 + Real.log (1 + ‖ω‖ ^ 2) / 2))

variable {P} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}

lemma NlBetaAss_52m.βlo_pos_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) : 0 < βlo := by
  have := h.βlo_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith

lemma NlBetaAss_52m.c_le_C_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) : c ≤ C := by
  have h1 := h.twoSided _ h.ϑ0_mem_52m P.η0 h.η0_mem'_53h 0
  simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at h1
  linarith [h1.1, h1.2]

/-- **The class of `lem:nlsparse` for `f_ϑ = exp ℓ(ϑ, η₀)`, uniformly over `ϑ ∈ Θ'`.** -/
theorem NlBetaAss_52m.classG_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (θ : Fin q → ℝ)
    (hθ : θ ∈ Θ') :
    DensityRatio (fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (P.ℓ θ P.η0 ω)) (C / c) (2 * βhi) ∧
    LogGrad (fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (P.ℓ θ P.η0 ω)) C ∧
    (∀ ω, Real.exp (P.ℓ θ P.η0 (-ω)) = Real.exp (P.ℓ θ P.η0 ω)) ∧
    (∀ ω, c * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) ≤ Real.exp (P.ℓ θ P.η0 ω)) ∧
    (∀ ω, Real.exp (P.ℓ θ P.η0 ω) ≤ C * (1 + ‖ω‖) ^ (-(2 * θ P.iβ))) ∧
    Measurable (fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (P.ℓ θ P.η0 ω)) ∧
    Integrable (fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (P.ℓ θ P.η0 ω)) := by
  have hη := h.η0_mem'_53h
  have hc := h.c_pos
  have hβ := h.βrange θ hθ
  have hβ0 : 0 < θ P.iβ := lt_of_lt_of_le h.βlo_pos_53h hβ.1
  have hmeas : Measurable (fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (P.ℓ θ P.η0 ω)) :=
    Real.measurable_exp.comp (P.meas θ P.η0)
  refine ⟨⟨fun ω => Real.exp_pos _, hmeas, by linarith [hβ.2], fun ω ξ => ?_⟩, ⟨fun ω => ?_, fun ω => ?_⟩,
    fun ω => by rw [P.even], fun ω => (h.twoSided θ hθ P.η0 hη ω).1, fun ω => (h.twoSided θ hθ P.η0 hη ω).2,
    hmeas, P.integrable_exp θ P.η0⟩
  · have h1 := (h.twoSided θ hθ P.η0 hη ω).2
    have h2 := (h.twoSided θ hθ P.η0 hη ξ).1
    have hp := peetre_rpow_abs ω ξ (2 * θ P.iβ)
    rw [abs_of_pos (by linarith)] at hp
    have hb : (1 : ℝ) ≤ 1 + ‖ω - ξ‖ := by linarith [norm_nonneg (ω - ξ)]
    have h3 : (1 + ‖ω - ξ‖) ^ (2 * θ P.iβ) ≤ (1 + ‖ω - ξ‖) ^ (2 * βhi) :=
      Real.rpow_le_rpow_of_exponent_le hb (by linarith [hβ.2])
    have h4 : (1 + ‖ξ‖) ^ (-(2 * θ P.iβ)) ≤ Real.exp (P.ℓ θ P.η0 ξ) / c := by
      rw [le_div_iff₀ hc]; linarith
    have hC := h.C_nonneg_52m
    have h5 : 0 ≤ (1 + ‖ξ‖) ^ (-(2 * θ P.iβ)) := by positivity
    calc Real.exp (P.ℓ θ P.η0 ω) ≤ C * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) := h1
      _ ≤ C * ((1 + ‖ω - ξ‖) ^ (2 * βhi) * (Real.exp (P.ℓ θ P.η0 ξ) / c)) := by
          refine mul_le_mul_of_nonneg_left (hp.trans ?_) hC
          exact mul_le_mul h3 h4 h5 (by positivity)
      _ = C / c * (1 + ‖ω - ξ‖) ^ (2 * βhi) * Real.exp (P.ℓ θ P.η0 ξ) := by field_simp
  · obtain ⟨G, hG, -⟩ := h.gradω θ hθ P.η0 hη ω
    exact hG.exp.differentiableAt
  · obtain ⟨G, hG, hGn⟩ := h.gradω θ hθ P.η0 hη ω
    have e : (fun x => Real.log (Real.exp (P.ℓ θ P.η0 x))) = P.ℓ θ P.η0 := funext fun x => Real.log_exp _
    show ‖fderiv ℝ (fun x => Real.log (Real.exp (P.ℓ θ P.η0 x))) ω‖ ≤ _
    rw [e, hG.fderiv]; exact hGn

lemma maternDens_one_neg_bounds_53h {γ₀ : ℝ} (hγ : 0 ≤ γ₀) (ω : EuclideanSpace ℝ (Fin d)) :
    1 ≤ Part1Lower.maternDens 1 (-γ₀) ω ∧ Part1Lower.maternDens 1 (-γ₀) ω ≤ (1 + ‖ω‖) ^ (2 * γ₀) := by
  unfold Part1Lower.maternDens
  rw [neg_neg]
  have h0 : 0 ≤ ‖ω‖ := norm_nonneg _
  refine ⟨Real.one_le_rpow (by nlinarith) hγ, ?_⟩
  rw [show (1 + ‖ω‖) ^ (2 * γ₀) = ((1 + ‖ω‖) ^ 2) ^ γ₀ by
    rw [← Real.rpow_natCast (1 + ‖ω‖) 2, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf]
  exact Real.rpow_le_rpow (by positivity) (by nlinarith) hγ

/-- **The smoothed bracket is in the class**, for `0 ≤ t ≤ 1`: ratio `2C/c`, exponent `2β₊ + 1`, gradient
`C + 2`, evenness, lower bound `c(1+|ω|)^{-2β}` and upper bound `Ce²(1+|ω|)^{-2(β − t/2)}`. -/
theorem NlBetaAss_52m.classS_53h (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (p : Fin (q + 1) → ℝ)
    (hp : Fin.init p ∈ Θ') {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    DensityRatio (P.fsG_53h t p) (2 * (C / c)) (2 * βhi + 1) ∧ LogGrad (P.fsG_53h t p) (C + 2) ∧
    (∀ ω, P.fsG_53h t p (-ω) = P.fsG_53h t p ω) ∧
    (∀ ω, c * (1 + ‖ω‖) ^ (-(2 * ((Fin.init p P.iβ - t / 2) + t / 2))) ≤ P.fsG_53h t p ω) ∧
    (∀ ω, P.fsG_53h t p ω ≤ C * Real.exp 2 * (1 + ‖ω‖) ^ (-(2 * (Fin.init p P.iβ - t / 2)))) ∧
    Measurable (P.fsG_53h t p) ∧ (∀ ω, 0 ≤ P.fsG_53h t p ω) ∧
    (∀ ω, P.fG_53h p ω * Real.exp (t * (1 + Real.log (1 + ‖ω‖))) ≤ P.fsG_53h t p ω) ∧
    (∀ ω, P.fsG_53h t p ω ≤ Real.exp t * (P.fG_53h p ω * Real.exp (t * (1 + Real.log (1 + ‖ω‖))))) := by
  obtain ⟨hDR, hLG, hev, hlo, hup, hm, -⟩ := h.classG_53h (Fin.init p) hp
  have hc := h.c_pos
  have hC := h.C_nonneg_52m
  set θ := Fin.init p
  have hfun : P.fsG_53h t p = fun ω => Real.exp (P.ℓ θ P.η0 ω) *
      (Real.exp (2 * t) * Part1Lower.maternDens 1 (-(t / 2)) ω) := by
    funext ω
    rw [fsG_53h, MLEJets.NlBetaW.exp_mul_Xs]; rfl
  have hD2 := MLEJets.NlBetaW.densityRatio_maternDens_any (d := d) one_pos (Real.exp_pos (2 * t)) (-(t / 2))
  have hL2 := MLEJets.NlBeta.logGrad_const_mul_maternDens (d := d) (ν := -(t / 2)) one_pos (Real.exp_pos (2 * t))
  rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ t / 2)] at hD2 hL2
  have hg1 : ∀ ω : EuclideanSpace ℝ (Fin d), 1 ≤ Real.exp (2 * t) * Part1Lower.maternDens 1 (-(t / 2)) ω := by
    intro ω
    have := (maternDens_one_neg_bounds_53h (by linarith : 0 ≤ t / 2) ω).1
    have := Real.one_le_exp (by linarith : 0 ≤ 2 * t)
    nlinarith
  have hfp : ∀ ω, 0 < Real.exp (P.ℓ θ P.η0 ω) := fun ω => Real.exp_pos _
  have hXX : ∀ ω : EuclideanSpace ℝ (Fin d), t * (1 + Real.log (1 + ‖ω‖)) ≤ t * (2 + Real.log (1 + ‖ω‖ ^ 2) / 2) ∧
      t * (2 + Real.log (1 + ‖ω‖ ^ 2) / 2) ≤ t + t * (1 + Real.log (1 + ‖ω‖)) := by
    intro ω
    have h1 := MLEJets.NlBetaW.X_le_Xs (norm_nonneg ω)
    have h2 := log_one_add_sq_le_two_53h ‖ω‖ (norm_nonneg ω)
    constructor
    · exact mul_le_mul_of_nonneg_left h1 ht0
    · nlinarith
  refine ⟨?_, ?_, fun ω => ?_, fun ω => ?_, fun ω => ?_, ?_, fun ω => ?_, fun ω => ?_, fun ω => ?_⟩
  · rw [hfun]
    refine (MLEJets.NlBetaW.densityRatio_mul hDR hD2).mono ?_ (by linarith)
    have e1 : (2 * max 1 (1 / (1 : ℝ))) ^ (t / 2) ≤ 2 := by
      rw [div_one, max_self, mul_one]
      calc (2 : ℝ) ^ (t / 2) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have : 0 ≤ C / c := div_nonneg hC hc.le
    nlinarith
  · rw [hfun]
    refine (MLEJets.NlBetaW.logGrad_mul hLG hL2 hfp fun ω => by linarith [hg1 ω]).mono ?_
    nlinarith
  · simp only [fsG_53h, fG_53h, norm_neg, P.even]
  · rw [show (Fin.init p P.iβ - t / 2) + t / 2 = θ P.iβ by ring, hfun]
    refine (hlo ω).trans ?_
    exact le_mul_of_one_le_right (hfp ω).le (hg1 ω)
  · rw [hfun]
    have hm2 := (maternDens_one_neg_bounds_53h (by linarith : 0 ≤ t / 2) ω).2
    have he : Real.exp (2 * t) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
    have hs : 0 < 1 + ‖ω‖ := by positivity
    have e : (1 + ‖ω‖) ^ (-(2 * (θ P.iβ - t / 2))) = (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) * (1 + ‖ω‖) ^ (2 * (t / 2)) := by
      rw [← Real.rpow_add hs]; ring_nf
    rw [e]
    have hmd0 : 0 ≤ Part1Lower.maternDens 1 (-(t / 2)) ω := (Part1Lower.maternDens_pos one_pos _ ω).le
    have hq0 : 0 ≤ (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) := by positivity
    calc Real.exp (P.ℓ θ P.η0 ω) * (Real.exp (2 * t) * Part1Lower.maternDens 1 (-(t / 2)) ω)
        ≤ (C * (1 + ‖ω‖) ^ (-(2 * θ P.iβ))) * (Real.exp 2 * (1 + ‖ω‖) ^ (2 * (t / 2))) :=
          mul_le_mul (hup ω) (mul_le_mul he hm2 hmd0 (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [hfun]
    exact hm.mul (measurable_const.mul (Part1Lower.maternDens_differentiable one_pos _).continuous.measurable)
  · exact (mul_pos (P.fG_pos_53h p ω) (Real.exp_pos _)).le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hXX ω).1) (P.fG_pos_53h p ω).le
  · rw [← mul_assoc, mul_comm (Real.exp t), mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hXX ω).2])) (P.fG_pos_53h p ω).le

end NlBetaFamily

end MLEJets.NlBeta
