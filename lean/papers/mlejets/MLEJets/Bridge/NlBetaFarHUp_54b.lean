import MLEJets.Bridge.NlBetaFarHBlock_54b
import MLEJets.Bridge.NlBetaFarFR2_53h

/-!
# `cor:far`(c) over `Θ × H` for a general `NlBetaFamily` — (FR2) at one `n` (`lem:nlsparse`(a))

Paper: `supp/tool_far.tex`, (FR2) in the proof of `cor:far`(c), with the brackets centred in `Θ × H`.

The class constants of `lem:nlsparse` behind (FR2) use only `twoSided`, `gradω`, `βrange` and evenness, which hold on
all of `Θ' × H'`: they are uniform over the nuisance.

* **`NlBetaAss_52m.classGe_54b`**: every `f_{ϑ,η} = exp ℓ(ϑ, η)`, `(ϑ, η) ∈ Θ' × H'`, is in the class of
  `lem:nlsparse` with constants uniform over `Θ' × H'` (the copy of `classG_53h` at any `η`);
* `fsH_54b`, `NlBetaAss_52m.classSH_54b` (the smoothed bracket at a raw centre `p ∈ ℝ^{q+1+r}`);
* **`NlBetaAss_52m.fr2_oneH_54b`**: `GenFR2H_54b` at one `n` (the copy of `fr2_one_53h`).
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

/-- The smoothed upper bracket `f̃⁺_p = f_pe^{tX̃}`, `X̃(ω) = 2 + ½log(1+|ω|²)`, raw `p ∈ ℝ^{q+1+r}`. -/
def fsH_54b (t : ℝ) (p : Fin (q + 1 + r) → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.fH_54b p ω * Real.exp (t * (2 + Real.log (1 + ‖ω‖ ^ 2) / 2))

variable {P} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}

/-- **The class of `lem:nlsparse` for `f_{ϑ,η} = exp ℓ(ϑ, η)`, uniformly over `(ϑ, η) ∈ Θ' × H'`.** -/
theorem NlBetaAss_52m.classGe_54b (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (θ : Fin q → ℝ)
    (hθ : θ ∈ Θ') (η : P2Vec r) (hη : η ∈ H') :
    DensityRatio (fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (P.ℓ θ η ω)) (C / c) (2 * βhi) ∧
    LogGrad (fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (P.ℓ θ η ω)) C ∧
    (∀ ω, Real.exp (P.ℓ θ η (-ω)) = Real.exp (P.ℓ θ η ω)) ∧
    (∀ ω, c * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) ≤ Real.exp (P.ℓ θ η ω)) ∧
    (∀ ω, Real.exp (P.ℓ θ η ω) ≤ C * (1 + ‖ω‖) ^ (-(2 * θ P.iβ))) ∧
    Measurable (fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (P.ℓ θ η ω)) ∧
    Integrable (fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (P.ℓ θ η ω)) := by
  have hc := h.c_pos
  have hβ := h.βrange θ hθ
  have hβ0 : 0 < θ P.iβ := lt_of_lt_of_le h.βlo_pos_53h hβ.1
  have hmeas : Measurable (fun ω : EuclideanSpace ℝ (Fin d) => Real.exp (P.ℓ θ η ω)) :=
    Real.measurable_exp.comp (P.meas θ η)
  refine ⟨⟨fun ω => Real.exp_pos _, hmeas, by linarith [hβ.2], fun ω ξ => ?_⟩, ⟨fun ω => ?_, fun ω => ?_⟩,
    fun ω => by rw [P.even], fun ω => (h.twoSided θ hθ η hη ω).1, fun ω => (h.twoSided θ hθ η hη ω).2,
    hmeas, P.integrable_exp θ η⟩
  · have h1 := (h.twoSided θ hθ η hη ω).2
    have h2 := (h.twoSided θ hθ η hη ξ).1
    have hp := peetre_rpow_abs ω ξ (2 * θ P.iβ)
    rw [abs_of_pos (by linarith)] at hp
    have hb : (1 : ℝ) ≤ 1 + ‖ω - ξ‖ := by linarith [norm_nonneg (ω - ξ)]
    have h3 : (1 + ‖ω - ξ‖) ^ (2 * θ P.iβ) ≤ (1 + ‖ω - ξ‖) ^ (2 * βhi) :=
      Real.rpow_le_rpow_of_exponent_le hb (by linarith [hβ.2])
    have h4 : (1 + ‖ξ‖) ^ (-(2 * θ P.iβ)) ≤ Real.exp (P.ℓ θ η ξ) / c := by
      rw [le_div_iff₀ hc]; linarith
    have hC := h.C_nonneg_52m
    have h5 : 0 ≤ (1 + ‖ξ‖) ^ (-(2 * θ P.iβ)) := by positivity
    calc Real.exp (P.ℓ θ η ω) ≤ C * (1 + ‖ω‖) ^ (-(2 * θ P.iβ)) := h1
      _ ≤ C * ((1 + ‖ω - ξ‖) ^ (2 * βhi) * (Real.exp (P.ℓ θ η ξ) / c)) := by
          refine mul_le_mul_of_nonneg_left (hp.trans ?_) hC
          exact mul_le_mul h3 h4 h5 (by positivity)
      _ = C / c * (1 + ‖ω - ξ‖) ^ (2 * βhi) * Real.exp (P.ℓ θ η ξ) := by field_simp
  · obtain ⟨G, hG, -⟩ := h.gradω θ hθ η hη ω
    exact hG.exp.differentiableAt
  · obtain ⟨G, hG, hGn⟩ := h.gradω θ hθ η hη ω
    have e : (fun x => Real.log (Real.exp (P.ℓ θ η x))) = P.ℓ θ η := funext fun x => Real.log_exp _
    show ‖fderiv ℝ (fun x => Real.log (Real.exp (P.ℓ θ η x))) ω‖ ≤ _
    rw [e, hG.fderiv]; exact hGn

/-- **The smoothed bracket is in the class**, for `0 ≤ t ≤ 1`: ratio `2C/c`, exponent `2β₊ + 1`, gradient
`C + 2`, evenness, lower bound `c(1+|ω|)^{-2β}` and upper bound `Ce²(1+|ω|)^{-2(β − t/2)}`. -/
theorem NlBetaAss_52m.classSH_54b (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (p : Fin (q + 1 + r) → ℝ)
    (hp : Fin.init (jH_54b p) ∈ Θ') (hp' : eH_54b p ∈ H') {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    DensityRatio (P.fsH_54b t p) (2 * (C / c)) (2 * βhi + 1) ∧ LogGrad (P.fsH_54b t p) (C + 2) ∧
    (∀ ω, P.fsH_54b t p (-ω) = P.fsH_54b t p ω) ∧
    (∀ ω, c * (1 + ‖ω‖) ^ (-(2 * ((Fin.init (jH_54b p) P.iβ - t / 2) + t / 2))) ≤ P.fsH_54b t p ω) ∧
    (∀ ω, P.fsH_54b t p ω ≤ C * Real.exp 2 * (1 + ‖ω‖) ^ (-(2 * (Fin.init (jH_54b p) P.iβ - t / 2)))) ∧
    Measurable (P.fsH_54b t p) ∧ (∀ ω, 0 ≤ P.fsH_54b t p ω) ∧
    (∀ ω, P.fH_54b p ω * Real.exp (t * (1 + Real.log (1 + ‖ω‖))) ≤ P.fsH_54b t p ω) ∧
    (∀ ω, P.fsH_54b t p ω ≤ Real.exp t * (P.fH_54b p ω * Real.exp (t * (1 + Real.log (1 + ‖ω‖))))) := by
  obtain ⟨hDR, hLG, hev, hlo, hup, hm, -⟩ := h.classGe_54b (Fin.init (jH_54b p)) hp (eH_54b p) hp'
  have hc := h.c_pos
  have hC := h.C_nonneg_52m
  set θ := Fin.init (jH_54b p)
  have hfun : P.fsH_54b t p = fun ω => Real.exp (P.ℓ θ (eH_54b p) ω) *
      (Real.exp (2 * t) * Part1Lower.maternDens 1 (-(t / 2)) ω) := by
    funext ω
    rw [fsH_54b, MLEJets.NlBetaW.exp_mul_Xs]; rfl
  have hD2 := MLEJets.NlBetaW.densityRatio_maternDens_any (d := d) one_pos (Real.exp_pos (2 * t)) (-(t / 2))
  have hL2 := MLEJets.NlBeta.logGrad_const_mul_maternDens (d := d) (ν := -(t / 2)) one_pos (Real.exp_pos (2 * t))
  rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ t / 2)] at hD2 hL2
  have hg1 : ∀ ω : EuclideanSpace ℝ (Fin d), 1 ≤ Real.exp (2 * t) * Part1Lower.maternDens 1 (-(t / 2)) ω := by
    intro ω
    have := (maternDens_one_neg_bounds_53h (by linarith : 0 ≤ t / 2) ω).1
    have := Real.one_le_exp (by linarith : 0 ≤ 2 * t)
    nlinarith
  have hfp : ∀ ω, 0 < Real.exp (P.ℓ θ (eH_54b p) ω) := fun ω => Real.exp_pos _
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
  · simp only [fsH_54b, fH_54b, norm_neg, P.even]
  · rw [show (Fin.init (jH_54b p) P.iβ - t / 2) + t / 2 = θ P.iβ by ring, hfun]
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
    calc Real.exp (P.ℓ θ (eH_54b p) ω) * (Real.exp (2 * t) * Part1Lower.maternDens 1 (-(t / 2)) ω)
        ≤ (C * (1 + ‖ω‖) ^ (-(2 * θ P.iβ))) * (Real.exp 2 * (1 + ‖ω‖) ^ (2 * (t / 2))) :=
          mul_le_mul (hup ω) (mul_le_mul he hm2 hmd0 (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [hfun]
    exact hm.mul (measurable_const.mul (Part1Lower.maternDens_differentiable one_pos _).continuous.measurable)
  · exact (mul_pos (P.fH_pos_54b p ω) (Real.exp_pos _)).le
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hXX ω).1) (P.fH_pos_54b p ω).le
  · rw [← mul_assoc, mul_comm (Real.exp t), mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hXX ω).2])) (P.fH_pos_54b p ω).le

set_option maxHeartbeats 4000000 in
/-- **(FR2) for the general family at one `n`, centres in `Θ × H`** (`GenFR2H_54b`; the copy of `fr2_one_53h`), for the rows of `lem:nlsparse`(a) built from a taper
`χ` and LPR weights on an injective sub-design, lattice step `s = 2πR/L_χ`, band scale `K^f = nlK β₀ κ₁ Kₙ`,
`c_N = N₂(χ)/2`, upper bracket exponent `t = C₄ρ ≤ min(1, β₋ − d/2)` with `(1+K^f)^t ≤ e`: with
`ν = 2L_χ^dκ/(c(1+K^f)^{-2β₀}N₂(χ))`, the bounds are `ε ≥ e^t(1 + C𝓛^{-κ₂}) − 1`, `ε + ε' ≥ C𝓛^{-κ₂} + σ₀²ν`,
`ε' ≥ R_nν`. -/
theorem NlBetaAss_52m.fr2_oneH_54b (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {Lχ : ℝ} (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (CW : ℝ) (m : ℕ) (hβm : 2 * βhi < 2 * (m : ℝ) + 2 + d) {κ₂ κ₁ Ch ph : ℝ} (hκ : 0 < κ₂) (hCh : 0 < Ch)
    (hm : (d : ℝ) / (2 * P.β0) < (m + 1) * (1 / d - 1 / (2 * P.β0))) :
    ∃ Cn n₀ : ℝ, 0 ≤ Cn ∧ ∀ (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
      (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ)
      (Pset : Set (Fin (q + 1 + r) → ℝ)) (ρ t : ℝ) {k : ℕ} (e : Fin k → Fin (K n))
      (he : Function.Injective e) (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d)))
      (hh κ : ℝ), IsLPRWeights (fun i => xd n (e i)) u K₁ hh CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      n₀ ≤ (K n : ℝ) → hh ≤ Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) * nlLsc P.β0 (K n) ^ ph →
      ∀ (R : ℕ) (hR : 0 < R), nlLsc P.β0 (K n) ≤ R → 0 ≤ nlK P.β0 κ₁ (K n) →
      ∀ (Hs : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)), HalfSpaceLike Hs v →
      ∀ {ε ε' Rn : ℝ}, (∀ p ∈ Pset, Fin.init (jH_54b p) ∈ Θ' ∧ eH_54b p ∈ H' ∧ 0 ≤ jH_54b p (Fin.last q) + ρ ∧
        jH_54b p (Fin.last q) + ρ ≤ Rn) →
      0 ≤ t → t ≤ min 1 (βlo - d / 2) → (1 + nlK P.β0 κ₁ (K n)) ^ t ≤ Real.exp 1 →
      Cn * nlLsc P.β0 (K n) ^ (-κ₂) ≤ 1 →
      Real.exp t * (1 + Cn * nlLsc P.β0 (K n) ^ (-κ₂)) - 1 ≤ ε →
      Cn * nlLsc P.β0 (K n) ^ (-κ₂) + σ0sq * (2 * (Lχ ^ d * 1 ^ 2 * κ /
          (c * (1 + nlK P.β0 κ₁ (K n)) ^ (-(2 * P.β0)))) / tN2 χ) ≤ ε + ε' →
      Rn * (2 * (Lχ ^ d * 1 ^ 2 * κ / (c * (1 + nlK P.β0 κ₁ (K n)) ^ (-(2 * P.β0)))) / tN2 χ) ≤ ε' →
      P.GenFR2H_54b L K xd Δ hΔ σ0sq hσ n Pset t ρ (2 * Real.pi * R / Lχ) (nlK P.β0 κ₁ (K n)) Hs
        (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) (tN2 χ / 2) ε ε' := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < P.β0 := by linarith [P.dim_lt]
  have hc := h.c_pos
  have hC := h.C_nonneg_52m
  have hcC := h.c_le_C_53h
  have hCc : 0 < C / c := div_pos (lt_of_lt_of_le hc hcC) hc
  have hβlo := h.βlo_gt
  have hβ0r := h.βrange _ h.ϑ0_mem_52m
  rw [P.β0_eq] at hβ0r
  have htN : 0 < tN2 χ := tN2_pos hχ hne
  -- `lem:nlsparse`(a) at the truth
  obtain ⟨C1, n1, hC1, HN1⟩ := nlsparse_rows_band hχ hne hd a0 hLχ h1 hsupp hCc (le_refl (2 * βhi)) CW m
    P.dim_lt (by linarith [hβ0r.2]) (le_refl _) hc hβ0 le_rfl hκ hβ0 hCh hm (κ₁ := κ₁) (ph := ph) (Cg := C)
    (Cf := C)
  -- `lem:nlsparse`(a) at the smoothed brackets
  set γ₂ : ℝ := (βlo - d / 2) / 2 with hγ₂
  have hγ₂0 : 0 < γ₂ := by rw [hγ₂]; linarith
  have h2Cc : 0 < 2 * (C / c) := by positivity
  obtain ⟨C2, n2, hC2, HN2⟩ := nlsparse_rows_band_tilt (d := d) hχ hne hd a0 hLχ h1 hsupp (Cr := 2 * (C / c))
    (Mr := 2 * βhi + 1) (Cg := C + 2) (cf := c) (Cf := C * Real.exp 2) (a := 2 * βhi + 1) (N := d + 2 * βhi)
    (b₁ := βlo - γ₂) (b₂ := βhi) (D := Real.exp 1) h2Cc le_rfl CW m (by rw [hγ₂]; linarith) hβm le_rfl hc
    (Real.exp_pos 1) (bm := βlo - γ₂) (by rw [hγ₂]; linarith) le_rfl hκ hβ0 hCh hm (κ₁ := κ₁) (ph := ph)
  refine ⟨C1 + C2, max (max n1 n2) 1, by positivity, ?_⟩
  intro L K xd Δ hΔ σ0sq hσ n Pset ρ t k e he u K₁ hh κ hW hχK hn hhK R hR hRL hKf Hs v hH ε ε' Rn hP ht0 ht1 hDn
    hε1 hε hε₀ hε'
  have hn1 : n1 ≤ (K n : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n2 ≤ (K n : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hL0 : 0 ≤ nlLsc P.β0 (K n) := by
    unfold nlLsc
    exact div_nonneg (Real.log_nonneg (le_of_max_le_right hn)) (by positivity)
  have hLk0 : 0 ≤ nlLsc P.β0 (K n) ^ (-κ₂) := Real.rpow_nonneg hL0 _
  set ν : ℝ := 2 * (Lχ ^ d * 1 ^ 2 * κ / (c * (1 + nlK P.β0 κ₁ (K n)) ^ (-(2 * P.β0)))) / tN2 χ with hνdef
  have hν0 : 0 ≤ ν := by
    have := hW.kappa_nonneg
    have : 0 < 1 + nlK P.β0 κ₁ (K n) := by linarith
    simp only [hνdef]; positivity
  -- the truth as a member of the class
  obtain ⟨hDR0, hLG0, hev0, hlo0, hup0, hm0, hi0⟩ := h.classGe_54b P.ϑ0 h.ϑ0_mem_52m P.η0 h.η0_mem'_53h
  rw [P.β0_eq] at hlo0 hup0
  set sp : ℝ := 2 * Real.pi * R / Lχ
  set W := rowsOn (extRows e fun k => nlRows χ u (lcPt d sp k))
  have hnoise : ∀ S ⊆ bandIdx d sp (nlK P.β0 κ₁ (K n)) Hs,
      ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S) * (W S * (W S)ᵀ) *
        nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S)‖ ≤ ν := by
    intro S hS
    simp only [W]
    rw [rowsOn_extRows_gram he]
    exact nlsparse_noise_rows_band hχ.smooth.continuous hχ.compact (B := 1) h1 a0 hLχ hsupp hW hχK htN _
      (fun ω => (Real.exp_pos _).le) hc hβ0.le hKf hlo0 R hR Hs v hH S hS
  intro p hp S hS
  obtain ⟨hpΘ, hpη, hpρ0, hpρ⟩ := hP p hp
  refine ⟨?_, ?_, ?_⟩
  · -- the truth
    simp only [id]
    rw [P.noisyCov_Sig_zero_53h L K xd Δ hΔ σ0sq hσ n]
    refine (normalized_add_noise _ _ σ0sq _).trans ?_
    rw [abs_of_pos hσ]
    have hA : ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S) *
        (W S * specCov volume (xd n) P.f0G_53h * (W S)ᵀ) *
        nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S) - 1‖ ≤
        C1 * nlLsc P.β0 (K n) ^ (-κ₂) := by
      simp only [W]
      rw [rowsOn_extRows_specCov]
      exact HN1 _ hDR0 hLG0 hev0 hlo0 hup0 hm0 hi0 (fun ω => (Real.exp_pos _).le) (fun i => xd n (e i)) u K₁ hh κ
        hW hχK (K n) hn1 hhK R hR hRL Hs v hH S hS
    have hB := mul_le_mul_of_nonneg_left (hnoise S hS) hσ.le
    have : C1 * nlLsc P.β0 (K n) ^ (-κ₂) ≤ (C1 + C2) * nlLsc P.β0 (K n) ^ (-κ₂) := by nlinarith
    linarith
  · -- the upper bracket
    obtain ⟨hDR, hLG, hev, hlo, hup, hgm, hg0, hle, hle'⟩ := h.classSH_54b p hpΘ hpη ht0 (ht1.trans (min_le_left _ _))
    have hβp := h.βrange _ hpΘ
    set fs := P.fsH_54b t p
    set fp := P.fplusH_54b t p
    have hfs : Integrable fs := by
      have hI : Integrable (fun ω : EuclideanSpace ℝ (Fin d) =>
          C * Real.exp 2 * (1 + ‖ω‖) ^ (-(2 * (Fin.init (jH_54b p) P.iβ - t / 2)))) :=
        (integrable_one_add_norm (by
          rw [finrank_euclideanSpace_fin]
          have := ht1.trans (min_le_right _ _)
          linarith [hβp.1])).const_mul _
      refine hI.mono' hgm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (hg0 ω)]; exact hup ω
    have hS' : ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * fs (lcPt d sp k)) S) *
        (W S * specCov volume (xd n) fs * (W S)ᵀ) * nrmDiag (nomOn (fun k => tN2 χ / 2 * fs (lcPt d sp k)) S) - 1‖
        ≤ C2 * nlLsc P.β0 (K n) ^ (-κ₂) := by
      simp only [W]
      rw [rowsOn_extRows_specCov]
      have hDn' : (1 + nlK P.β0 κ₁ (K n)) ^ (2 * (t / 2)) ≤ Real.exp 1 := by
        rw [show 2 * (t / 2) = t by ring]; exact hDn
      exact HN2 (Fin.init (jH_54b p) P.iβ - t / 2) (t / 2) (by have := ht1.trans (min_le_right _ _); linarith [hβp.1])
        (by linarith [hβp.2]) (by linarith) fs hDR hLG hev hlo hup hgm hfs hg0 (fun i => xd n (e i)) u K₁ hh κ hW
        hχK (K n) hn2 hhK hDn' R hR hRL Hs v hH S hS
    have hf0 : ∀ ω, 0 < fp ω := fun ω => mul_pos (P.fH_pos_54b p ω) (Real.exp_pos _)
    have hfpm : Measurable fp := by
      simp only [fp, fplusH_54b, fH_54b]
      exact (Real.measurable_exp.comp (P.meas _ _)).mul
        (Real.measurable_exp.comp (measurable_const.mul (measurable_const.add (measurable_norm.const_add 1).log)))
    have hfp : Integrable fp := hfs.mono' hfpm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hf0 ω).le]; exact hle ω)
    have hε0 : 0 ≤ C2 * nlLsc P.β0 (K n) ^ (-κ₂) := mul_nonneg hC2 hLk0
    have hεC : C2 * nlLsc P.β0 (K n) ^ (-κ₂) ≤ 1 := by nlinarith
    have hquad : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (y : S ⊕ S → ℝ),
        y ⬝ᵥ ((W S * specCov volume (xd n) g * (W S)ᵀ) *ᵥ y) =
          ((W S)ᵀ *ᵥ y) ⬝ᵥ (specCov volume (xd n) g *ᵥ ((W S)ᵀ *ᵥ y)) := by
      intro g y
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have key := norm_nrm_sub_one_le_of_bracket (M := W S * specCov volume (xd n) fp * (W S)ᵀ)
      (M' := W S * specCov volume (xd n) fs * (W S)ᵀ)
      (D := nomOn (fun k => tN2 χ / 2 * fp (lcPt d sp k)) S) (D' := nomOn (fun k => tN2 χ / 2 * fs (lcPt d sp k)) S)
      ?_ ?_ ht0 hε0 hεC ?_ ?_ ?_ ?_ hS'
    · refine key.trans ?_
      have : Real.exp t * (1 + C2 * nlLsc P.β0 (K n) ^ (-κ₂)) ≤ Real.exp t * (1 + (C1 + C2) * nlLsc P.β0 (K n) ^ (-κ₂)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
      linarith
    · show (W S * specCov volume (xd n) fp * (W S)ᵀ)ᴴ = W S * specCov volume (xd n) fp * (W S)ᵀ
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, specCov_symm, Matrix.mul_assoc]
    · intro i; rcases i with i | i <;> simp only [nomOn, Sum.elim_inl, Sum.elim_inr] <;>
        exact mul_pos (by positivity) (hf0 _)
    · intro i; rcases i with i | i <;> simp only [nomOn, Sum.elim_inl, Sum.elim_inr] <;>
        exact mul_le_mul_of_nonneg_left (hle _) (by positivity)
    · intro i; rcases i with i | i <;> simp only [nomOn, Sum.elim_inl, Sum.elim_inr] <;>
        exact (mul_le_mul_of_nonneg_left (hle' _) (by positivity)).trans_eq (by simp only [fp, fplusH_54b]; ring)
    · intro y
      rw [hquad, hquad]
      have := (specCov_bracket_of_ratio (xd n) hfp hfs (c := 0) (C := 1) (fun ω => by simp [(hf0 ω).le])
        (fun ω => by rw [one_mul]; exact hle ω) ((W S)ᵀ *ᵥ y)).2
      linarith
    · intro y
      rw [hquad, hquad]
      exact (specCov_bracket_of_ratio (xd n) hfs hfp (c := 0) (fun ω => by
        simpa using (hf0 ω).le.trans (hle ω)) hle' ((W S)ᵀ *ᵥ y)).2
  · -- the noise part
    have e : W S * ((jH_54b p (Fin.last q) + ρ) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)) * (W S)ᵀ =
        (jH_54b p (Fin.last q) + ρ) • (W S * (W S)ᵀ) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    show ‖nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S) *
        (W S * ((jH_54b p (Fin.last q) + ρ) • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)) * (W S)ᵀ) *
        nrmDiag (nomOn (fun k => tN2 χ / 2 * P.f0G_53h (lcPt d sp k)) S)‖ ≤ ε'
    rw [e, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpρ0]
    calc (jH_54b p (Fin.last q) + ρ) * _ ≤ Rn * ν := mul_le_mul hpρ (hnoise S hS) (norm_nonneg _) (hpρ0.trans hpρ)
      _ ≤ ε' := hε'

end NlBetaFamily

end MLEJets.NlBeta
