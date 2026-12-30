import MLEJets.NlBetaAffNoiseK
import MLEJets.NlBetaAffID2

/-!
# `htr` of `thm:part2`(c) for `affModelK`: the noise coordinate with the noise remainder of (ID1)

Paper: `supp/tool_kl.tex`, `prop:kl-ID`(a): (ID1) is `tr(E_p²) ≥ κ{B_n − ½c₁Q_n − C₁} − C₂N'ₙr_n²` with
`N'ₙ = o(n)`; the remainder is absorbed by the noise block (`lem:kl-main`(d)).

* `field_noise_combine_rem` (general): `field_noise_combine` with a remainder `−εN` in the field bound, `ε ≤ ε₀`.
* **`affL2RepNat_htr_of_field_rem`**: `affL2RepNat_htr_of_field_ID2` with the field bound
  `tr(Eₙ(u)²) ≥ c₁(u₀² + u₁²) − C₁ − εₙKₙ(σ_ε²(u) − σ₀²)²`, `εₙ → 0` (the form produced by
  `aff_field_lower_core`, with `εₙKₙ = C'K'^d/θₙ²`).
* **`affFamilyK_nlbeta_c_box_rem`**: `affFamilyK_nlbeta_c_box_field` with `hfield` in this remainder form.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

/-- **`field_noise_combine` with a remainder**: `c₁Q − C₁ − εN ≤ T`, `N/2 − Y ≤ T`, `Y ≤ C₂(Q+1)`, `0 ≤ N`,
`0 ≤ ε ≤ ε₀` give `c(Q + N) − C ≤ T`. -/
theorem field_noise_combine_rem {c₁ C₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ T Q N Y ε : ℝ, 0 ≤ N → 0 ≤ ε → ε ≤ ε₀ → c₁ * Q - C₁ - ε * N ≤ T →
      N / 2 - Y ≤ T → Y ≤ C₂ * (Q + 1) → c * (Q + N) - C ≤ T := by
  set γ : ℝ := 1 + 1 / (4 * (C₂ + 1))
  have hγ : 0 < γ := by positivity
  set ε₀ : ℝ := c₁ / (4 * (C₂ + 1))
  have hε₀ : 0 < ε₀ := by positivity
  set α : ℝ := 1 + γ * (4 * c₁ + 4 * C₂)
  have hα : 0 < α := by positivity
  set β : ℝ := C₁ + γ * (4 * C₂ * C₁ + 4 * C₂ * c₁)
  refine ⟨c₁ / α, β / α, ε₀, div_pos hc₁ hα, hε₀, fun T Q N Y ε hN hε hεε hF hNb hY => ?_⟩
  have h1 : c₁ * Q ≤ T + C₁ + ε * N := by linarith
  have h2 : N ≤ 2 * T + 2 * C₂ * Q + 2 * C₂ := by nlinarith
  have hεN : ε * N ≤ ε₀ * N := mul_le_mul_of_nonneg_right hεε hN
  have hε₀N : ε₀ * N = (γ - 1) * (c₁ * N) := by simp only [ε₀, γ]; field_simp; ring
  have h2C : 2 * C₂ * (ε₀ * N) ≤ c₁ * N / 2 := by
    rw [hε₀N]
    have : 2 * C₂ * (γ - 1) ≤ 1 / 2 := by
      simp only [γ]
      rw [add_sub_cancel_left, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hcN : 0 ≤ c₁ * N := mul_nonneg hc₁.le hN
    nlinarith
  have hA := mul_le_mul_of_nonneg_left h2 hc₁.le
  have hB := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * C₂)
  have hB' := mul_le_mul_of_nonneg_left hεN (by positivity : (0 : ℝ) ≤ 2 * C₂)
  have h3 : c₁ * N ≤ 4 * c₁ * T + 4 * C₂ * T + 4 * C₂ * C₁ + 4 * C₂ * c₁ := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hγ.le
  have h5 : c₁ * (Q + N) ≤ α * T + β := by
    have : c₁ * Q ≤ T + C₁ + (γ - 1) * (c₁ * N) := by linarith
    simp only [α, β]
    nlinarith
  have e : c₁ / α * (Q + N) - β / α = (c₁ * (Q + N) - β) / α := by field_simp
  rw [e, div_le_iff₀ hα]
  linarith

end MLEJets.Bridge

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (UnifQuadApproxOn)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

variable {d : ℕ}

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1000000 in
/-- **`htr` from the field lower bound with a noise remainder and (ID2)** (`prop:kl-ID`(a), (ID1) with `−C₂N'ₙr_n²`):
on sets `Uₙ` with `|Δₙₑuₑ| ≤ B₂`, `tr(Eₙ(u)²) ≥ c₁(u₀² + u₁²) − C₁ − εₙKₙ(σ_ε²(u) − σ₀²)²` with `εₙ → 0` and `tr(G⁻¹X_fG⁻¹X_f) ≤ C₂(u₀² + u₁² + 1)`
(`X_f = Σ[f_u − f₀]`, `G = Σₙ(0)`) give `tr(Eₙ(u)²) ≥ c|u|² − C`. -/
theorem affL2RepNat_htr_of_field_rem (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (U : ℕ → Set (P2Vec (2 + 1))) {B2 : ℝ}
    (hU2 : ∀ n, ∀ u ∈ U n, |(linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2| ≤ B2)
    {c₁ C₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hK : ∀ᶠ n in atTop, 0 < K n)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 ≤ ε n)
    (hfield : ∀ᶠ n in atTop, ∀ u ∈ U n, c₁ * (u 0 ^ 2 + u 1 ^ 2) - C₁ -
        ε n * ((K n : ℝ) * ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).nv n u - σ0sq) ^ 2) ≤
      ((affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace)
    (hID2 : ∀ᶠ n in atTop, ∀ u ∈ U n,
      (((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).F n u η0 ω -
            (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).F n 0 η0 ω) *
        ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).F n u η0 ω -
            (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).F n 0 η0 ω)).trace ≤ C₂ * (u 0 ^ 2 + u 1 ^ 2 + 1)) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C ≤
      ((affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  set C := affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ
  obtain ⟨c, Cc, ε₀, hc, hε₀, hcomb⟩ := field_noise_combine_rem (C₁ := C₁) hc₁ hC₂
  set D := (∫ ω, P.f0 ω) + σ0sq
  have hD : 0 < D := by
    have : 0 ≤ ∫ ω, P.f0 ω := integral_nonneg fun ω => by
      have h := C.F_nonneg 0 0 C.η0 ω
      rwa [P.noisy_F_zero L K xd _ _ σ0sq hσ 0] at h
    simp only [D]; linarith
  set T2 := B2 / σ0sq
  set κ := Real.exp (-(2 * T2)) * (2 * σ0sq ^ 2) / D ^ 2
  have hκ : 0 < κ := by positivity
  refine ⟨c * min 1 κ, Cc, by positivity, ?_⟩
  filter_upwards [hK, hfield, hID2, (hε.const_mul (D ^ 2)).eventually (ge_mem_nhds (by simpa using hε₀))]
    with n hKn hFn' hIn hεn u hu
  have hFn := hFn' u hu
  have hT := affL2RepNat_trE_eq a ha hdm hmβ τ0 η0 L K xd σ0sq hσ n u.ofLp
  simp only [WithLp.toLp_ofLp] at hT
  have hN := C.trace_noise_lower n u
  have hF0 : C.F n 0 C.η0 = P.f0 := P.noisy_F_zero L K xd _ _ σ0sq hσ n
  have hDe : (∫ ω, C.F n 0 C.η0 ω) + C.σ0sq = D := by simp only [D]; rw [hF0]; rfl
  rw [hDe] at hN
  have hη : C.η0 = η0 := rfl
  rw [hη] at hN hT
  rw [hT] at hFn ⊢
  set Tr := ((C.Sig n 0 η0)⁻¹ * (C.Sig n u η0 - C.Sig n 0 η0) * (C.Sig n 0 η0)⁻¹ *
    (C.Sig n u η0 - C.Sig n 0 η0)).trace
  set t := C.nv n u - C.σ0sq
  set N := t ^ 2 * ((C.K n : ℝ) / D ^ 2)
  have hY := hIn u hu
  have hN2 : N / 2 = 1 / 2 * t ^ 2 * ((C.K n : ℝ) / D ^ 2) := by simp only [N]; ring
  have hN0 : 0 ≤ N := by simp only [N]; positivity
  have hFn2 : c₁ * (u 0 ^ 2 + u 1 ^ 2) - C₁ - D ^ 2 * ε n * N ≤ Tr := by
    have e : D ^ 2 * ε n * N = ε n * ((K n : ℝ) * t ^ 2) := by
      simp only [N]; field_simp; rfl
    rw [e]; exact hFn
  have hcb := hcomb Tr (u 0 ^ 2 + u 1 ^ 2) N _ (D ^ 2 * ε n) hN0 (mul_nonneg (sq_nonneg _) (hε0 n)) hεn hFn2
    (by rw [hN2]; exact hN) hY
  -- the noise order: `N ≥ κu₂²`
  have hΔ := P.natΔ_last_sq_mul_ge L K xd σ0sq hσ n hKn
  set Δe := P.natΔ L K xd σ0sq n 2
  have hΔe : Δe = P.natΔ L K xd σ0sq n (Fin.last 2) := rfl
  rw [← hΔe] at hΔ
  have ht : t = σ0sq * (Real.exp (Δe * u 2 / σ0sq) - 1) := by
    show σ0sq * Real.exp (Δe * u 2 / σ0sq) - σ0sq = _
    ring
  have hs : |Δe * u 2 / σ0sq| ≤ T2 := by
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (hU2 n u hu) hσ.le
  have ht2 : Real.exp (-(2 * T2)) * (Δe * u 2) ^ 2 ≤ t ^ 2 := by
    have h0 := sq_le_exp_sq_expm1 hs
    have e : (Δe * u 2) ^ 2 = σ0sq ^ 2 * (Δe * u 2 / σ0sq) ^ 2 := by field_simp
    rw [e, ht, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg σ0sq)]
  have hKC : ((C.K n : ℕ) : ℝ) = K n := rfl
  have hNk : κ * u 2 ^ 2 ≤ N := by
    have h1 : Real.exp (-(2 * T2)) * (2 * σ0sq ^ 2) * u 2 ^ 2 ≤ t ^ 2 * (K n : ℝ) :=
      calc Real.exp (-(2 * T2)) * (2 * σ0sq ^ 2) * u 2 ^ 2
          ≤ Real.exp (-(2 * T2)) * (Δe ^ 2 * (K n : ℝ)) * u 2 ^ 2 := by gcongr
        _ = Real.exp (-(2 * T2)) * (Δe * u 2) ^ 2 * (K n : ℝ) := by ring
        _ ≤ t ^ 2 * (K n : ℝ) := by gcongr
    have e1 : κ * u 2 ^ 2 = Real.exp (-(2 * T2)) * (2 * σ0sq ^ 2) * u 2 ^ 2 / D ^ 2 := by
      simp only [κ]; ring
    have e2 : N = t ^ 2 * (K n : ℝ) / D ^ 2 := by simp only [N, hKC]; ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hnorm : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hm1 : min 1 κ ≤ 1 := min_le_left _ _
  have hmκ : min 1 κ ≤ κ := min_le_right _ _
  have hm0 : 0 < min 1 κ := lt_min one_pos hκ
  have h01 : min 1 κ * (u 0 ^ 2 + u 1 ^ 2) ≤ u 0 ^ 2 + u 1 ^ 2 := by
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have h2 : min 1 κ * u 2 ^ 2 ≤ N := (mul_le_mul_of_nonneg_right hmκ (sq_nonneg _)).trans hNk
  have : c * min 1 κ * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) ≤ c * (u 0 ^ 2 + u 1 ^ 2 + N) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  linarith

/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes, with (ID1) in the form of `prop:kl-ID`(a)**
(`affFamilyK_nlbeta_c_box_field` with the field bound carrying the noise remainder `−εₙKₙ(σ_ε²(u) − σ₀²)²`,
`εₙ → 0`, through `affL2RepNat_htr_of_field_rem`). This is the form produced by `aff_field_lower_core`.
Still named: `hfield` (in this form), `hd3`, `hfarC`, `hfar`. -/
theorem affFamilyK_nlbeta_c_box_rem (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 ≤ ε n)
    (hfield : ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      c₁ * (u 0 ^ 2 + u 1 ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).nv n u - σ0sq) ^ 2) ≤ ((affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace)
    (hd3 : let C := affCovK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn
      UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb C.toExper C.toExper.η₀)
        (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
        (fun n => C.toExper.Γ n C.toExper.η₀) {η0})
    (hfarC : let C := affCovK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn
      ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
            (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n},
          T < ‖u‖ ∧ ∃ η ∈ ({η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
              (C.chaosMat n u η).trace)|} ≤ ε)
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  obtain ⟨C₂, hC₂, hID2⟩ := affID2_near a ha hdm hmβ τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
    (B := B)
  obtain ⟨c, C, hc, htr⟩ := affL2RepNat_htr_of_field_rem a ha hdm hmβ τ0 η0 L K xd σ0sq hσ
    (fun n => P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
      (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (B2 := B 2) (fun n u hu => hu.1 2) hc₁ hC₂ (hK.eventually_gt_atTop 0) ε hε hε0 hfield hID2
  exact affFamilyK_nlbeta_c_box' a ha hdm hmβ τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn
    hw hCn Ds hCm hmenv hB hB0 hB2 hc htr hd3 hfarC hfar hb hdes

end MLEJets.NlBeta
