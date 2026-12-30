import MLEJets.NlBetaAffTrK
import MLEJets.NlBetaAffBoxK
import MLEJets.Bridge.P2NoisyNoiseBlock
import MLEJets.Bridge.ExpSymbBand

/-!
# `htr` of `thm:part2`(c) for `affModelK`: the noise coordinate

Paper: `supp/part2.tex`, proof of `prop:nlkl`: the `ℓ²` block of `R_p = r_ϑ ⊕ r_n` and the pinching with the field
block ((ID1), (ID2)). For `affCNat`, `X = Σₙ(u) − Σₙ(0) = X_f + tI` with `X_f = Σ[f_u − f₀]`,
`t = σ₀²(e^{Δₑuₑ/σ₀²} − 1)`.

* `NlBetaFamily.rawDS_last`, **`NlBetaFamily.natΔ_last_sq_mul_ge`**: `Δₙₑ²Kₙ ≥ 2σ₀⁴` (the natural noise norming is
  at least of order `Kₙ^{-1/2}`: `Iₑₑ = ½tr(Σ₀⁻²) ≤ Kₙ/(2σ₀⁴)`, `trace_inv_sq_le`);
* **`affL2RepNat_htr_of_field_ID2`**: on any set where `|Δₑuₑ| ≤ B₂`, the field lower bound
  `tr(Eₙ(u)²) ≥ c₁(u₀² + u₁²) − C₁` and (ID2) `tr(G⁻¹X_fG⁻¹X_f) ≤ C₂(u₀² + u₁² + 1)` give `htr`,
  `tr(Eₙ(u)²) ≥ c|u|² − C` (`P2CovData.trace_noise_lower`, `field_noise_combine`);
* **`affFamilyK_nlbeta_c_box_ID2`**: `affFamilyK_nlbeta_c_box'` with `htr` replaced by these two inputs.

So for `htr` there remain the field lower bound (Construction 2: `affL2RepNat_trE_ge_tv` with the Rayleigh clause,
the band integral and the `E_lat`/`E_diag` bookkeeping for `e^{S_u} − 1`) and (ID2) for the field part
(`lem:gdhs`(d)).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (UnifQuadApproxOn)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

/-- `Σ'ₑ = I` without norming. -/
lemma rawDS_last (n : ℕ) : P.rawDS L K xd n (Fin.last q) = 1 := by
  ext i j
  simp [rawDS, rawDF, specCov]

/-- **The natural noise norming**: `Δₙₑ²Kₙ ≥ 2σ₀⁴` (`Iₑₑ = ½tr(Σ₀⁻²) ≤ Kₙ/(2σ₀⁴)`). -/
theorem natΔ_last_sq_mul_ge (hσ : 0 < σ0sq) (n : ℕ) (hK : 0 < K n) :
    2 * σ0sq ^ 2 ≤ P.natΔ L K xd σ0sq n (Fin.last q) ^ 2 * (K n : ℝ) := by
  set C := P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ
  have hS : C.Sig n 0 C.η0 = P.rawS0 K xd σ0sq n := P.noisyCov_Sig_zero L K xd _ _ σ0sq hσ n
  have hG := C.Sig_pd n 0 C.η0
  have hpsd : (C.Sig n 0 C.η0 - σ0sq • (1 : Matrix (Fin (C.K n)) (Fin (C.K n)) ℝ)).PosSemidef := by
    rw [C.Sig_zero]
    show (C.Sf n + C.σ0sq • 1 - C.σ0sq • 1).PosSemidef
    rw [add_sub_cancel_right]; exact C.Sf_psd n
  have hup := trace_inv_sq_le (C.Sig n 0 C.η0) hG.isHermitian σ0sq hσ hpsd
  set D := (∫ ω, C.F n 0 C.η0 ω) + C.σ0sq
  have hD : 0 < D := by
    have : 0 ≤ ∫ ω, C.F n 0 C.η0 ω := integral_nonneg fun ω => C.F_nonneg n 0 C.η0 ω
    have : 0 < C.σ0sq := C.σ0sq_pos
    simp only [D]; linarith
  have hlow := trace_inv_sq_ge hG (D := D) fun i => (C.Sig_zero_diag n i).le
  have hKr : (0 : ℝ) < K n := by exact_mod_cast hK
  have hI : P.rawInfo L K xd σ0sq n (Fin.last q) (Fin.last q) =
      ((C.Sig n 0 C.η0)⁻¹ * (C.Sig n 0 C.η0)⁻¹).trace / 2 := by
    rw [hS]; simp only [rawInfo, Matrix.of_apply, rawDS_last, Matrix.mul_one]; rfl
  have hpos : 0 < P.rawInfo L K xd σ0sq n (Fin.last q) (Fin.last q) := by
    rw [hI]
    have : 0 < (C.K n : ℝ) / D ^ 2 := by
      have : (C.K n : ℝ) = K n := rfl
      rw [this]; positivity
    linarith
  have h1 := P.natΔ_sq_mul L K xd σ0sq hpos
  have hIle : P.rawInfo L K xd σ0sq n (Fin.last q) (Fin.last q) ≤ (K n : ℝ) / (2 * σ0sq ^ 2) := by
    rw [hI]
    have : ((C.K n : ℕ) : ℝ) = K n := rfl
    rw [this] at hup
    rw [div_le_div_iff₀ two_pos (by positivity)]
    calc ((C.Sig n 0 C.η0)⁻¹ * (C.Sig n 0 C.η0)⁻¹).trace * (2 * σ0sq ^ 2)
        ≤ (K n : ℝ) / σ0sq ^ 2 * (2 * σ0sq ^ 2) := mul_le_mul_of_nonneg_right hup (by positivity)
      _ = (K n : ℝ) * 2 := by field_simp
  set I := P.rawInfo L K xd σ0sq n (Fin.last q) (Fin.last q)
  set Δe := P.natΔ L K xd σ0sq n (Fin.last q)
  have h2 : 2 * σ0sq ^ 2 * I ≤ K n := by
    rw [le_div_iff₀ (by positivity)] at hIle; linarith
  nlinarith [sq_nonneg Δe]

end NlBetaFamily

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`htr` from the field lower bound and (ID2)** (the noise coordinate of `prop:nlkl`): on sets `Uₙ` with
`|Δₙₑuₑ| ≤ B₂`, `tr(Eₙ(u)²) ≥ c₁(u₀² + u₁²) − C₁` and `tr(G⁻¹X_fG⁻¹X_f) ≤ C₂(u₀² + u₁² + 1)`
(`X_f = Σ[f_u − f₀]`, `G = Σₙ(0)`) give `tr(Eₙ(u)²) ≥ c|u|² − C`. -/
theorem affL2RepNat_htr_of_field_ID2 (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (U : ℕ → Set (P2Vec (2 + 1))) {B2 : ℝ}
    (hU2 : ∀ n, ∀ u ∈ U n, |(linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2| ≤ B2)
    {c₁ C₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hK : ∀ᶠ n in atTop, 0 < K n)
    (hfield : ∀ᶠ n in atTop, ∀ u ∈ U n, c₁ * (u 0 ^ 2 + u 1 ^ 2) - C₁ ≤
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
  obtain ⟨c, Cc, hc, hcomb⟩ := field_noise_combine (C₁ := C₁) hc₁ hC₂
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
  filter_upwards [hK, hfield, hID2] with n hKn hFn' hIn u hu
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
  have hcb := hcomb Tr (u 0 ^ 2 + u 1 ^ 2) N _ hFn (by rw [hN2]; exact hN) hY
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
    exact mul_le_mul_of_nonneg_left (by nlinarith) hc.le
  linarith

/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes with the noise coordinate of `htr` discharged**
(`affFamilyK_nlbeta_c_box'` with `affL2RepNat_htr_of_field_ID2`): `htr` is replaced by the field lower bound
`tr(Eₙ(u)²) ≥ c₁(u₀² + u₁²) − C₁` (`hfield`, (ID1) by Construction 2) and (ID2) for the field part (`hID2`,
`lem:gdhs`(d)) on the near region. Still named: `hd3`, `hfarC`, `hfar`. -/
theorem affFamilyK_nlbeta_c_box_ID2 (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    {c₁ C₁ C₂ : ℝ} (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂)
    (hfield : ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      c₁ * (u 0 ^ 2 + u 1 ^ 2) - C₁ ≤ ((affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace)
    (hID2 : ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      (((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).F n u η0 ω -
            (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).F n 0 η0 ω) *
        ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).F n u η0 ω -
            (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).F n 0 η0 ω)).trace ≤ C₂ * (u 0 ^ 2 + u 1 ^ 2 + 1))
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
  obtain ⟨c, C, hc, htr⟩ := affL2RepNat_htr_of_field_ID2 a ha hdm hmβ τ0 η0 L K xd σ0sq hσ
    (fun n => P2near (affModelK a ha hdm hmβ τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
      (P2box ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (B2 := B 2) (fun n u hu => hu.1 2) hc₁ hC₂ (hK.eventually_gt_atTop 0) hfield hID2
  exact affFamilyK_nlbeta_c_box' a ha hdm hmβ τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn
    hw hCn Ds hCm hmenv hB hB0 hB2 hc htr hd3 hfarC hfar hb hdes

end MLEJets.NlBeta
