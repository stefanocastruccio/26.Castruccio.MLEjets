import MLEJets.NlBetaAffTrK
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffBaseK
import MLEJets.NlBetaLower
import MLEJets.Bridge.P2NoisyTVTrace

/-!
# `htr` of `thm:part2`(c) for `affModelK`: covariance form and the field lower bound from Construction 2

Paper: `supp/part2.tex`, proof of `prop:nlkl`, "(ID1) by (c)" (`prop:kl-ID`(c), noisy Construction 2). The input
`htr` of `affFamilyK_nlbeta_c_box'` is `tr(Eₙ(u)²) ≥ c|u|² − C` for the representation `affL2RepNat`.

* `affL2RepNat_trE_eq`: `tr(Eₙ(u)²) = tr(G⁻¹XG⁻¹X)`, `G = Σₙ(0,η₀)`, `X = Σₙ(u,η₀) − G` (`L2Rep.trace_E_sq_eq`).
* **`affL2RepNat_trE_ge_tv`**: the field part of (ID1) for this model. Given the Construction 2 data on a
  sub-design (`constr2_mixed_concrete`) and the Rayleigh clause for `W⁻¹X_{T'}W⁻ᵀ`,
  `κ_U(σ₀ε_N, ε_U, γ̃)ϖ⁻¹{(1−η)(∫(c+g')² − E_lat) − η⁻¹E_diag} ≤ tr(Eₙ(u)²)` (`P2CovData.noisy_tv_trace`).

`∫_{ρ≤|ω|≤K'}(e^{S_u}−1)² ≥ c(…)` (the Gram bound for `1, λ` on the band); the `E_lat`, `E_diag` bookkeeping; and
the noise coordinate (the `ℓ²` block, (ID2) of `prop:nlkl`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open scoped Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`tr(Eₙ(u)²)` for `affL2RepNat` in covariance form.** -/
theorem affL2RepNat_trE_eq (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (n : ℕ) (u : Fin (2 + 1) → ℝ) :
    let C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
    ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u *
        (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u).trace =
      ((C.Sig n 0 C.η0)⁻¹ * (C.Sig n (WithLp.toLp 2 u) C.η0 - C.Sig n 0 C.η0) * (C.Sig n 0 C.η0)⁻¹ *
        (C.Sig n (WithLp.toLp 2 u) C.η0 - C.Sig n 0 C.η0)).trace := by
  intro C
  have h := L2Rep.trace_E_sq_eq (affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ) n u
  simp only [WithLp.toLp_zero] at h
  exact h

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper in
/-- **The field part of (ID1) for `affModelK`** (`P2CovData.noisy_tv_trace` on `affCNat`, with `f₀` of the link
family and `affL2RepNat_trE_eq`): Construction 2 data on a sub-design and the Rayleigh clause for the sub-design image
`W⁻¹X_{T'}W⁻ᵀ` of `X = Σₙ(u) − Σₙ(0)` give the lower bound of `lem:tv-sum`(d) for `tr(Eₙ(u)²)`. -/
theorem affL2RepNat_trE_ge_tv (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    {aτ : ℝ} (haτ : 2 * β0 + (d : ℝ) / 2 ≤ aτ) (Cs Lc : ℝ) (hLc : 0 < Lc) :
    let C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
    let P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
    ∃ Cb Cc : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (u : Fin (2 + 1) → ℝ)
      (k : ℕ) (e : Fin k → Fin (C.K n)), Function.Injective e → ∀ (W Wi : Matrix (Fin k) (Fin k) ℝ),
      Wi * W = 1 → W * Wi = 1 → W * Wᵀ = specCov volume (C.x n ∘ e) P.f0 →
      ∀ (M' : ℕ) (ρ Kb R : ℝ), 0 ≤ R → 2 * R ≤ ρ → 2 * (√d * (2 * Real.pi / Lc)) ≤ ρ → 1 ≤ ρ →
      ∀ (v : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → Fin k → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) × Fin 2 → (Fin k ⊕ Fin M') ⊕ (Fin k ⊕ Fin M') → ℝ)
        (εN εU γt : ℝ),
      (∀ i, star (v i) ⬝ᵥ v i = 1) →
      (∀ c : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → ℂ,
        (star (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ v i)) ⬝ᵥ
          (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ v i))).re ≤ εN ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      0 ≤ εN → 0 ≤ εU → 0 ≤ γt →
      (∀ c : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) × Fin 2 → ℝ,
        (∑ p, c p • ut p) ⬝ᵥ (∑ p, c p • ut p) ≤ γt * ∑ p, c p ^ 2) →
      (∀ c : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) × Fin 2 → ℝ,
        (∑ p, c p • (rvec (unitTwo p.2 • (Sum.elim (v p.1) (0 : Fin M' → ℂ))) - ut p)) ⬝ᵥ
          (∑ p, c p • (rvec (unitTwo p.2 • (Sum.elim (v p.1) (0 : Fin M' → ℂ))) - ut p)) ≤
            εU ^ 2 * ∑ p, c p ^ 2) →
      ∀ (c ε' : ℝ) (g' m o dk : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g' → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / Lc) ρ Kb) g' m o Cs →
      (∀ k ∈ latK d (2 * Real.pi / Lc) ρ Kb, dk k ≤ ε' * m k) →
      (∀ i, |(star (v i) ⬝ᵥ ((Wi * (C.Sig n (WithLp.toLp 2 u) C.η0 - C.Sig n 0 C.η0).submatrix e e * Wiᵀ).map
          (fun x : ℝ => (x : ℂ)) *ᵥ v i)).re - (c + g' (lcPt d (2 * Real.pi / Lc) i.1))| ≤
        ekC P.f0 χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / Lc) i.1) + dk (lcPt d (2 * Real.pi / Lc) i.1)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      kappaU (Real.sqrt σ0sq * εN) εU γt * ((2 * Real.pi / Lc) ^ d)⁻¹ *
          ((1 - η) * ((∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / Lc)) ρ Kb c m o) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) ≤
        ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u *
          (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u).trace := by
  intro C P
  obtain ⟨Cb, Cc, hCb, hCc, hT⟩ := C.noisy_tv_trace (P.noisy_F_zero L K xd _ _ σ0sq hσ) P.densityRatio_f0 hχ hne
    haτ Cs Lc hLc
  refine ⟨Cb, Cc, hCb, hCc, fun n u k e he W Wi hWi hWi' hW M' ρ Kb R hR hRρ hrρ hρ1 v ut εN εU γt hv1 hnoise
    hεN hεU hγt hGt hUt c ε' g' m o dk hgm hmm hom henv hdk hray η hη0 hη1 => ?_⟩
  have hX : (C.Sig n (WithLp.toLp 2 u) C.η0 - C.Sig n 0 C.η0)ᵀ = C.Sig n (WithLp.toLp 2 u) C.η0 - C.Sig n 0 C.η0 := by
    rw [Matrix.transpose_sub]
    have h1 := (C.Sig_pd n (WithLp.toLp 2 u) C.η0).isHermitian.eq
    have h0 := (C.Sig_pd n 0 C.η0).isHermitian.eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h0
    rw [h1, h0]
  rw [affL2RepNat_trE_eq a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n u]
  exact hT n _ hX k e he W Wi hWi hWi' hW M' ρ Kb R hR hRρ hrρ hρ1 v ut εN εU γt hv1 hnoise hεN hεU hγt hGt hUt
    c ε' g' m o dk hgm hmm hom henv hdk hray η hη0 hη1

end MLEJets.NlBetaW
