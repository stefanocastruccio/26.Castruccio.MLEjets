import MLEJets.NlBetaAffTrFixed
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffTrK
import MLEJets.Bridge.P2NoisyTraceLower

/-!
# `htr` of `thm:part2`(c) for `affModelK`: the trace bound with the complex Construction 2 test vectors

`affL2RepNat_trE_ge_tv` (NlBetaAffTrK) takes the realified model vectors with a Gram bound `γ̃` and gives the bound
with `κ_U(σ₀ε_N, ε_U, γ̃)`. Here the Construction 2 output itself (complex `ũ_k` with Gram matrix `gramT`, as
produced by `constr2_mixed_concrete` / `constr2_mixed_concrete_pow`) is accepted, through
`P2CovData.noisy_trace_lower_fixed`, and the constant is a fixed `κ > 0` once `ε_N ≤ C_N`, `ε_U ≤ 1` and
`ρ ≥ max(ρ₁, 2R, 2r_L, 1)`. This is the trace analogue of `nlbeta_pb_lower_fixed`.

* **`affL2RepNat_trE_ge_fixed`**.

No `sorry`, no `axiom`.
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

open MLEJets.Part1Lower GaussianLean.R1 GaussianLean.Taper in
/-- **The field part of (ID1) for `affModelK` with a fixed constant, from the complex Construction 2 data**:
`κ{(1−η)(∫_{ρ≤|ω|≤K'}(c+g')² − E_lat) − η⁻¹E_diag} ≤ tr(Eₙ(u)²)` whenever the sub-design image of
`X = Σₙ(u) − Σₙ(0)` satisfies the Rayleigh clause with `c + g'`, `d_k ≤ ε'm(k)`. -/
theorem affL2RepNat_trE_ge_fixed (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (c0 : Fin d → ℝ) {Lc : ℝ} (hLc : 0 < Lc) (hsupp : Function.support χ ⊆ cube c0 Lc) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {aτ : ℝ} (haτ : 2 * β0 + (d : ℝ) / 2 ≤ aτ) (Cs CN : ℝ) :
    let C := affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
    let P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
    ∃ κ Cb Cc ρ₁ : ℝ, 0 < κ ∧ 0 ≤ Cb ∧ 0 ≤ Cc ∧ ∀ (n : ℕ) (u : Fin (2 + 1) → ℝ)
      (k : ℕ) (e : Fin k → Fin (C.K n)), Function.Injective e → ∀ (W Wi : Matrix (Fin k) (Fin k) ℝ),
      Wi * W = 1 → W * Wi = 1 → W * Wᵀ = specCov volume (C.x n ∘ e) P.f0 →
      ∀ (M' : ℕ) (ρ Kb R : ℝ), 0 ≤ R → max (max ρ₁ (2 * R)) (max (2 * (√d * (2 * Real.pi / Lc))) 1) ≤ ρ →
      ∀ (v : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → Fin k → ℂ)
        (ut : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → (Fin k ⊕ Fin M') → ℂ) (εN εU : ℝ),
      (∀ i, star (v i) ⬝ᵥ v i = 1) →
      (∀ i l, star (ut i) ⬝ᵥ ut l = TaperGrid.gramT P.f0 χ (lat Lc i.1) (lat Lc l.1)) →
      (∀ c : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → ℂ,
        (star (∑ i, c i • ((Sum.elim (v i) 0 : Fin k ⊕ Fin M' → ℂ) - ut i)) ⬝ᵥ
          (∑ i, c i • ((Sum.elim (v i) 0 : Fin k ⊕ Fin M' → ℂ) - ut i))).re ≤ εU ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      (∀ c : ↥(annIdx d (2 * Real.pi / Lc) ρ Kb) → ℂ,
        (star (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ v i)) ⬝ᵥ
          (∑ i, c i • (Wiᵀ.map (fun x : ℝ => (x : ℂ)) *ᵥ v i))).re ≤ εN ^ 2 * ∑ i, ‖c i‖ ^ 2) →
      0 ≤ εN → εN ≤ CN → 0 ≤ εU → εU ≤ 1 →
      ∀ (c ε' : ℝ) (g' m o dk : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g' → Measurable m → Measurable o →
      EnvSys (latK d (2 * Real.pi / Lc) ρ Kb) g' m o Cs →
      (∀ k ∈ latK d (2 * Real.pi / Lc) ρ Kb, dk k ≤ ε' * m k) →
      (∀ i, |(star (v i) ⬝ᵥ ((Wi * (C.Sig n (WithLp.toLp 2 u) C.η0 - C.Sig n 0 C.η0).submatrix e e * Wiᵀ).map
          (fun x : ℝ => (x : ℂ)) *ᵥ v i)).re - (c + g' (lcPt d (2 * Real.pi / Lc) i.1))| ≤
        ekC P.f0 χ (fun ω => c + g' ω) (lcPt d (2 * Real.pi / Lc) i.1) + dk (lcPt d (2 * Real.pi / Lc) i.1)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      κ * ((1 - η) * ((∫ ω in closedAnnulus ρ Kb, (c + g' ω) ^ 2) -
              ElatC d Cc (√d * (2 * Real.pi / Lc)) ρ Kb c m o) -
            η⁻¹ * EdiagC d Cb R (tauR (angFT (cplx χ)) aτ R) ε' ρ Kb m o) ≤
        ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u *
          (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u).trace := by
  intro C P
  obtain ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, hT⟩ := C.noisy_trace_lower_fixed (P.noisy_F_zero L K xd _ _ σ0sq hσ)
    P.densityRatio_f0 (linkNlBeta_slowVar a Wq.data ha hdm hmβ τ0 η0) hχ hne c0 hLc hsupp hB haτ Cs CN
  refine ⟨κ, Cb, Cc, ρ₁, hκ, hCb, hCc, fun n u => ?_⟩
  have hX : (C.Sig n (WithLp.toLp 2 u) C.η0 - C.Sig n 0 C.η0)ᵀ = C.Sig n (WithLp.toLp 2 u) C.η0 - C.Sig n 0 C.η0 := by
    rw [Matrix.transpose_sub]
    have h1 := (C.Sig_pd n (WithLp.toLp 2 u) C.η0).isHermitian.eq
    have h0 := (C.Sig_pd n 0 C.η0).isHermitian.eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h0
    rw [h1, h0]
  rw [affL2RepNat_trE_eq a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n u]
  exact hT n _ hX

end MLEJets.NlBetaW
