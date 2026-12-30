import MLEJets.Bridge.NlBetaNoisyID1Sat_53c
import MLEJets.Bridge.NlBetaFieldG_53m

/-!
# the (ID1) field bound of the 53c chain, stage H

Generated from `NlBetaNoisyID1Sat_53c` (`w53m/gen.py`): the statement of `nlbeta_c_eta0_paper_H_53c` without the far-region
and design-atom inputs, concluding the remainder-form field bound (ID1) instead of the expansion. Used for the
joint-over-`H` theorem `nlbeta_c_jointH_paper_53m`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage H (`nlbeta_c_eta0_paper_H_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_H_53m
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    -- a quasi-uniform design: fill distance `≤ C_h max(Kₙ,1)^{-1/d}` on `D₂` (Construction 2 at `K' = N_n`)
    ∀ {D₂ : Set E}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m → 2 * P.β0 < 2 * (m : ℝ) + 2 →
    closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    -- the excision radius (`ρₙ → ∞` slowly)
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ noiseFreq P.β0 (K n)) →
    (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + noiseFreq P.β0 (K n))) ^ 2 ≤ noiseFreq P.β0 (K n) ^ d) →
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (noiseFreq P.β0 (K n))) →
    -- the norming condition of the power coordinates (vacuous for a `(τ, β)` jet)
    ∀ {cb : ℝ}, 0 < cb →
    (∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ →
      cb ≤ P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 * bSqP d (γ a) (noiseFreq P.β0 (K n))) →
    ∃ (c₁ C₁ : ℝ) (ε : ℕ → ℝ), 0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
    ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_field_G_53m L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hm Ch hCh hfill ρ hρT hρK hρ1 hρ2
    cb hcb hbnorm
  obtain ⟨hfpos, hf0, hKp, hKpT, hKpN, hKK, hbA, hKA, hCA, hC0, hKN⟩ :=
    scales_sat_53c hd P.dim_lt hK hCh hm
  refine hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm _ hfpos hf0 hfill _ hKp hKpT hKpN hKK
    ρ hρT hρK _ (Bb := 4 * P.β0 * (1 + 1 / (P.β0 - d / 2))) ?_ hKA (C0 := 2) ?_ hρ1 hρ2 one_pos hKN hcb hbnorm
    hCA
  · filter_upwards [hbA] with n hn
    rw [hLn n]
    exact hn
  · filter_upwards [hC0] with n hn
    rw [hLn n]
    exact hn

end NlBetaFamily

end MLEJets.NlBeta
