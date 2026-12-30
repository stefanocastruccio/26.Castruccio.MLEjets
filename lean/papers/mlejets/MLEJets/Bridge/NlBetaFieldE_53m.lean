import MLEJets.Bridge.NlBetaNoisyID1Tail_53c
import MLEJets.Bridge.NlBetaFieldD_53m

/-!
# the (ID1) field bound of the 53c chain, stage E

Generated from `NlBetaNoisyID1Tail_53c` (`w53m/gen.py`): the statement of `nlbeta_c_eta0_paper_E_53c` without the far-region
and design-atom inputs, concluding the remainder-form field bound (ID1) instead of the expansion. Used for the
joint-over-`H` theorem `nlbeta_c_jointH_paper_53m`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.Bridge
open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Noisy GaussianLean.L2Compression
namespace P2CovData
variable {q r d : ℕ} {C : P2CovData q r d}
end P2CovData
end MLEJets.Bridge
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.L2Noisy GaussianLean.R1 MLEJets.QuClose
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage E (`nlbeta_c_eta0_paper_E_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_E_53m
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
    -- Construction 2 data
    ∀ {D₂ : Set E}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m → 2 * P.β0 < 2 * (m : ℝ) + 2 →
    ∀ (hf : ℕ → ℝ), (∀ n, 0 < hf n) → Tendsto hf atTop (𝓝 0) →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ hf n) →
    ∀ (Kp : ℕ → ℝ), (∀ᶠ n in atTop, Kp n ≤ hf n ^ (-(1 - closeExp d m))) → Tendsto Kp atTop atTop →
    ∀ {CK : ℝ}, (∀ᶠ n in atTop, hf n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK) →
    Tendsto (fun n => bSqP d 0 (Kp n) / (K n : ℝ)) atTop (𝓝 0) →
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ Kp n) →
    -- the truncation radius
    ∀ (Atr : ℕ → ℝ) {Bb : ℝ}, (∀ᶠ n in atTop, 2 / L n * Real.log (1 + Atr n) ≤ Bb) →
    (∀ᶠ n in atTop, 3 / 2 * Kp n ≤ Atr n) →
    -- `ass:nlbeta`(iv) at `K'`: the window `|β − β₀| ≤ C₀/log K'` and a slowly growing excision radius `ρ`
    ∀ {C0 : ℝ}, (∀ᶠ n in atTop, 2 / L n ≤ C0 / Real.log (Kp n)) →
    (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + Kp n)) ^ 2 ≤ Kp n ^ d) →
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (Kp n)) →
    ∀ {cU CU CT : ℝ}, 0 < cU →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n, cU * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - CU ≤
      ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω ^ 2) →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      (Integrable fun ω => P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω * P.f0 ω) ∧
      (Integrable fun ω => (P.fieldSymb_52u L (P.natΔ L K xd σ0sq) n u ω - P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω) ^ 2 * P.f0 ω) ∧
      ∫ ω, (P.fieldSymb_52u L (P.natΔ L K xd σ0sq) n u ω - P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω) ^ 2 * gramDensEps volume (xd n) P.f0 σ0sq ω ≤ CT) →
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
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_field_D_53m L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT CK
    hKpN hKK ρ hρT hρK Atr Bb hbA hKA C0 hC0 hρ1 hρ2 cU CU CT hcU hI hY
  refine hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT hKpN
    hKK ρ hρT hρK Atr hbA hKA hC0 hρ1 hρ2 (CT := CT) hcU hI ?_
  filter_upwards [hY] with n hn u hu
  obtain ⟨h1, h2, h3⟩ := hn u hu
  exact (P.truncRem_le_53c L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ n u _
    (P.measurable_rTr _ _ _ _ _ _ _ _) h1 h2).trans h3

end NlBetaFamily

end MLEJets.NlBeta
