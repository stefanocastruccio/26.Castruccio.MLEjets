import MLEJets.Bridge.NlBetaNoisyID1Sym_53c
import MLEJets.Bridge.NlBetaFieldB_53m

/-!
# the (ID1) field bound of the 53c chain, stage C

Generated from `NlBetaNoisyID1Sym_53c` (`w53m/gen.py`): the statement of `nlbeta_c_eta0_paper_C_53c` without the far-region
and design-atom inputs, concluding the remainder-form field bound (ID1) instead of the expansion. Used for the
joint-over-`H` theorem `nlbeta_c_jointH_paper_53m`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage C (`nlbeta_c_eta0_paper_C_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_C_53m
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
    -- the band bound (`ass:nlbeta`(iv) at `K'`), the identification bound, the truncation remainder
    ∀ {cB CB : ℝ}, 0 < cB →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      cB * ((P.cKT L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) (Kp n) ^ 2 + P.dlt L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) P.iβ ^ 2) * Kp n ^ d +
        ∑ b, P.BvT L (jetΔ (P.natΔ L K xd σ0sq)) n (jetRest q u.ofLp) b ^ 2 * bSqP d (P.γT γ b) (Kp n)) ≤
        (∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω ^ 2) + CB) →
    ∀ {cU CU CT : ℝ}, 0 < cU →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n, cU * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - CU ≤
      ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω ^ 2) →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      P.truncRem_53c L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ n u (P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u) ≤ CT) →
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
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_field_B_53m L K xd σ0sq hσ D2ℓ h hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT CK
    hKpN hKK ρ hρT hρK Atr Bb hbA hKA cB CB hcB hband cU CU CT hcU hI hY
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hG := NlBetaAss_52m.quNearG_53c P h hF3
  have hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d := fun b => ⟨h.γ_nonneg b, by linarith [h.γ_le b]⟩
  have hCF : 0 ≤ C + Real.log 2 := hN.CF_nonneg
  have hCG := hG.nonneg
  set Bm : ℝ := (1 + (C + Real.log 2)) * R + BH + 2 * Bb
  set M0 : ℝ := 4 * (Real.exp Bm * ((C + Real.log 2) + 2)) +
    Real.exp Bm * ((CG + 2) * (2 + ∑ j, (2 : ℝ) ^ (γ j + 1)) * 2 ^ ((d : ℝ) / 2 + 1) + 4)
  have hM0 : 0 < M0 := by
    have : 0 < 4 * (Real.exp Bm * ((C + Real.log 2) + 2)) := by positivity
    have : 0 ≤ Real.exp Bm * ((CG + 2) * (2 + ∑ j, (2 : ℝ) ^ (γ j + 1)) * 2 ^ ((d : ℝ) / 2 + 1) + 4) := by
      positivity
    linarith
  have hCs1 : (1 : ℝ) ≤ 2 ^ ((d : ℝ) / 2 + 1) := Real.one_le_rpow (by norm_num) (by positivity)
  have hSy : ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
          (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
          (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      QuSymEnv P.f0 (P.γT γ) M0 M0 (M0 / (Real.exp Bm * ((C + Real.log 2) + 1))) ((2 : ℝ) ^ ((d : ℝ) / 2 + 1))
        cB CB (ρ n) (Kp n) (P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u)
        (∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω ^ 2) := by
    filter_upwards [hband, hbA, hKA, hKpT.eventually_ge_atTop 1, hρT.eventually_ge_atTop 2] with n hbn hbAn hKAn
      hK1 hρ2 u hu
    exact P.noisy_quSymEnv_53c L K xd hd (P.natΔ L K xd σ0sq) γ hγ hN hG (fun n => 2 / L n) Atr
      (P.nearSym_calU_53c L K xd D2ℓ σ0sq hσ h.sub γ κ Cs A0 wN Cn hu) hbAn hK1 hKAn hρ2 (hbn u hu)
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT hKpN
    hKK ρ hρT hρK (P.γT γ) (P.γT_bounds γ hγ) hM0.le hM0.le (div_pos hM0 (by positivity)) hCs1 hcB
    _ _ hSy hcU hI hY

end NlBetaFamily

end MLEJets.NlBeta
