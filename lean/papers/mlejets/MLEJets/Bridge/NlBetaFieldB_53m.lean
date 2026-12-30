import MLEJets.Bridge.NlBetaNoisyID1Fam_53c

/-!
# the (ID1) field bound of the 53c chain, stage B

Generated from `NlBetaNoisyID1Fam_53c` (`w53m/gen.py`): the statement of `nlbeta_c_eta0_paper_B_53c` without the far-region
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
open AsymptoticStats (UnifQuadApproxOn)
open scoped Matrix
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage B (`nlbeta_c_eta0_paper_B_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_B_53m
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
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
    -- the truncated-symbol data on the near set
    ∀ {p : ℕ} (γS : Fin p → ℝ), (∀ b, 0 ≤ γS b ∧ 2 * γS b ≤ d) →
    ∀ {C₀ Ae C0' Cs' cB CB : ℝ}, 0 ≤ C₀ → 0 ≤ Ae → 0 < C0' → 1 ≤ Cs' → 0 < cB →
    ∀ (Sy : ℕ → P2Vec (q + 1) → E → ℝ) (I : ℕ → P2Vec (q + 1) → ℝ),
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      QuSymEnv P.f0 γS C₀ Ae C0' Cs' cB CB (ρ n) (Kp n) (Sy n u) (I n u)) →
    ∀ {cU CU CT : ℝ}, 0 < cU →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n, cU * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - CU ≤ I n u) →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      P.truncRem_53c L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ n u (Sy n u) ≤ CT) →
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
  refine ⟨0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT CK
    hKpN hKK ρ hρT hρK p γS hγS C₀ Ae C0' Cs' cB CB hC₀ hAe hC0' hCs' hcB Sy I hSy cU CU CT hcU hI hY
  obtain ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩ := P.nlbeta_field_rem_of_quSymEnv_53c L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ D2ℓ (fun j => GaussianLean.R1.wP (γ j)) κ Cs hd
    (NlBetaAss_52m.slowVar_f0_53c P h) hK hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT hKpN hKK ρ hρT hρK γS
    hγS hC₀ hAe hC0' hCs' hcB _ Sy I hSy hcU hI hY
  exact ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩

end NlBetaFamily

end MLEJets.NlBeta
