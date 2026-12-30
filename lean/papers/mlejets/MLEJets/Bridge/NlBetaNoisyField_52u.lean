import MLEJets.Bridge.NlBetaNoisyID2_52u
import MLEJets.Bridge.NlBetaNoisyChaosEv_52u

/-!
# `prop:nlbeta`(c), general family, natural norming: the identification bound reduced to the field bound (ID1)

Paper: `supp/part2.tex` l.612–620 ((K) on `Uₙ` by `prop:kl-ID` as in `prop:nlkl`): `prop:kl-ID`(a) combines (ID1),
the field lower bound `tr(E_p²) ≥ κ{B_n − ½c₁Q_n − C₁} − C₂N'ₙr_n²` (Construction 2 test vectors and
`ass:nlbeta`(iv)), with (ID2) and the noise block.

* **`nlbeta_c_eta0_paper_field_52u`**: `nlbeta_c_eta0_paper_natΔ_ev_52u` (the round-52m theorem with its (V3) input
  repaired, `NlBetaNoisyChaosEv_52u`) with the identification input
  `cK|u|² − CK ≤ tr(Eₙ(u)²)` replaced by the field bound (ID1) in the remainder form
  `c₁∑ₐuₐ² − C₁ − εₙKₙ(σ_ε²(u) − σ₀²)² ≤ tr(Eₙ(u)²)` (`a` over the jet coordinates, `εₙ → 0`) on the near part of
  the paper's raw `Θ × S`. (ID2) is proved (`nlbeta_ID2_52u`, from the package and the (V3) input `hω` already in the
  statement), the noise block too (`nlbeta_htr_of_field_rem_52u`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression ProbabilityTheory
open AsymptoticStats (UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family, natural norming, with (K) reduced to the field bound (ID1)**
(see the module doc). -/
theorem nlbeta_c_eta0_paper_field_52u {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    (∀ a : Fin q, Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc a)) atTop (𝓝 0)) →
    Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0) →
    ∀ {cE CE : ℝ}, 0 < cE →
    (∀ᶠ n in atTop, P2EigIn ((P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).Γn n P.η0) cE CE) →
    (∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ᶠ n in atTop, ∀ a, Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) ∧
        Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, P.natΔ L K xd σ0sq n a ^ 2 * ∫ ω, P.envF_52m
        (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 *
          min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') ∧
      (∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a ^ 4 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0))) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {c₁ C₁ : ℝ} {ε : ℕ → ℝ}, 0 < c₁ → Tendsto ε atTop (𝓝 0) → (∀ n, 0 ≤ ε n) →
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_natΔ_ev_52u D2ℓ L K xd σ0sq hσ h hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hΔj hβL cE CE hcE hEig hω Ds c₁ C₁ ε hc₁ hε hε0 hfield hfar hb
    hdes
  set Δ := P.natΔ L K xd σ0sq
  set U := P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ
    κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S)
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  -- membership: the near part of the raw set lies in `𝒰ₙ` (band `max(4/Lₙ, 0)`, `Θ'`)
  have hmem : ∀ n, ∀ u ∈ U n, |nc Δ σ0sq n * u (Fin.last q)| ≤ κ ∧
      jetRest q u.ofLp ∈ P.calU L (jetΔ Δ) Θ' (fun n => max (2 * 2 / L n) 0) n := by
    intro n u hu
    obtain ⟨⟨h1, h2⟩, h3⟩ := hu
    have h2' := hSκ _ h2
    rw [mul_div_cancel_left₀ _ hσ.ne', Real.log_exp] at h2'
    refine ⟨h2'.trans hκ.le, h.sub h1, ?_⟩
    have e : jetΔ Δ n P.iβ * jetRest q u.ofLp P.iβ = Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ) := rfl
    rw [e]
    have h3' : |Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| < 2 / L n := h3
    have hL : 0 < L n := by
      by_contra hL; replace hL := not_lt.1 hL
      have : 2 / L n ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hL
      linarith [abs_nonneg (Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ))]
    refine h3'.le.trans ((div_le_div_of_nonneg_right (by norm_num) hL.le).trans (le_max_left _ _))
  -- (ID2)
  obtain ⟨C₀, hC₀, hID2⟩ := P.nlbeta_ID2_52u L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ hD hxD
  obtain ⟨hint, ⟨C', hC'⟩, -⟩ := hω C₀ hC₀.le
  have hID := hID2 hN (fun n => max (2 * 2 / L n) 0) (fun n => le_max_right _ _) (hK.eventually_ge_atTop 1)
    (hint.mono fun n hn a => (hn a).1) hC'
  set C₂ := (q : ℝ) * (Real.exp ((1 + (C + Real.log 2)) * R + BH) * max (C + Real.log 2) 2) ^ 2 * max C' 0
  have hC₂ : 0 ≤ C₂ := by positivity
  have hID' : ∀ᶠ n in atTop, ∀ u ∈ U n,
      (((P.noisyCov L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ).x n)
          (fun ω => (P.noisyCov L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ).F n u P.η0 ω -
            (P.noisyCov L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ).F n 0 P.η0 ω) *
        ((P.noisyCov L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        specCov volume ((P.noisyCov L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ).x n)
          (fun ω => (P.noisyCov L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ).F n u P.η0 ω -
            (P.noisyCov L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ).F n 0 P.η0 ω)).trace ≤
        C₂ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2 + 1) := by
    filter_upwards [hID] with n hn u hu
    refine (hn u (hmem n u hu).2).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hC₂
  obtain ⟨cK, CK, hcK, htr⟩ := P.nlbeta_htr_of_field_rem_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd σ0sq
    hσ κ Cs U (fun n u hu => (hmem n u hu).1) hc₁ hC₂ (hK.eventually_gt_atTop 0) ε hε hε0 hfield hID'
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hΔj hβL hcE hEig hω Ds hcK htr hfar hb hdes

end NlBetaFamily

end MLEJets.NlBeta
