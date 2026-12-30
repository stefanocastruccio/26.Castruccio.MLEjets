import MLEJets.Bridge.NlBetaNoisyCAFinal_52u
import MLEJets.Bridge.NlBetaNoisyCoreEv_52u

/-!
# `prop:nlbeta`(c) with the nuisance fixed at `η*`, general family: from `prop:nlbeta`(a), (ID1) and `cor:far`(c)

* `nlbeta_htr_rawSet_52u`: the identification bound on the near part of the raw set from the field bound (ID1) for any
  family with `QuNearF` (used for the rebased family);
* **`nlbeta_c_star_A_52u`**: `nlbeta_c_star_ev_52u` ('s `nlbeta_c_star_52m` with its (V3) input repaired)
  with the norming rates, the eigenvalue bounds and the (V3) orders of both the original and the rebased model derived
  from `ass:infoeps` (`nlbeta_infoEps_rates_52u`, `hω_of_infoEps_52u`), and the identification bound of the rebased
  model from its field bound (ID1). Remaining inputs: `ass:infoeps` for the original model and for the model rebased at
  `(ϑ₀,η*)`, and, for the rebased model, (ID1) and `cor:far`(c).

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
/-- **The identification bound on the near part of the raw set from the field bound (ID1)**, any `NlBetaFamily`
with `QuNearF` on `Θ' ⊇ Θ` (so it applies to the rebased family): (ID2) from `QuNearF` and the (V3) input, the noise
block, and `nlbeta_htr_of_field_rem_52u`. -/
theorem nlbeta_htr_rawSet_52u {Θ Θ' : Set (Fin q → ℝ)} (hsub : Θ ⊆ Θ') {H : Set (P2Vec r)} {γ : Fin q → ℝ}
    {R CF BH : ℝ} (hN : P.QuNearF Θ' H (fun j => GaussianLean.R1.wP (γ j)) R CF BH)
    {S : Set ℝ} {κ0 κ : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0) (hκ : κ0 < κ) (Cs : ℝ)
    (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hK : Tendsto K atTop atTop)
    (hω : ∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ᶠ n in atTop, ∀ a, Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) ∧
        Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, P.natΔ L K xd σ0sq n a ^ 2 * ∫ ω, P.envF_52m
        (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 *
          min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') ∧
      (∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a ^ 4 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0)))
    {c₁ C₁ : ℝ} {ε : ℕ → ℝ} (hc₁ : 0 < c₁) (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 ≤ ε n)
    (hfield : ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
        (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace) :
    ∃ cK CK : ℝ, 0 < cK ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
        (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      cK * ‖u‖ ^ 2 - CK ≤ ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
          (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp).trace := by
  set Δ := P.natΔ L K xd σ0sq
  set U := P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ
    κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S)
  have hmem : ∀ n, ∀ u ∈ U n, |nc Δ σ0sq n * u (Fin.last q)| ≤ κ ∧
      jetRest q u.ofLp ∈ P.calU L (jetΔ Δ) Θ' (fun n => max (2 * 2 / L n) 0) n := by
    intro n u hu
    obtain ⟨⟨h1, h2⟩, h3⟩ := hu
    have h2' := hSκ _ h2
    rw [mul_div_cancel_left₀ _ hσ.ne', Real.log_exp] at h2'
    refine ⟨h2'.trans hκ.le, hsub h1, ?_⟩
    have e : jetΔ Δ n P.iβ * jetRest q u.ofLp P.iβ = Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ) := rfl
    rw [e]
    have h3' : |Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| < 2 / L n := h3
    have hL : 0 < L n := by
      by_contra hL; replace hL := not_lt.1 hL
      have : 2 / L n ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hL
      linarith [abs_nonneg (Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ))]
    refine h3'.le.trans ((div_le_div_of_nonneg_right (by norm_num) hL.le).trans (le_max_left _ _))
  obtain ⟨C₀, hC₀, hID2⟩ := P.nlbeta_ID2_52u L K xd Δ (P.natΔ_pos L K xd σ0sq) σ0sq hσ hD hxD
  obtain ⟨hint, ⟨C', hC'⟩, -⟩ := hω C₀ hC₀.le
  have hID := hID2 hN (fun n => max (2 * 2 / L n) 0) (fun n => le_max_right _ _) (hK.eventually_ge_atTop 1)
    (hint.mono fun n hn a => (hn a).1) hC'
  set C₂ := (q : ℝ) * (Real.exp ((1 + CF) * R + BH) * max CF 2) ^ 2 * max C' 0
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
  exact P.nlbeta_htr_of_field_rem_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd σ0sq
    hσ κ Cs U (fun n u hu => (hmem n u hu).1) hc₁ hC₂ (hK.eventually_gt_atTop 0) ε hε hε0 hfield hID'

set_option maxHeartbeats 8000000 in
/-- **`prop:nlbeta`(c), the nuisance fixed at `η* ∈ H ∩ H'`, general family, from `prop:nlbeta`(a)** (see the module
doc): every maximiser over the raw `Θ × {η*} × S` (stage statistic) expands under `P₀`,
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`. -/
theorem nlbeta_c_star_A_52u {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ}
    {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (ηs : P2Vec r) (hηs : ηs ∈ H)
    (hηs' : ηs ∈ H') {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D)
    (hIE0 : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j))) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    -- the rebased model: `prop:nlbeta`(a), the identification bound and `cor:far`(c) at the truth `(ϑ₀,η*)`
    (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ (Ds : P2Design ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq)
      ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {c₁ C₁ : ℝ} {ε : ℕ → ℝ}, 0 < c₁ → Tendsto ε atTop (𝓝 0) → (∀ n, 0 ≤ ε n) →
    (∀ᶠ n in atTop, ∀ u ∈ P2near ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq)
        ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyRawSet_52m L ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * (((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyCov L K xd ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq) ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        (((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq) ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq) ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyRawSet_52m L ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq) σ0sq Θ S) {ηs} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    ∀ uh eh, ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).IsMax
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).L
      (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {ηs} uh eh →
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh →
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).Expand uh P.η0 := by
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, c₀, hc₀, hEig0⟩ := P.nlbeta_infoEps_rates_52u L K xd σ0sq hσ hd γ hγ hLn hK hIE0
  have hω := P.hω_of_infoEps_52u L K σ0sq hσ xd hd γ hγ hLn hK hIE0
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_star_ev_52u D2ℓ L K xd σ0sq hσ h ηs hηs hηs' hS hSκ hLn hK A hd hD hxD hc₀
    (hEig0 A) hΔj hβL hω
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hIEs Ds c₁ C₁ ε hc₁ hε hε0 hfield hfar hb hdes
  obtain ⟨hΔjs, hβLs, cE, hcE, hEigs⟩ := (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').nlbeta_infoEps_rates_52u
    L K xd σ0sq hσ hd γ hγ hLn hK hIEs
  have hωs := (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').hω_of_infoEps_52u L K σ0sq hσ xd hd γ hγ hLn hK hIEs
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hNs : (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').QuNearF Θ' H (fun j => GaussianLean.R1.wP (γ j)) R
      (C + Real.log 2) (2 * BH) := P.rebase_quNearF_52m ηs h.c_pos _ _ _ hN hηs
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  obtain ⟨cK, CK, hcK, htr⟩ := (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').nlbeta_htr_rawSet_52u D2ℓ L K xd σ0sq hσ
    h.sub hNs hSκ hκ Cs A0 wN Cn hD hxD hK hωs hc₁ hε hε0 hfield
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hΔjs hβLs hcE (hEigs _) hωs Ds hcK htr hfar hb hdes

end NlBetaFamily

end MLEJets.NlBeta
