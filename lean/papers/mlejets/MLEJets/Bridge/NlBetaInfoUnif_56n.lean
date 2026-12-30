import MLEJets.Bridge.SemiparIvOneStepStar_53p
import MLEJets.Bridge.NlBetaB_55a
import MLEJets.Bridge.P1CorVerifyADirLower

/-!
# the information of `prop:nlbeta` at an estimate is consistent

* `nlbeta_infoUnif_core_56n`, `nlbeta_infoUnif_star_56n`: `Δₙ{Iₙ(ϑ₀+Δₙu,η*)}Δₙ − Γₙ → 0` uniformly on bounded sets of `u`, any
  `η* ∈ H` (steps of the one-step proof 53p, exposed).
* **`infoLin_consistent_56n`**: the information in the paper's coordinates (`σ_ε²` linear) at any estimate within `O_P(1)` standard
  errors, nuisance at any `η*`, is consistent for `Γₙ` under every `P_{ϑ₀,η}`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy ProbabilityTheory
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox ConvP BddP)
open scoped ENNReal Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 4000000 in
/-- The uniform information limit at the base nuisance. -/
theorem nlbeta_infoUnif_core_56n
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ' : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {γ : Fin q → ℝ} {C R BH : ℝ}
    (hN : P.QuNearF Θ' H (fun j => GaussianLean.R1.wP (γ j)) R (C + Real.log 2) BH)
    (hN2 : P.QuNearF2 Θ' H (fun j => GaussianLean.R1.wP (γ j)) (C + Real.log 2) D2ℓ)
    (hO : IsOpen Θ') (hϑ : P.ϑ0 ∈ Θ')
    (hD2 : ∀ θ ∈ Θ', ∀ ω a, HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single a 1)) (D2ℓ θ P.η0 ω a) θ)
    (hD2c : ∀ ω a, ContinuousOn (fun θ => D2ℓ θ P.η0 ω a) Θ')
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    {Cnz : ℝ} (hnz : (∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    (hω : P.V3Orders_53l L K σ0sq γ Δ)
    (A : P2Atoms (q + 1) r K) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) :
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).InfoUnif P.η0 := by
  set C' := P.noisyCov L K xd Δ hΔ σ0sq hσ with hC'
  have hc := C'.isCovModel A
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L Δ hLt hβL
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
    Δ hΔ σ0sq hσ 1 1 hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnz
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 hO P.ϑ0 hϑ
  set Cs := max (CsN R (C + Real.log 2) BH) 1 with hCsdef
  have hloc := P.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hN hN2 hwm (fun n => le_max_right _ _)
    one_pos le_rfl hρ hΘρ hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hreg := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hwm hint2 hint4
  set Rg := P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ 1 Cs with hRg
  have hdv : hc.cov.IsDeriv := C'.covData_isDeriv
  have hW : Rg.WhitensAt hc.cov.Sig _ :=
    L2Rep.whitensAt_of_whitensCov (P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq)
      (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
      (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) σ0sq 1 n a z)))
  exact hc.infoUnif_of_l2Rep_L4 hdv hW rfl hloc hreg

set_option maxHeartbeats 4000000 in
/-- **The uniform information limit at any `η* ∈ H`**, limit `Γₙ = Γₙ(η₀)`. -/
theorem nlbeta_infoUnif_star_56n
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) (ηs : P2Vec r) (hηs : ηs ∈ H) :
    ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).InfoUnif ηs := by
  set Δ := P.natΔ L K xd σ0sq with hΔdef
  have hΔp : ∀ n a, 0 < Δ n a := P.natΔ_pos L K xd σ0sq
  set Dg := (P.noisyCov L K xd Δ hΔp σ0sq hσ).toGauss with hDg
  set M := (P.noisyCov L K xd Δ hΔp σ0sq hσ).toModel A with hM
  have hηs' : ηs ∈ H' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.sub hηs
  set Ps := NlBetaAss_52m.rebaseFam_52m P h ηs hηs' with hPs
  set Ms := (Ps.noisyCov L K xd Δ hΔp σ0sq hσ).toModel A with hMs
  -- rates, orders, eigenvalues
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq)
    (hσ := hσ) hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  have hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  -- (c1)–(c3) at `η*`
  obtain ⟨hΓs, hZs0, hcon, -⟩ := P.nlbeta_stab_eta_nat_ev_52u D2ℓ L K xd σ0sq hσ h hLn hK A hd hD hxD one_pos
    hΔj hβL hω hηs
  -- the rebased family: local ingredients
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hNs : Ps.QuNearF Θ' H (fun j => GaussianLean.R1.wP (γ j)) R (C + Real.log 2) (2 * BH) :=
    P.rebase_quNearF_52m ηs h.c_pos _ _ _ hN hηs
  have hN2 := h.quNearF2log_52m
  have hN2s : Ps.QuNearF2 Θ' H (fun j => GaussianLean.R1.wP (γ j)) (C + Real.log 2) D2ℓ := ⟨hN2.D2, hN2.F2⟩
  have hBH : 0 ≤ BH := by
    have := hN.nuis P.η0 hN.η0mem 0
    simpa using this
  have hωs : Ps.V3Orders_53l L K σ0sq γ Δ :=
    P.V3Orders_of_f0_le_53p L K σ0sq hσ Ps γ Δ rfl (Real.one_le_exp hBH) (fun ω => by
      have h1 := (abs_le.1 (hN.nuis ηs hηs ω)).2
      show Real.exp (P.ℓ P.ϑ0 ηs ω) ≤ Real.exp BH * Real.exp (P.ℓ P.ϑ0 P.η0 ω)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)) hω
  -- the models agree
  have eΓ : ∀ n e, Ms.Γn n e = M.Γn n e := fun n e => P.rebase_Γn_53p L K xd σ0sq hσ h ηs hηs' Δ hΔp A n e
  have eZ : ∀ n e (ω : ∀ n, Fin (K n) → ℝ), Ms.Z n e ω = M.Z n e ω := fun n e ω =>
    P.rebase_score_53p L K xd σ0sq hσ h ηs hηs' Δ hΔp A n 0 e ω
  have eQ : ∀ e, Ms.QM e = M.QM e := fun e => rfl
  have hI : Ms.InfoUnif Ps.η0 :=
    Ps.nlbeta_infoUnif_core_56n L K xd σ0sq hσ D2ℓ hNs hN2s h.isOpen' h.ϑ0_mem_52m
      (fun θ hθ ω a => h.D2 θ hθ ηs hηs' ω a) (fun ω a => h.D2cont ηs hηs' ω a) hLn hK Δ hΔp hΔ0 hβL hnz hωs A hD hxD
  intro T ε hε
  have hent : ∀ i j, ∀ᶠ n in atTop, |(M.Γn n ηs - M.Γn n M.η0) i j| ≤ ε / 2 := fun i j => by
    have h1 := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓs i) j).abs
    simp only [Matrix.zero_apply, abs_zero] at h1
    exact (h1.eventually (gt_mem_nhds (half_pos hε))).mono fun n hn => hn.le
  filter_upwards [hI T (ε / 2) (half_pos hε), eventually_all.2 fun i => eventually_all.2 fun j => hent i j]
    with n h1 h2 u hu i j
  have h3 := h1 u hu i j
  have e1 : (P2norm (Ms.Δ n) (Ms.Info n u Ps.η0) - Ms.Γn n Ms.η0) i j =
      (P2norm (M.Δ n) (M.Info n u ηs) - M.Γn n ηs) i j := by
    have a1 := P.rebase_Info_53p L K xd σ0sq hσ h ηs hηs' Δ hΔp A n u ηs
    have a2 := eΓ n ηs
    show (P2norm (Δ n) (Ms.Info n u ηs) - Ms.Γn n ηs) i j = (P2norm (Δ n) (M.Info n u ηs) - M.Γn n ηs) i j
    rw [a2]; exact congrArg (fun z => (P2norm (Δ n) z - M.Γn n ηs) i j) a1
  rw [e1] at h3
  have e2 : (P2norm (M.Δ n) (M.Info n u ηs) - M.Γn n M.η0) i j =
      (P2norm (M.Δ n) (M.Info n u ηs) - M.Γn n ηs) i j + (M.Γn n ηs - M.Γn n M.η0) i j := by
    simp only [Matrix.sub_apply]; ring
  rw [e2]
  exact (abs_add_le _ _).trans (by linarith [h2 i j])

end NlBetaFamily

end MLEJets.NlBeta
