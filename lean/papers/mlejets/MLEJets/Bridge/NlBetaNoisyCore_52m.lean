import MLEJets.Bridge.NlBetaNoisyStar_52m

/-!
# `prop:nlbeta`(c), general family: the `η₀` theorem from its core hypotheses, and the `η*` theorem

* **`nlbeta_c_eta0_core_52m`**: `nlbeta_c_eta0_paper_natΔ_52m` with the package `NlBetaAss_52m` replaced by the parts
  it actually uses (`QuNearF`, `QuNearF2` on `Θ' × H`, `Θ` compact, a neighbourhood of `ϑ₀` inside the open `Θ'`,
  `D²ℓ` derivative and continuous at the reference nuisance), so that it applies to a family rebased at `η*`.
* `NlBetaAss_52m.rebase_quNearF_52m`: `QuNearF` for the rebased family (nuisance bracket `2B_H`).
* **`nlbeta_c_star_52m`**: **`prop:nlbeta`(c) with the nuisance FIXED at `η* ∈ H`, general family under
  `NlBetaAss_52m`, natural norming, `Lₙ = log N_n`**: every maximiser of the likelihood over `Θ × {η*} × S` that is a
  statistic of the stage data is efficient under `P₀`. Inputs: for the rebased family (truth `(ϑ₀,η*)`) the three
  analytic ingredients of `nlbeta_c_eta0_paper_natΔ_52m` ((a)-orders, identification bound, `cor:far`(c)); for the
  original model the eigenvalue bounds of `Γₙ(η₀)` and the jet orders giving (c1)–(c3) at `η*`
  (`nlbeta_stab_eta_nat_52m`).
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
open Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 2000000 in
/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family, from the core hypotheses** (natural norming, `Lₙ = log N_n`). -/
theorem nlbeta_c_eta0_core_52m {Θ Θ' : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {γ : Fin q → ℝ} {R CF BH : ℝ}
    (hN : P.QuNearF Θ' H (fun j => GaussianLean.R1.wP (γ j)) R CF BH)
    (hN2 : P.QuNearF2 Θ' H (fun j => GaussianLean.R1.wP (γ j)) CF D2ℓ)
    (hΘc : IsCompact Θ) (hΘn : Θ ∈ 𝓝 P.ϑ0) (hΘ' : IsOpen Θ') (hsub : Θ ⊆ Θ')
    (hD2 : ∀ θ ∈ Θ', ∀ ω a, HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single a 1)) (D2ℓ θ P.η0 ω a) θ)
    (hD2c : ∀ ω a, ContinuousOn (fun θ => D2ℓ θ P.η0 ω a) Θ')
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (Cs κ : ℝ) (hCs : max (CsN R CF BH) 1 ≤ Cs) (hκ : κ0 < κ)
    (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ) (hwN : ∀ t, 0 ≤ wN t) (hCn : 0 ≤ Cn)
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hΔj : ∀ a : Fin q, Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc a)) atTop (𝓝 0))
    (hβL : Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    {cE CE : ℝ} (hcE : 0 < cE)
    (hEig : ∀ᶠ n in atTop, P2EigIn ((P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
      (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).Γn n P.η0) cE CE)
    (hω : ∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ n a (k : ℕ), Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, P.natΔ L K xd σ0sq n a ^ 2 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') ∧
      (∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a ^ 4 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0)))
    (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn))
    {cK CK : ℝ} (hcK : 0 < cK)
    (htr : ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
        (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      cK * ‖u‖ ^ 2 - CK ≤ ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
          (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp).trace)
    (hfar : P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  intro M
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A0 hK
  have hΔ0 : ∀ a, Tendsto (fun n => (P.natΔ L K xd σ0sq) n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  obtain ⟨hLt, hA1, hbA, hKA⟩ := trunc_natural_52m P.dim_lt hLn hK
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  have h0' : P.ϑ0 ∈ Θ' := hsub (mem_of_mem_nhds hΘn)
  have hV3 := P.V3_of_orders_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs hD hxD hwm hN.w0 hω hnz
  obtain ⟨hint2, hint4, hL2, hL4⟩ := hV3
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L (P.natΔ L K xd σ0sq) hLt hβL
  obtain ⟨ρ', hρ', hΘρ'⟩ := Metric.isOpen_iff.1 hΘ' P.ϑ0 h0'
  have hLM := P.noisyRepB_localM_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 hwm
    (fun n => le_max_right _ _) (lt_of_le_of_lt hκ0 hκ) hCs hρ' hΘρ' hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hR := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs hwm
    (Eventually.of_forall hint2) (Eventually.of_forall hint4)
  obtain ⟨c1, C1, hc1, hev⟩ := P.nlbeta_hypF1_near_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs
    ((A0.withL2Spec (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs)).withL2Nuis
      (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs) wN Cn) hd hN (2 * 2)
    (hκ0.trans hκ.le) _ hA1 hbA hKA hbt (hK.eventually_gt_atTop 0)
  have hF1 : (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).HypF1
      (P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)
        (Fin.castSucc P.iβ) L (2 * 2) (P.noisyRawU_52m L (P.natΔ L K xd σ0sq) σ0sq κ Θ')) {P.η0} :=
    ⟨c1, C1, hc1, hev.mono fun n hn u hu η hη => by
      rw [Set.mem_singleton_iff.1 hη]; exact hn u hu P.η0 hN.η0mem⟩
  have hsubU : ∀ n, P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S n ⊆ P.noisyRawU_52m L (P.natΔ L K xd σ0sq) σ0sq κ0 Θ n :=
    fun n => P.noisyRawSet_sub_52m L (P.natΔ L K xd σ0sq) σ0sq hσ hSκ n
  have hcub := P.cubeHull_noisyRawU_52m L (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hκ hΘc hΘ' hsub hΔ0 hβL hsubU
  have hKid := P.nlbeta_hypK_of_trace_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    hcub (hLt.eventually_gt_atTop 0) hF1 hcK htr
  have hd3 := P.nlbeta_d3_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn hΘ' h0' hD2 hD2c hΔ0 hβL hLM hR
  exact P.nlbeta_c_eta0_G_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn hwN hCn hd
    hD hxD (hK.eventually_gt_atTop 0) hN hN2 hwm hCs (κ0 := κ0 + (κ - κ0) / 2) (by linarith) (by linarith) hΘc hΘ'
    hsub h0' (fun n => (P.noisyRawSet_sub_52m L (P.natΔ L K xd σ0sq) σ0sq hσ (fun s hs => (hSκ s hs).trans (by linarith)) n))
    (fun T => P.noisyRawSet_balls_52m L (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hΘn hS hΔ0 hβL T) hΔ0 hβL hLt hcE hEig hnz
    ⟨hint2, hint4, hL2, hL4⟩ _ hA1 hbA hKA Ds (fun _ _ => hKid) hfar hd3
    (fun {_} hc' {_} hε => P.nlbeta_farChaos_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn hN hN2 hCs hκ0 hκ hΘc hΘ'
      hsub h0' hsubU hΔ0 hβL hLt hLM hR hF1 hc' hε) hb hdes

/-- `QuNearF` for the rebased family: the same bounds, nuisance bracket relative to `η*` (`2B_H`). -/
theorem rebase_quNearF_52m (ηs : P2Vec r) {c0' C0' Cβ' : ℝ} (hc0 : 0 < c0')
    (hlo : ∀ ω, c0' * (1 + ‖ω‖) ^ (-(2 * P.β0)) ≤ Real.exp (P.ℓ P.ϑ0 ηs ω))
    (hhi : ∀ ω, Real.exp (P.ℓ P.ϑ0 ηs ω) ≤ C0' * (1 + ‖ω‖) ^ (-(2 * P.β0)))
    (hsβ : ∀ ω, |P.Dℓ P.ϑ0 ηs ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ Cβ')
    {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {R CF BH : ℝ}
    (hN : P.QuNearF Θc H w R CF BH) (hηs : ηs ∈ H) :
    (P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).QuNearF Θc H w R CF (2 * BH) :=
  ⟨hN.conv, hN.mem0, hN.bdd, hN.w0, hN.w1, hN.Fβ, hN.Fj, fun η hη ω => by
    show |P.ℓ P.ϑ0 η ω - P.ℓ P.ϑ0 ηs ω| ≤ 2 * BH
    have h1 := hN.nuis η hη ω
    have h2 := hN.nuis ηs hηs ω
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith, hηs⟩


set_option maxHeartbeats 2000000 in
/-- **`prop:nlbeta`(c) with the nuisance FIXED at `η* ∈ H`, general family under `NlBetaAss_52m`** (natural norming,
`Lₙ = log N_n`, ML over `Θ × {η*} × S`): every maximiser that is a statistic of the stage data is efficient under
`P₀`, `Expand ϑ̂ η₀`. Inputs: for the family rebased at `η*` (`NlBetaAss_52m.rebaseFam_52m`, truth `(ϑ₀,η*)`) the
analytic ingredients of `nlbeta_c_eta0_core_52m` ((a)-orders, identification bound, `cor:far`(c)); for the original
model the eigenvalue bounds of `Γₙ(η₀)` and the jet orders (which give (c1)–(c3) at `η*`). -/
theorem nlbeta_c_star_52m {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ}
    {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (ηs : P2Vec r) (hηs : ηs ∈ H)
    (hηs' : ηs ∈ H') {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D)
    -- the original model: eigenvalues of `Γₙ(η₀)` and the jet orders (for (c1)–(c3) at `η*`)
    {c₀ C₀' : ℝ} (hc₀ : 0 < c₀)
    (hEig0 : ∀ᶠ n in atTop, P2EigIn (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
      A).Γn n P.η0) c₀ C₀')
    (hΔj : ∀ a : Fin q, Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc a)) atTop (𝓝 0))
    (hβL : Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    (hω : ∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ n a (k : ℕ), Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, P.natΔ L K xd σ0sq n a ^ 2 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') ∧
      (∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a ^ 4 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0))) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    -- the rebased model: `prop:nlbeta`(a), the identification bound and `cor:far`(c) at the truth `(ϑ₀,η*)`
    (∀ a : Fin q, Tendsto (fun n => (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq n (Fin.castSucc a)) atTop (𝓝 0)) →
    Tendsto (fun n => (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0) →
    ∀ {cE CE : ℝ}, 0 < cE →
    (∀ᶠ n in atTop, P2EigIn (((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
      ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq) ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).Γn n ηs) cE CE) →
    (∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ n a (k : ℕ), Integrable (fun ω => (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ k * min C₀ ((K n : ℝ) * (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').f0 ω / σ0sq))) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq n a ^ 2 * ∫ ω, (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').f0 ω / σ0sq) ≤ C') ∧
      (∀ a, Tendsto (fun n => (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq n a ^ 4 * ∫ ω, (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').f0 ω / σ0sq)) atTop (𝓝 0))) →
    ∀ (Ds : P2Design ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq)
      ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)) {cK CK : ℝ}, 0 < cK →
    (∀ᶠ n in atTop, ∀ u ∈ P2near ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
        ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq) ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyRawSet_52m L ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq) σ0sq Θ S) n,
      cK * ‖u‖ ^ 2 - CK ≤ (((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq)
        ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp *
        ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq)
          ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs).E n u.ofLp).trace) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyRawSet_52m L ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq) σ0sq Θ S) {ηs} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    ∀ uh eh, ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).IsMax
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).L
      (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {ηs} uh eh →
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh →
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).Expand uh P.η0 := by
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hN2 := h.quNearF2log_52m
  refine ⟨max (CsN R (C + Real.log 2) (2 * BH)) 1, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hΔjs hβLs cE CE hcE hEigs hωs Ds cK CK hcK htr hfar hb hdes uh eh hmax hst
  have hNs : (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').QuNearF Θ' H (fun j => GaussianLean.R1.wP (γ j)) R
      (C + Real.log 2) (2 * BH) := P.rebase_quNearF_52m ηs h.c_pos _ _ _ hN hηs
  obtain ⟨θlo, θhi, hbox⟩ := h.box
  have hΘc : IsCompact Θ := by rw [hbox]; exact isCompact_Icc
  have hΘn : Θ ∈ 𝓝 P.ϑ0 := mem_interior_iff_mem_nhds.1 h.mem_int
  have hMLs := (NlBetaAss_52m.rebaseFam_52m P h ηs hηs').nlbeta_c_eta0_core_52m D2ℓ L K xd σ0sq hσ hNs ⟨hN2.D2, hN2.F2⟩ hΘc hΘn h.isOpen' h.sub
    (fun θ hθ ω a => h.D2 θ hθ ηs hηs' ω a) (fun ω a => h.D2cont ηs hηs' ω a) hS hSκ hLn hK Cs κ hCs hκ A0 wN Cn
    hwN hCn hd hD hxD hΔjs hβLs hcE hEigs hωs Ds hcK htr hfar hb hdes
  obtain ⟨hΓ, hZ, hcon, -⟩ := P.nlbeta_stab_eta_nat_52m D2ℓ L K xd σ0sq hσ h hLn hK A hd hD hxD
    (κ := 1) one_pos hΔj hβL hω hηs
  exact P.nlbeta_c_star_transfer_52m L K xd σ0sq hσ ηs h.c_pos _ _ _ A
    (((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq) ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN
      Cn).withL2Local ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ L K xd σ0sq)
        ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
    Θ S hMLs hc₀ hEig0 hΓ hZ hcon uh eh hmax hst

end NlBetaFamily

end MLEJets.NlBeta
