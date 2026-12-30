import MLEJets.Bridge.NlBetaNoisyChaos_52m

/-!
# `prop:nlbeta`(b), general family: stability in the nuisance at every `η ∈ H`, paper form

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b) (l.594–613; `thm:lk-main`(c1)–(c3)): for a family satisfying
`ass:nlbeta`, `Γₙ(η) − Γₙ(η₀) → 0`, `Zₙ(η) − Zₙ(η₀) → 0` and mutual contiguity of `P_{ϑ₀,η}` and `P_{ϑ₀,η₀}`, at every
`η ∈ H`.

* **`nlbeta_stab_eta_nat_52m`**: `nlbeta_stab_eta_52m` at the paper's centring `Lₙ = log N_n` and natural norming
  `Δₙ = diag(Iₙ)^{-1/2}`, with the band, the noise clause and (V3) supplied from the frequency-domain orders
  (`V3_of_orders_52m`, `natΔ_noise`). Inputs beyond `NlBetaAss_52m`: the jet part of `prop:nlbeta`(a) (`Δₙₐ → 0` for
  the jet coordinates, `Δₙ_βLₙ → 0`, the (V3) orders).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **`thm:lk-main`(c1)–(c3) at every `η ∈ H` for a general family under `ass:nlbeta` + `ass:F`, paper form**
(see the module doc). -/
theorem nlbeta_stab_eta_nat_52m {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) {κ : ℝ} (hκ : 0 < κ)
    (hΔj : ∀ a : Fin q, Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc a)) atTop (𝓝 0))
    (hβL : Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    (hω : ∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ n a (k : ℕ), Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, P.natΔ L K xd σ0sq n a ^ 2 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') ∧
      (∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a ^ 4 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0)))
    {η : P2Vec r} (hη : η ∈ H) :
    let M := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L (P.natΔ L K xd σ0sq) hLt hβL
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3_of_orders_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
    (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ 1 hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnz
  exact P.nlbeta_stab_eta_52m D2ℓ L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ h A hd hD hxD (fun n => le_max_right _ _) hκ hΔ0 hβL hbΔ hbt
    (Eventually.of_forall hint2) hint4 hL2 hL4 hη

end NlBetaFamily

end MLEJets.NlBeta
