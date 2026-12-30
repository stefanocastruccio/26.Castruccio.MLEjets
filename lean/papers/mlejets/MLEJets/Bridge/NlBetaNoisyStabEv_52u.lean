import MLEJets.Bridge.NlBetaNoisyV3ev_52u
import MLEJets.Bridge.NlBetaNoisyStab_52m

/-!
# repair of `NlBetaNoisyStab_52m.lean`: `nlbeta_stab_eta_ev_52u`

The theorems of `NlBetaNoisyStab_52m.lean` restated (names `…_ev_52u`) with the (V3) input in a satisfiable form: the integrability of
`envFₐ^k·min(C₀, Kₙf₀/σ₀²)` is asked for `k = 2, 4` and large `n` only (the 52m form, for every `k` and every `n`, is
false: `hω_52m_false_52u`), and `V3_52m` / `LocalM` replaced by their eventual versions (`V3ev_52u`,
`noisyRepB_localM_ev_52u`). Generated; proofs as in the
originals. No `sorry`, no `axiom`.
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

variable {q r : ℕ} {P : NlBetaFamily q r d} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)} {c C : ℝ}

variable (P) (D2ℓ) (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (b : ℕ → ℝ) (κ : ℝ)

/-- **`thm:lk-main`(c1)–(c3) at every `η ∈ H` for a general family under `ass:nlbeta`** (`prop:nlbeta`(b), stability
part): for the noisy model `(noisyCov …).toModel A` of ANY `NlBetaFamily` satisfying `NlBetaAss_52m`, on a design in
a bounded set, `Γₙ(η) − Γₙ(η₀) → 0`, `Zₙ(η) − Zₙ(η₀) → 0` under `P₀` and under `P_{ϑ₀,η}`, and the laws at `(ϑ₀,η)` and
`(ϑ₀,η₀)` are mutually contiguous. Inputs beyond the package: the norming rates `Δₙ → 0`, `Δₙ_βLₙ → 0`
(`prop:nlbeta`(a)), a band `bₙ → 0` with `T|Δₙ_β| ≤ bₙ` eventually, `κ > 0`, and the (V3) envelope integrals of the
representation (integrability, `Δ²∫m²Π ≤ C`, `Δ⁴∫m⁴Π → 0`). -/
theorem nlbeta_stab_eta_ev_52u (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D)
    (hb0 : ∀ n, 0 ≤ b n) (hκ : 0 < κ)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    (hbΔ : ∀ T : ℝ, ∀ᶠ n in atTop, T * |Δ n (Fin.castSucc P.iβ)| ≤ b n) (hbt : Tendsto b atTop (𝓝 0))
    (hint2 : ∀ᶠ n in atTop, ∀ a, Integrable (fun x =>
      (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L b σ0sq κ n a x) ^ 2 *
      chrW ((P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).φ n) x)
      ((P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).ν n))
    (hint4 : ∀ᶠ n in atTop, ∀ a, Integrable (fun x =>
      (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L b σ0sq κ n a x) ^ 4 *
      chrW ((P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).φ n) x)
      ((P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).ν n))
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, ∫ x,
      (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L b σ0sq κ n a x) ^ 2 *
      chrW ((P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).φ n) x
        ∂(P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).ν n ≤ C')
    (hL4 : ∀ a, Tendsto (fun n => ∫ x,
      (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L b σ0sq κ n a x) ^ 4 *
      chrW ((P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).φ n) x
        ∂(P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ 1).ν n)
      atTop (𝓝 0))
    {η : P2Vec r} (hη : η ∈ H) :
    let M := (P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 := by
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hN2 := h.quNearF2log_52m
  obtain ⟨Cη, hND⟩ := h.nuisDecayScore_52m
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 h.isOpen' P.ϑ0 h.ϑ0_mem_52m
  set Cs := max (CsN R (C + Real.log 2) BH) 1 with hCsdef
  have hloc := P.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ Cs hN hN2
    hwm hb0 hκ le_rfl hρ hΘρ hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hreg := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ b κ Cs hwm
    hint2 hint4
  exact P.noisy_stab_eta_rates L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq) (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
    (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L b σ0sq κ n a z))
    A hd hD hxD (P.noisyDrB_zero_52m L K xd Δ hΔ σ0sq hσ) hloc hreg hΔ0 hβL (hND η hη)


end NlBetaFamily

end MLEJets.NlBeta
