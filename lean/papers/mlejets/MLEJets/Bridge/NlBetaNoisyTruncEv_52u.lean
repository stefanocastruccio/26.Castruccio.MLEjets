import MLEJets.Bridge.NlBetaNoisyCPaperEv_52u
import MLEJets.Bridge.NlBetaNoisyTrunc_52m

/-!
# repair of `NlBetaNoisyTrunc_52m.lean`: `nlbeta_c_eta0_paper_nat_ev_52u`

The theorems of `NlBetaNoisyTrunc_52m.lean` restated (names `…_ev_52u`) with the (V3) input in a satisfiable form: the integrability of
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
open GaussianLean.L2Compression ProbabilityTheory
open AsymptoticStats (UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal Matrix
open Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family under `NlBetaAss_52m`, at the paper's centring `Lₙ = log N_n`**:
as `nlbeta_c_eta0_paper_ev_52u`, with the truncation level of (F1) discharged (`trunc_natural_52m`) and (V3) in the
frequency-domain form (`V3ev_of_orders_52u`): for every `C₀ ≥ 0`, `Δ²∫m²min(C₀,K_nf₀/σ₀²) ≤ C`,
`Δ⁴∫m⁴min(C₀,K_nf₀/σ₀²) → 0` (the orders of `prop:nlbeta`(a), l.604–608). -/
theorem nlbeta_c_eta0_paper_nat_ev_52u {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    (∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) →
    Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0) →
    ∀ {cE CE : ℝ}, 0 < cE →
    (∀ᶠ n in atTop, P2EigIn ((P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN
      Cn).Γn n P.η0) cE CE) →
    ∀ {Cnz : ℝ}, ((∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0)) →
    (∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ᶠ n in atTop, ∀ a, Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) ∧ Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') ∧
      (∀ a, Tendsto (fun n => Δ n a ^ 4 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0))) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn)),
    (Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
      (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).HypK
        (P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn)
          (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S))) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L Δ σ0sq Θ S) {P.η0} →
    (let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
            (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
              (fun n => max (2 * 2 / L n) 0) κ Cs) d)
     UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
        (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω) (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀)
        (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) {P.η0}) →
    (let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
            (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
              (fun n => max (2 * 2 / L n) 0) κ Cs) d)
     let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
     ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near M (Fin.castSucc P.iβ) L 2 (P.noisyRawSet_52m L Δ σ0sq Θ S) n},
          T < ‖u‖ ∧ ∃ η ∈ ({P.η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
              (hc.cov.chaosMat n u η).trace)|} ≤ ε) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L Δ σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_ev_52u D2ℓ L K xd Δ hΔ σ0sq hσ h hS hSκ
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hΔ0 hβL cE CE hcE hEig Cnz hnoise hω Ds hKid hfar hd3 hfarC hb hdes
  obtain ⟨hLt, hA1, hbA, hKA⟩ := trunc_natural_52m P.dim_lt hLn hK
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hV3 := P.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs hD hxD hwm
    (fun j ω => wP_nonneg _ ω) hω hnoise
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD (hK.eventually_gt_atTop 0) hΔ0 hβL hLt hcE hEig hnoise hV3
    (fun n => (K n : ℝ) ^ (2 / (P.β0 - d / 2))) hA1 hbA hKA Ds hKid hfar hd3 hfarC hb hdes


end NlBetaFamily

end MLEJets.NlBeta
