import MLEJets.Bridge.NlBetaNoisyCGEv_52u
import MLEJets.Bridge.NlBetaNoisyCPaper_52m

/-!
# repair of `NlBetaNoisyCPaper_52m.lean`: `nlbeta_c_eta0_paper_ev_52u`

The theorems of `NlBetaNoisyCPaper_52m.lean` restated (names `…_ev_52u`) with the (V3) input in a satisfiable form: the integrability of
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

/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, for a general family satisfying `ass:nlbeta` + `ass:F` (`NlBetaAss_52m`), ML over
`Θ × {η₀} × S`**: there is `C_{*,0}` such that for every envelope constant `C_* ≥ C_{*,0}`, every `κ > κ₀`
(`|log(s/σ₀²)| ≤ κ₀` on `S`), and the remaining inputs on the model `modelG_52m` (see the module doc), every
maximiser over the local image of `Θ × S` expands: `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`. -/
theorem nlbeta_c_eta0_paper_ev_52u {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ}
    {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    (∀ᶠ n in atTop, 0 < K n) →
    (∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) →
    Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0) → Tendsto L atTop atTop →
    ∀ {cE CE : ℝ}, 0 < cE →
    (∀ᶠ n in atTop, P2EigIn ((P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN
      Cn).Γn n P.η0) cE CE) →
    ∀ {Cnz : ℝ}, ((∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0)) →
    P.V3ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs →
    ∀ (Atr : ℕ → ℝ), (∀ᶠ n in atTop, 1 ≤ Atr n) → ∀ {Bb : ℝ},
    (∀ᶠ n in atTop, max (2 * 2 / L n) 0 * Real.log (1 + Atr n) ≤ Bb) →
    Tendsto (fun n => (K n : ℝ) * Atr n ^ ((d : ℝ) - (P.β0 + d / 2))) atTop (𝓝 0) →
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
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hN2 := h.quNearF2log_52m
  refine ⟨max (CsN R (C + Real.log 2) BH) 1, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hK hΔ0 hβL hLt cE CE hcE hEig Cnz hnoise hV3 Atr hA1 Bb hbA hKA
    Ds hKid hfar hd3 hfarC hb hdes
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  obtain ⟨θlo, θhi, hbox⟩ := h.box
  have hΘc : IsCompact Θ := by rw [hbox]; exact isCompact_Icc
  have hΘn : Θ ∈ 𝓝 P.ϑ0 := mem_interior_iff_mem_nhds.1 h.mem_int
  exact P.nlbeta_c_eta0_G_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn hwN hCn hd
    hD hxD hK hN hN2 hwm hCs (κ0 := κ0 + (κ - κ0) / 2) (by linarith) (by linarith) hΘc h.isOpen' h.sub h.ϑ0_mem_52m
    (fun n => (P.noisyRawSet_sub_52m L Δ σ0sq hσ (fun s hs => (hSκ s hs).trans (by linarith)) n))
    (fun T => P.noisyRawSet_balls_52m L Δ hΔ σ0sq hσ hΘn hS hΔ0 hβL T) hΔ0 hβL hLt hcE hEig hnoise hV3 Atr hA1
    hbA hKA Ds hKid hfar hd3 hfarC hb hdes


end NlBetaFamily

end MLEJets.NlBeta
