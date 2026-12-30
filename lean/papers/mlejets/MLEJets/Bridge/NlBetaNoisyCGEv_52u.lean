import MLEJets.Bridge.NlBetaNoisyV3ev_52u
import MLEJets.Bridge.NlBetaNoisyCG_52m

/-!
# repair of `NlBetaNoisyCG_52m.lean`: `nlbeta_c_eta0_G_ev_52u`

The theorems of `NlBetaNoisyCG_52m.lean` restated (names `…_ev_52u`) with the (V3) input in a satisfiable form: the integrability of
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
  (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (κ Cs : ℝ)

/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, for a general `NlBetaFamily` on its concrete model** (see the module doc). -/
theorem nlbeta_c_eta0_G_ev_52u (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ) (hwN : ∀ t, 0 ≤ wN t) (hCn : 0 ≤ Cn)
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hK : ∀ᶠ n in atTop, 0 < K n)
    {Θ Θ' : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {R CF BH : ℝ}
    (hN : P.QuNearF Θ' H w R CF BH) (hN2 : P.QuNearF2 Θ' H w CF D2ℓ) (hwm : ∀ j, Measurable (w j))
    (hCs : max (CsN R CF BH) 1 ≤ Cs) {κ0 : ℝ}
    (hκ0 : 0 < κ0) (hκ : κ0 < κ) (hΘ : IsCompact Θ) (hΘ' : IsOpen Θ') (hsub : Θ ⊆ Θ')
    (h0' : P.ϑ0 ∈ Θ') {U : ℕ → Set (P2Vec (q + 1))}
    (hUsub : ∀ n, U n ⊆ P.noisyRawU_52m L Δ σ0sq κ0 Θ n)
    (hUb : ∀ T, ∀ᶠ n in atTop, closedBall (0 : P2Vec (q + 1)) T ⊆ U n)
    -- `prop:nlbeta`(a): norming rates, eigenvalues of `Γₙ`, noise clause, (V3)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (hLt : Tendsto L atTop atTop)
    {c C : ℝ} (hc : 0 < c)
    (hEig : ∀ᶠ n in atTop, P2EigIn ((P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).Γn n P.η0) c C)
    {Cnz : ℝ} (hnoise : (∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    (hV3 : P.V3ev_52u D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs)
    -- the truncation level of (F1)
    (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n) {Bb : ℝ}
    (hbA : ∀ᶠ n in atTop, max (2 * 2 / L n) 0 * Real.log (1 + Atr n) ≤ Bb)
    (hKA : Tendsto (fun n => (K n : ℝ) * Atr n ^ ((d : ℝ) - (P.β0 + d / 2))) atTop (𝓝 0))
    (Ds : P2Design (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn))
    -- (K) near the truth, `cor:far`(c), (d3) and the chaos bound
    (hKid : Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
      (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).HypK
        (P2near (P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
          U))
    (hfar : P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L U {P.η0})
    (hd3 :
      let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          ((P.atomsG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
            (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
      UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
        (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω) (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀)
        (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) {P.η0})
    (hfarC :
      let hc := (P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel
          ((P.atomsG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn).withL2Local
            (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
      let M := P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
      ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin (q + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near M (Fin.castSucc P.iβ) L 2 U n},
          T < ‖u‖ ∧ ∃ η ∈ ({P.η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
              (hc.cov.chaosMat n u η).trace)|} ≤ ε)
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    let M := P.modelG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L U {P.η0} uh eh → M.Expand uh P.η0 := by
  intro M
  obtain ⟨hint2, hint4, hL2, hL4⟩ := hV3
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L Δ hLt hβL
  obtain ⟨ρ', hρ', hΘρ'⟩ := Metric.isOpen_iff.1 hΘ' P.ϑ0 h0'
  set Rg := P.repG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs
  have hLoc : Rg.LocalM :=
    P.noisyRepB_localM_ev_52u D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 hwm
      (fun n => le_max_right _ _) (hκ0.trans hκ) hCs hρ' hΘρ' hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hReg : Rg.RegL4 :=
    P.noisyRepB_regL4_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs hwm
      hint2 hint4
  have hW := P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq) (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
    (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a z))
  have hH := P2Atoms.hH_base A0 (fun n u η => (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) η) Rg hW
    hLoc hReg wN Cn hwN hCn hK
  have hloc : Ds.HypNlBetaLocal (fun n => (K n : ℝ)) {P.η0} :=
    P.nlbeta_hypNlBetaLocal_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs
      (P.atomsG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) hd hD hxD hLoc (fun n => (K n : ℝ)) hc hEig
      hnoise {P.η0} hH Ds
  have hM0 : ∀ n a x, 0 ≤ Rg.M n a x := fun n a x =>
    mul_nonneg (le_trans zero_le_one ((le_max_right _ _).trans hCs))
      (mul_nonneg (hΔ n a).le (P.noisyEnvB_nonneg_52m w L σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ hN.w0
        (fun n => le_max_right _ _) n a x))
  refine P.nlbeta_c_eta0_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (P.atomsG_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 wN Cn) κ0 κ Cs
    hN hN2 hCs hκ0 hκ hΘ hΘ' hsub h0' hUsub hUb hΔ0 hβL (hLt.eventually_gt_atTop 0) (fun n => (K n : ℝ)) Ds hloc
    (fun hb' hdes' => ⟨?_, ?_, hKid hb' hdes'⟩) hfar hd3 hfarC hb hdes
  · obtain ⟨c1, C1, hc1, hev⟩ := P.nlbeta_hypF1_near_52m D2ℓ w L K xd Δ hΔ σ0sq hσ κ Cs A0 hd hN (2 * 2)
      (hκ0.trans hκ).le Atr hA1 hbA hKA hbt hK
    exact ⟨c1, C1, hc1, hev.mono fun n hn u hu η hη => by
      rw [Set.mem_singleton_iff.1 hη]; exact hn u hu P.η0 hN.η0mem⟩
  · refine Eventually.of_forall fun n u hu η hη => ?_
    rw [Set.mem_singleton_iff.1 hη]
    exact ⟨P2Atoms.l2Nuis_at_base (A0.withL2Spec Rg) Rg wN Cn hwN hCn hM0 n u,
      P2Atoms.l2Nuis2_at_base (A0.withL2Spec Rg) Rg wN Cn hwN hCn n u⟩


end NlBetaFamily

end MLEJets.NlBeta
