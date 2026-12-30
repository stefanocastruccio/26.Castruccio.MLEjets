import MLEJets.Bridge.P2CNuisTailH_52j
import MLEJets.Bridge.P2CNuisD3HAff_52c

/-!
# `thm:part2`(c), joint ML over a compact convex nuisance set, `d ≤ 3`: (ChH) discharged

`affFamilyK_nlbeta_c_jointH_lip_52c` with its input (ChH) proved (`affModelK_ChH_52j`). Remaining named
inputs: (FarH) (`cor:far`(c) on `{|β−β₀| ≥ 2/L} × H`) and (LipH) (the stochastic Lipschitz bound of the nuisance
remainder, `lem:lk-sup` on `∇V`). Added (paper) assumptions: `H` convex (as in the paper, supp l.538), `a` `C¹` on an
open set containing `H` (the paper's nuisance bounds on `H' ⊃ H`), prop:nlorders designs with injective locations.

* **`affFamilyK_nlbeta_c_jointH_ChH_52j`** (`P₀`), **`affFamilyK_nlbeta_c_jointH_ChH_eta_52j`** (every `P_η`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), joint ML over `Θr × H`, `H` compact convex, `d ≤ 3`, (ChH) proved**: existence of a
stage-statistic joint maximiser, and every joint maximiser is efficient under `P₀`, from (FarH) and (LipH). -/
theorem affFamilyK_nlbeta_c_jointH_ChH_52j (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (hx : ∀ n, Function.Injective (xd n))
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) (hΘc : IsCompact Θr) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    -- (FarH)
    P2FarBound M (P2far M 1 L 2 U H) →
    -- (LipH): the stochastic Lipschitz bound of the nuisance remainder
    (∀ (T : ℝ) (ε : ENNReal), 0 < ε → ∃ Mc : ℝ, ∀ᶠ n in atTop,
      LK.Pb C.toExper C.toExper.η₀ n {y | ∃ p ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
        ∃ p' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
          Mc * dist p p' < |LK.nuisRem C.toExper n p.1 p.2 y - LK.nuisRem C.toExper n p'.1 p'.2 y|} ≤ ε) →
    (∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 := by
  intro M C U hfar hlip
  have haH : ContinuousOn a H := fun η hη => (hDa η (hHO hη)).continuousAt.continuousWithinAt
  exact affFamilyK_nlbeta_c_jointH_lip_52c a ha hdm hmβ Wq τ0 η0 hd3 hd s hs L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill
    hcK' hKn w Cn hw hCn hCh Θr hΘc hslo hΘr hΘ0 hHc hη0 haH hfar hlip
    (fun {_} hc {_} hε => affModelK_ChH_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK
      hfill w Cn Θr hslo hΘr hHc hHcv hη0 hO hHO hDa hDac hc hε)

set_option maxHeartbeats 4000000 in
/-- **`affFamilyK_nlbeta_c_jointH_ChH_52j` under every `P_{ϑ₀,η}`** (stage-statistic maximisers, as
`affFamilyK_nlbeta_c_jointH_lip_eta_52c`). -/
theorem affFamilyK_nlbeta_c_jointH_ChH_eta_52j (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (hx : ∀ n, Function.Injective (xd n))
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) (hΘc : IsCompact Θr) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    P2FarBound M (P2far M 1 L 2 U H) →
    (∀ (T : ℝ) (ε : ENNReal), 0 < ε → ∃ Mc : ℝ, ∀ᶠ n in atTop,
      LK.Pb C.toExper C.toExper.η₀ n {y | ∃ p ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
        ∃ p' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
          Mc * dist p p' < |LK.nuisRem C.toExper n p.1 p.2 y - LK.nuisRem C.toExper n p'.1 p'.2 y|} ≤ ε) →
    (∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U H uh eh →
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh → ∀ η, M.Expand uh η := by
  intro M C U hfar hlip
  have haH : ContinuousOn a H := fun η hη => (hDa η (hHO hη)).continuousAt.continuousWithinAt
  exact affFamilyK_nlbeta_c_jointH_lip_eta_52c a ha hdm hmβ Wq τ0 η0 hd3 hd s hs L K xd σ0sq hσ hL hD hDi hxD A0 hK
    hfill hcK' hKn w Cn hw hCn hCh Θr hΘc hslo hΘr hΘ0 hHc hη0 haH hfar hlip
    (fun {_} hc {_} hε => affModelK_ChH_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK
      hfill w Cn Θr hslo hΘr hHc hHcv hη0 hO hHO hDa hDac hc hε)

end MLEJets.NlBetaW
