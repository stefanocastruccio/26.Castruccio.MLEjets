import MLEJets.Bridge.P2CFarHPaper_53a

/-!
# `thm:part2`(c): maximum likelihood jointly over `Θ × H × S`, no named input

Paper: `sections/part2.tex` l.36–40 (`thm:part2`(c)); `supp/part2.tex` l.536–539 (`p ∈ Θ × H × S`, `H` compact
convex, maximisation over `Θ × H₁ × S` with `H₁ = H`), proof of `prop:nlbeta`(c) l.594–629.

`affFamilyK_nlbeta_c_jointH_Far_52j` (resp. `_eta_52j`) with its only named input (FarH) discharged by
`affK_FarH_53a`. Setting: the affine-link Matérn example `affModelK` (`d ≤ 3`), prop:nlorders designs (bounded `D`
with nonempty interior, injective locations, fill distance `O(K^{-1/d})` on `D`, `Kₙ ≥ c n`), the paper's raw
`Θ × S` (compact `Θr` inside a raw box, a neighbourhood of the truth, `β₋ = β₀ − b₋` with `b₋ ≤ Wq.h`), `H` compact
convex with `η₀ ∈ H`, `a` `C¹` on an open `O ⊇ H` (the Matérn reading of the paper's nuisance bounds on `H' ⊃ H`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), joint maximum likelihood over `Θr × H` (and `S`), `H` compact convex, `d ≤ 3`, no named input**
(affine-link Matérn example, prop:nlorders designs, the paper's raw parameter set): there is a joint maximiser that is
a statistic of the stage data, and every joint maximiser `(ϑ̂, η̂)` is efficient under `P₀`:
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)` (`Expand ϑ̂ η₀`). -/
theorem thm_part2_c_jointH_paper_53a (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (hx : ∀ n, Function.Injective (xd n))
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) (hΘc : IsCompact Θr) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo)
    (hbhi : 0 ≤ bhi) (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    (∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 := by
  intro M U
  exact affFamilyK_nlbeta_c_jointH_Far_52j a ha hdm hmβ Wq τ0 η0 hd3 hd s hs L K xd σ0sq hσ hL hD hDi hxD hx A0 hK
    hfill hcK' hKn w Cn hw hCn hCh Θr hΘc hslo hΘr hΘ0 hHc hHcv hη0 hO hHO hDa hDac
    (affK_FarH_53a a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hDi A0 hK hfill w Cn hCh Θr hblo hbhi
      hbW hslo hΘr hΘ0 hHc hη0 fun η hη => (hDa η (hHO hη)).continuousAt.continuousWithinAt)

set_option maxHeartbeats 4000000 in
/-- **`thm_part2_c_jointH_paper_53a` under EVERY `P_{ϑ₀,η}`** ("whatever the value of the nuisance"): every joint
maximiser over `Θr × H` that is a statistic of the stage data satisfies `Expand ϑ̂ η` for every `η`. No named
input. -/
theorem thm_part2_c_jointH_eta_paper_53a (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (hx : ∀ n, Function.Injective (xd n))
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) (hΘc : IsCompact Θr) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo)
    (hbhi : 0 ≤ bhi) (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    (∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U H uh eh →
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh → ∀ η, M.Expand uh η := by
  intro M U
  exact affFamilyK_nlbeta_c_jointH_Far_eta_52j a ha hdm hmβ Wq τ0 η0 hd3 hd s hs L K xd σ0sq hσ hL hD hDi hxD hx A0
    hK hfill hcK' hKn w Cn hw hCn hCh Θr hΘc hslo hΘr hΘ0 hHc hHcv hη0 hO hHO hDa hDac
    (affK_FarH_53a a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hDi A0 hK hfill w Cn hCh Θr hblo hbhi
      hbW hslo hΘr hΘ0 hHc hη0 fun η hη => (hDa η (hHO hη)).continuousAt.continuousWithinAt)

end MLEJets.NlBetaW
