import MLEJets.Bridge.P2CNuisEquiH_52j
import MLEJets.Bridge.ContrNuisRem51y

/-!
# `thm:part2`(c), joint ML over a compact convex nuisance set, `d ≤ 3`: (LipH) reduced to a deterministic
equicontinuity of `𝒦ₙ`

Step 3 of the proof of `thm:lk-main`(d) (`supp/tool_lik.tex` l.317–320): the paper bounds the gradient of the
nuisance remainder (lem:lk-sup on `∇𝒱` and a deterministic bound on `∇𝒦`); the finite-net argument only needs
asymptotic equicontinuity (`contrNuisRem_of_pt_equi`), which splits into the chaos field `𝒱ₙ` (proved here,
`affModelK_chaosEqui_52j`) and the deterministic Kullback–Leibler part `𝒦ₙ` (`covNuisRemEqui_of_chaos_kl`).

* **`affModelK_d3H_KEqui_52j`**: (d3H) on `H` from the uniform equicontinuity (KEquiH) of `𝒦ₙ` on `{‖u‖ ≤ T} × H`;
* **`affFamilyK_nlbeta_c_jointH_FarK_52j`**: joint ML over `Θr × H` efficient under `P₀`, named inputs (FarH) and
  the deterministic (KEquiH) only; **`affFamilyK_nlbeta_c_jointH_FarK_eta_52j`** under every `P_η`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge.R52j
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix
open scoped ENNReal

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 8000000 in
/-- **(d3H) for the (c) model over a compact convex `H`, `d ≤ 3`, from the deterministic equicontinuity of `𝒦ₙ`**
(the chaos part is `affModelK_chaosEqui_52j`; pointwise convergence `affModelK_nuisRem_pt_52c`). -/
theorem affModelK_d3H_KEqui_52j (hd3 : d ≤ 3) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D) (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K)
    (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    (hKequi : ∀ (T t : ℝ), 0 < t → ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
      ∀ z' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H, dist z z' < δ →
        |(affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).klM n z.1 z.2 -
          (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).klM n z'.1 z'.2| < t) :
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    AsymptoticStats.UnifQuadApproxOn (LK.Pb C.toExper C.toExper.η₀)
      (fun n u η y => C.toExper.L n u η y - C.toExper.L n 0 η y) (fun n => C.toExper.Z n C.toExper.η₀)
      (fun n => C.toExper.Γ n C.toExper.η₀) H := by
  intro C
  have hX : IsCovExper C.toExper C := CovData.isCovExper_toExper _
  refine LK.unifQuadApproxOn_of_base_nuisRem C.toExper ?_ ?_
  · exact affModelK_hd3_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD trivial A0 hK hfill w Cn
  · refine contrNuisRem_of_pt_equi hHc (fun u η _ ε hε => affModelK_nuisRem_pt_52c a ha hdm hmβ Wq τ0 η0
      hd3 s hs hd L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill w Cn u η ε hε) ?_
    intro T t ε ht hε
    exact covNuisRemEqui_of_chaos_kl hX (H := H) hη0 subset_rfl
      (fun T' t' ε' ht' hε' => affModelK_chaosEqui_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD
        hx A0 hK hfill w Cn hHc hHcv hη0 hO hHO hDa hDac T' t' ε' ht' hε') hKequi T t ε ht hε

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), joint ML over `Θr × H`, `H` compact convex, `d ≤ 3`: (ChH) proved and (LipH) reduced to the
deterministic (KEquiH)**: existence of a stage-statistic joint maximiser and efficiency of every joint maximiser
under `P₀`. Named inputs: (FarH), (KEquiH). -/
theorem affFamilyK_nlbeta_c_jointH_FarK_52j (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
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
    -- (KEquiH): uniform equicontinuity of the Kullback–Leibler part on `{‖u‖ ≤ T} × H` (deterministic)
    (∀ (T t : ℝ), 0 < t → ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
      ∀ z' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H, dist z z' < δ →
        |C.klM n z.1 z.2 - C.klM n z'.1 z'.2| < t) →
    (∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 := by
  intro M C U hfar hKe
  have haH : ContinuousOn a H := fun η hη => (hDa η (hHO hη)).continuousAt.continuousWithinAt
  exact affFamilyK_nlbeta_c_jointH_d3_52c a ha hdm hmβ Wq τ0 η0 hd3 hd s hs L K xd σ0sq hσ hL hD hDi hxD A0 hK hfill
    hcK' hKn w Cn hw hCn hCh Θr hΘc hslo hΘr hΘ0 hHc hη0 haH hfar
    (affModelK_d3H_KEqui_52j a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
      hHc hHcv hη0 hO hHO hDa hDac hKe)
    (fun {_} hc {_} hε => affModelK_ChH_52j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK
      hfill w Cn Θr hslo hΘr hHc hHcv hη0 hO hHO hDa hDac hc hε)

set_option maxHeartbeats 4000000 in
/-- **`affFamilyK_nlbeta_c_jointH_FarK_52j` under EVERY `P_{ϑ₀,η}`** (stage-statistic maximisers; transfer by
`(c3)`, `(c2)` as `affFamilyK_nlbeta_c_jointH_lip_eta_52c`). Named inputs: (FarH), (KEquiH). -/
theorem affFamilyK_nlbeta_c_jointH_FarK_eta_52j (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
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
    -- (KEquiH): uniform equicontinuity of the Kullback–Leibler part on `{‖u‖ ≤ T} × H` (deterministic)
    (∀ (T t : ℝ), 0 < t → ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H,
      ∀ z' ∈ Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ×ˢ H, dist z z' < δ →
        |C.klM n z.1 z.2 - C.klM n z'.1 z'.2| < t) →
    (∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U H uh eh →
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh → ∀ η, M.Expand uh η := by
  intro M C U hfar hKe
  obtain ⟨hex, hexp⟩ := affFamilyK_nlbeta_c_jointH_FarK_52j a ha hdm hmβ Wq τ0 η0 hd3 hd s hs L K xd σ0sq hσ hL hD
    hDi hxD hx A0 hK hfill hcK' hKn w Cn hw hCn hCh Θr hΘc hslo hΘr hΘ0 hHc hHcv hη0 hO hHO hDa hDac hfar hKe
  refine ⟨hex, fun uh eh hmax hst η => ?_⟩
  have hT0 := hexp uh eh hmax
  obtain ⟨hinfo, -, -, -⟩ := affFamilyK_nlbeta_b_nlorders_paper_51m a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ
    hL hD hDi hxD A0 hK hfill hcK' hKn w Cn hw hCn
  obtain ⟨-, -, hcon, -, hZ⟩ := affModelK_c_eta_51p a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi
    hxD A0 hK hfill w Cn η
  obtain ⟨-, c, C', hc, hev⟩ := hinfo
  exact (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.expand_transfer_stat _ hcon.2 hZ (K := c⁻¹)
    (hev.mono fun n hn v => P2_inv_bound hc hn.2.2 v) hst hT0

end MLEJets.NlBetaW
