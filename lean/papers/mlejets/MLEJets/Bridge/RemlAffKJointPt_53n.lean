import MLEJets.Bridge.RemlAffKContrPt_53n
import MLEJets.Bridge.RemlAffKContrRem_53j

/-!
# `cor:reml` clause F (REML/profile, unknown smoothness with noise, affine-link Matérn, `d ≤ 3`): joint over a
# compact convex `H` and fixed at `η* ∈ H`, unconditional (53n)

Paper: `supp/tool_lik.tex` l.317–322, l.342 (Step 3 of thm:lk-main(d) for the contrasts), l.357–361 (profile term).

* `R53n.CovNuisProbPt_53n`: the pointwise nuisance remainder in probability (`∀ u, ∀ η ∈ H₁, Rₙ(u,η) → 0` in
  `P₀`-probability); `R53n.covNuisProbPt_of_mat_53n`: it follows from the 53j matrix form `CovNuisMatPt`
  (Chebyshev, `covNuisRemPt_of_mat`), and `R53n.contrNuisRem_of_prob_equi_53n` replaces `CovNuisMatPt` by it in
  `contrNuisRem_of_mat_equi`.
* **`affK_covNuisProbPt_H_53n`**: `CovNuisProbPt_53n` of the contrasts on `H` (`affK_contrNuisPt_H_53n`).
* **`affK_contrNuisRem_H_53n`**: `ContrNuisRem` of the contrasts on every closed `H₁ ⊆ H`, no named input.
* **`affK_reml_jointH_53n`**, **`affK_reml_law_jointH_53n`** (joint over `H`), **`affK_reml_star_53n`**,
  **`affK_reml_law_star_53n`** (fixed at `η* ∈ H`): the REML/profile expansion and limit law, **no named input**
  (the 53j `_rem_53j` theorems with `ContrNuisRem` discharged).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R53n

open MeasureTheory Filter Topology Set GaussianLean.Skeleton.LK
open scoped ENNReal

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **Pointwise nuisance remainder in probability on `H₁`** (named form): for every `u`, every `η ∈ H₁` and every
`ε > 0`, `P₀(ε ≤ |Rₙ(u,η)|) → 0`. -/
def CovNuisProbPt_53n (C : CovData m q N) (H₁ : Set N) : Prop :=
  ∀ (u : Fin q → ℝ), ∀ η ∈ H₁, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => Pb C.toExper C.η₀ n {y | ε ≤ |nuisRem C.toExper n u η y|}) atTop (𝓝 0)

/-- The 53j matrix form implies the probability form (Chebyshev). -/
theorem covNuisProbPt_of_mat_53n (C : CovData m q N) {H₁ : Set N} (h : CovNuisMatPt C H₁) :
    CovNuisProbPt_53n C H₁ := fun u η hη ε hε =>
  covNuisRemPt_of_mat C.isCovExper_toExper u η (h u η hη).1 (h u η hη).2 ε hε

/-- **`ContrNuisRem` from the pointwise probability form and equicontinuity** (`contrNuisRem_of_mat_equi` with
`CovNuisMatPt` weakened to `CovNuisProbPt_53n`). -/
theorem contrNuisRem_of_prob_equi_53n (C : CovData m q N) {H H₁ : Set N} (hHc : IsCompact H) (hη0 : C.η₀ ∈ H)
    (hH₁H : H₁ ⊆ H) (hH₁c : IsClosed H₁) (hpt : CovNuisProbPt_53n C H₁) (hV : CovChaosEqui C H)
    (hK : CovKEqui C H) : ContrNuisRem C.toExper H₁ := by
  have hX := C.isCovExper_toExper
  refine contrNuisRem_of_pt_equi (hHc.of_isClosed_subset hH₁c hH₁H) (fun u η hη ε hε => hpt u η hη ε hε) ?_
  intro T t ε ht hε
  exact covNuisRemEqui_of_chaos_kl hX (by rw [hX.η₀_eq]; exact hη0) hH₁H hV hK T t ε ht hε

end MLEJets.Bridge.R53n

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.MeanE
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **The pointwise nuisance remainder of the contrasts on `H`, probability form** (`d ≤ 3`, `H` compact, `η₀ ∈ H`,
`a` continuous on `H`). -/
theorem affK_covNuisProbPt_H_53n (hd3 : d ≤ 3) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    (hsτ : max |tlo| |thi| + 4 + 6 ≤ s)
    (hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hη0 : η0 ∈ H) (haH : ContinuousOn a H)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    R53n.CovNuisProbPt_53n (contrCov Dm.C Dm.A Dm.A_inj) H :=
  affK_contrNuisPt_H_53n a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn Θr hslo
    hΘr hΘ0 hsτ hsσ hHc hη0 haH X hX Ac hspan hk hDm

set_option maxHeartbeats 4000000 in
/-- **`ContrNuisRem` of the contrasts on any closed `H₁ ⊆ H`, no named input** (`d ≤ 3`, `H` compact convex,
`η₀ ∈ H`, `a` `C¹` on an open `O ⊇ H`): `R53n.contrNuisRem_of_prob_equi_53n` with `affK_covNuisProbPt_H_53n` and the
53j equicontinuity of the contrast chaos field and of the contrast `𝒦`. -/
theorem affK_contrNuisRem_H_53n (hd3 : d ≤ 3) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    (hsτ : max |tlo| |thi| + 4 + 6 ≤ s)
    (hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    {H₁ : Set (P2Vec r)} (hH₁c : IsClosed H₁) (hH₁ : H₁ ⊆ H)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper H₁ := by
  have haH : ContinuousOn a H := fun η hη => (hDa η (hHO hη)).continuousAt.continuousWithinAt
  have hpt := affK_covNuisProbPt_H_53n a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    w Cn Θr hslo hΘr hΘ0 hsτ hsσ hHc hη0 haH X hX Ac hspan hk hDm
  subst hDm
  exact R53n.contrNuisRem_of_prob_equi_53n _ hHc hη0 hH₁ hH₁c (fun u η hη => hpt u η (hH₁ hη))
    (fun T t ε ht hε => affK_contr_chaosEqui_53j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0
      hK hfill w Cn hHc hHcv hη0 hO hHO hDa hDac Ac _ T t ε ht hε)
    (affK_contr_KEqui_53j a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hHc hHcv
      hη0 hO hHO hDa hDac Ac _)

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, joint over a compact convex `H`, expansion** (hypotheses of `affK_reml_jointH_rem_53j`;
no named input). -/
theorem affK_reml_jointH_53n (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch) (hd3 : d ≤ 3)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    (hsτ : max |tlo| |thi| + 4 + 6 ≤ s)
    (hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
    let U : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | rawV Δ σ0sq L n u ∈ Θr}
    let Unear : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
      P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n}
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U H S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  intro M Δ U Unear
  have hremH : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper H := by
    exact affK_contrNuisRem_H_53n a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
      Θr hslo hΘr hΘ0 hsτ hsσ hHc hHcv hη0 hO hHO hDa hDac hHc.isClosed subset_rfl X hX Ac hspan hk hDm
  exact affK_reml_jointH_rem_53j a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw hCn hCh hd3 Θr hblo hbhi hbW hslo hΘr hΘ0 hsτ hsσ hHc hHcv hη0 hO hHO hDa hDac X hX Ac hspan hk hDm hremH

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, joint over `H`, limit law** (no named input). -/
theorem affK_reml_law_jointH_53n (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch) (hd3 : d ≤ 3)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    (hsτ : max |tlo| |thi| + 4 + 6 ≤ s)
    (hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
    let U : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | rawV Δ σ0sq L n u ∈ Θr}
    let Unear : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
      P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n}
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U H S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹) := by
  intro M Δ U Unear
  have hremH : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper H := by
    exact affK_contrNuisRem_H_53n a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
      Θr hslo hΘr hΘ0 hsτ hsσ hHc hHcv hη0 hO hHO hDa hDac hHc.isClosed subset_rfl X hX Ac hspan hk hDm
  exact affK_reml_law_jointH_rem_53j a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw hCn hCh hd3 Θr hblo hbhi hbW hslo hΘr hΘ0 hsτ hsσ hHc hHcv hη0 hO hHO hDa hDac X hX Ac hspan hk hDm hremH

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, nuisance fixed at `η* ∈ H`, expansion** (hypotheses of `affK_reml_star_53j`; no named
input). -/
theorem affK_reml_star_53n (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch) (hd3 : d ≤ 3)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    (hsτ : max |tlo| |thi| + 4 + 6 ≤ s)
    (hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H) {ηs : P2Vec r} (hηs : ηs ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
    let U : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | rawV Δ σ0sq L n u ∈ Θr}
    let Unear : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
      P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n}
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U {ηs} S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  intro M Δ U Unear
  have hremS : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper {ηs} := by
    exact affK_contrNuisRem_H_53n a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
      Θr hslo hΘr hΘ0 hsτ hsσ hHc hHcv hη0 hO hHO hDa hDac isClosed_singleton (singleton_subset_iff.2 hηs) X hX Ac
      hspan hk hDm
  exact affK_reml_star_53j a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw hCn hCh hd3 Θr hblo hbhi hbW hslo hΘr hΘ0 hsτ hsσ hHc hHcv hη0 hηs hO hHO hDa hDac X hX Ac hspan hk hDm hremS

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, nuisance fixed at `η* ∈ H`, limit law** (no named input). -/
theorem affK_reml_law_star_53n (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch) (hd3 : d ≤ 3)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    (hsτ : max |tlo| |thi| + 4 + 6 ≤ s)
    (hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1)
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H) {ηs : P2Vec r} (hηs : ηs ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
    let U : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | rawV Δ σ0sq L n u ∈ Θr}
    let Unear : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
      P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n}
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U {ηs} S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹) := by
  intro M Δ U Unear
  have hremS : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper {ηs} := by
    exact affK_contrNuisRem_H_53n a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
      Θr hslo hΘr hΘ0 hsτ hsσ hHc hHcv hη0 hO hHO hDa hDac isClosed_singleton (singleton_subset_iff.2 hηs) X hX Ac
      hspan hk hDm
  exact affK_reml_law_star_53j a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw hCn hCh hd3 Θr hblo hbhi hbW hslo hΘr hΘ0 hsτ hsσ hHc hHcv hη0 hηs hO hHO hDa hDac X hX Ac hspan hk hDm hremS

end MLEJets.NlBetaW
