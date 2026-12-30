import MLEJets.Bridge.RemlAffKContrRem_53j

/-!
# `cor:reml` clause F, joint over `H` / fixed at `η*`: the envelope constant only required to be large (53j)

`affK_reml_jointH_pt_paper_s_53j`, `affK_reml_law_jointH_pt_paper_s_53j`, `affK_reml_star_pt_paper_s_53j`,
`affK_reml_law_star_pt_paper_s_53j`: the statements of `RemlAffKContrRem_53j` with `∃ s₀, ∀ s ≥ s₀` (the device of
`affK_reml_fix0_paper_s_53f`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.MeanE
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **`affK_reml_jointH_pt_53j` without the envelope constant** (joint over `H`, expansion): the envelope constant `s` of the
representation (a Lean device, not in the paper) is only required to be large, as in `affK_reml_fix0_paper_s_53f`. -/
theorem affK_reml_jointH_pt_paper_s_53j (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ {Dm : MeanData K (2 + 1) (P2Vec r) r₀},
      Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk →
        let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
        let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
        let U : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | rawV Δ σ0sq L n u ∈ Θr}
        let Unear : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
          P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n}
        CovNuisMatPt (contrCov Dm.C Dm.A Dm.A_inj) H →
        ∀ ξ : Fin r₀ → ℝ,
          ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
            Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
          ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
            MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U H S →
            ConvP (fun n => Dm.meanExt.Pξ n ξ)
              (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
                Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖)  := by
  refine ⟨max 0 (max (max |tlo| |thi| + 4 + 6)
    ((σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq)), le_max_left _ _,
    fun s hs' Dm hDm => ?_⟩
  have hs : 0 ≤ s := (le_max_left _ _).trans hs'
  have hsτ : max |tlo| |thi| + 4 + 6 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs'
  have hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1 := by
    have : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s :=
      (le_max_of_le_right (le_max_right _ _)).trans hs'
    linarith
  exact affK_reml_jointH_pt_53j a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw hCn hCh hd3 Θr hblo hbhi hbW hslo hΘr hΘ0 hsτ hsσ hHc hHcv hη0 hO hHO hDa hDac X hX Ac hspan hk hDm

set_option maxHeartbeats 4000000 in
/-- **`affK_reml_law_jointH_pt_53j` without the envelope constant** (joint over `H`, limit law): the envelope constant `s` of the
representation (a Lean device, not in the paper) is only required to be large, as in `affK_reml_fix0_paper_s_53f`. -/
theorem affK_reml_law_jointH_pt_paper_s_53j (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ {Dm : MeanData K (2 + 1) (P2Vec r) r₀},
      Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk →
        let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
        let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
        let U : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | rawV Δ σ0sq L n u ∈ Θr}
        let Unear : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
          P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n}
        CovNuisMatPt (contrCov Dm.C Dm.A Dm.A_inj) H →
        ∀ ξ : Fin r₀ → ℝ,
          ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
            Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
          ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
            MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U H S →
            (∀ n, Measurable fun ω => (S n ω).1) →
            ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ), StrictMono φ →
              Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
              TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
                (fun k => Dm.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹)  := by
  refine ⟨max 0 (max (max |tlo| |thi| + 4 + 6)
    ((σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq)), le_max_left _ _,
    fun s hs' Dm hDm => ?_⟩
  have hs : 0 ≤ s := (le_max_left _ _).trans hs'
  have hsτ : max |tlo| |thi| + 4 + 6 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs'
  have hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1 := by
    have : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s :=
      (le_max_of_le_right (le_max_right _ _)).trans hs'
    linarith
  exact affK_reml_law_jointH_pt_53j a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw hCn hCh hd3 Θr hblo hbhi hbW hslo hΘr hΘ0 hsτ hsσ hHc hHcv hη0 hO hHO hDa hDac X hX Ac hspan hk hDm

set_option maxHeartbeats 4000000 in
/-- **`affK_reml_star_pt_53j` without the envelope constant** (fixed at `η* ∈ H`, expansion): the envelope constant `s` of the
representation (a Lean device, not in the paper) is only required to be large, as in `affK_reml_fix0_paper_s_53f`. -/
theorem affK_reml_star_pt_paper_s_53j (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H) {ηs : P2Vec r} (hηs : ηs ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ {Dm : MeanData K (2 + 1) (P2Vec r) r₀},
      Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk →
        let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
        let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
        let U : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | rawV Δ σ0sq L n u ∈ Θr}
        let Unear : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
          P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n}
        CovNuisMatPt (contrCov Dm.C Dm.A Dm.A_inj) {ηs} →
        ∀ ξ : Fin r₀ → ℝ,
          ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
            Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
          ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
            MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U {ηs} S →
            ConvP (fun n => Dm.meanExt.Pξ n ξ)
              (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
                Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖)  := by
  refine ⟨max 0 (max (max |tlo| |thi| + 4 + 6)
    ((σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq)), le_max_left _ _,
    fun s hs' Dm hDm => ?_⟩
  have hs : 0 ≤ s := (le_max_left _ _).trans hs'
  have hsτ : max |tlo| |thi| + 4 + 6 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs'
  have hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1 := by
    have : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s :=
      (le_max_of_le_right (le_max_right _ _)).trans hs'
    linarith
  exact affK_reml_star_pt_53j a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw hCn hCh hd3 Θr hblo hbhi hbW hslo hΘr hΘ0 hsτ hsσ hHc hHcv hη0 hηs hO hHO hDa hDac X hX Ac hspan hk hDm

set_option maxHeartbeats 4000000 in
/-- **`affK_reml_law_star_pt_53j` without the envelope constant** (fixed at `η* ∈ H`, limit law): the envelope constant `s` of the
representation (a Lean device, not in the paper) is only required to be large, as in `affK_reml_fix0_paper_s_53f`. -/
theorem affK_reml_law_star_pt_paper_s_53j (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hHcv : Convex ℝ H) (hη0 : η0 ∈ H) {ηs : P2Vec r} (hηs : ηs ∈ H)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hHO : H ⊆ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ {Dm : MeanData K (2 + 1) (P2Vec r) r₀},
      Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk →
        let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
        let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
        let U : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | rawV Δ σ0sq L n u ∈ Θr}
        let Unear : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
          P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n}
        CovNuisMatPt (contrCov Dm.C Dm.A Dm.A_inj) {ηs} →
        ∀ ξ : Fin r₀ → ℝ,
          ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
            Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
          ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
            MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U {ηs} S →
            (∀ n, Measurable fun ω => (S n ω).1) →
            ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ), StrictMono φ →
              Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
              TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
                (fun k => Dm.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹)  := by
  refine ⟨max 0 (max (max |tlo| |thi| + 4 + 6)
    ((σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq)), le_max_left _ _,
    fun s hs' Dm hDm => ?_⟩
  have hs : 0 ≤ s := (le_max_left _ _).trans hs'
  have hsτ : max |tlo| |thi| + 4 + 6 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs'
  have hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1 := by
    have : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s :=
      (le_max_of_le_right (le_max_right _ _)).trans hs'
    linarith
  exact affK_reml_law_star_pt_53j a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw hCn hCh hd3 Θr hblo hbhi hbW hslo hΘr hΘ0 hsτ hsσ hHc hHcv hη0 hηs hO hHO hDa hDac X hX Ac hspan hk hDm

end MLEJets.NlBetaW
