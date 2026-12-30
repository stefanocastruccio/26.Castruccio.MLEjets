import MLEJets.W.NlBetaAffModelK
import MLEJets.Bridge.LRc.Data
import MLEJets.Bridge.LRc.NlBetaMaternAff
import MLEJets.Bridge.LRc.W_NlBetaAffEnvKNat
import MLEJets.Bridge.LRc.W_NlBetaAffHypH

/-! Generated (version 51m): the theorems of `W/NlBetaAffModelK.lean` used by
`thm:part2`(c) (a)(iii)+(b) (`affFamilyK_nlbeta_b`), restated on locally regular designs (`ass:nlregular`, bundled as
`NlRegData`; Construction 4 via `constr4_mixed_concrete`); names `…_LR51`. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`HypNlBetaLocal` on `{η₀}` for `affModelK s`** (`prop:nlbeta`(b)): inputs are the design conditions only. -/
theorem affFamilyK_hypNlBetaLocal_nat_LR51 (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) (hLR : MLEJets.Part1Lower.NlRegData (2 * β0) K xd)
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) {η0} :=
  nlbeta_hypNlBetaLocal_linkFamily_rep_LR51 a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hxD hx
    (affAtomsNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn) hK hLR hcK hKn _ _ _
    (affRepK_localM_nat_LR51 a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hxD hx
      (affAtomsNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn) hK hLR) {η0}
    (affFamily_hH_nat_LR51 a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hxD hx A0 hK hLR w Cn hw hCn) Ds hCm hmenv

end MLEJets.NlBetaW
end
