import MLEJets.W.NlBetaAffHypH
import MLEJets.Bridge.K2r.W_NlBetaAffLan

/-! Generated (version 51m): the theorems of `W/NlBetaAffHypH.lean` used by
`thm:part2`(c), restated (names `…_K2r`) with two sets, `D` (bounded, holds the locations) and `D₂` (nonempty interior,
carries the fill-distance condition), and WITHOUT distinct locations: the injectivity hypothesis is replaced by
`(hx : True)` (it was only used for the whitening of the separated LPR sub-design in `constr2_mixed_concrete(_pow)`,
whose injectivity follows from the separation). Proofs as in the originals. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The non-local input `hH` on `H = {η₀}`** for the atoms `affAtomsNat` (spectral bounds at `(0,η₀)`, (N) on
`[η₀,η₀]`, (B) at `η₀`), from the design conditions only. -/
theorem affFamily_hH_nat_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) :
    ∀ η ∈ ({η0} : Set (P2Vec r)),
      (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop,
        c1 ≤ (affAtomsNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).specLo n 0 η ∧
        (affAtomsNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ η0 η,
        (affAtomsNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).nuis1 n 0 η') ∧
      (affAtomsNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).baseB η := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hLoc := affL2Rep_localM_nat_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  have hReg := affL2Rep_regL4 a ha hdm hmβ Wq τ0 η0 L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ
    hD hxD (εb := (2 * β0 - d) / 16) (by linarith) le_rfl
  exact P2Atoms.hH_base A0 _ (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ)
    (affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ) hLoc hReg w Cn hw hCn
    (hK.eventually_gt_atTop 0)

end MLEJets.NlBetaW
end
