import MLEJets.W.NlBetaAffBoxK
import MLEJets.Bridge.K2r.NlBetaMaternAff
import MLEJets.Bridge.K2r.W_NlBetaAffBaseK

/-! Generated (version 51m): the theorems of `W/NlBetaAffBoxK.lean` used by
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
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The natural norming of the affine-link family tends to zero in every coordinate.** -/
theorem affNat_natΔ_tendsto_zero_K2r (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ)))) :
    ∀ b, Tendsto (fun n => (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b) atTop (𝓝 0) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  obtain ⟨-, hlog⟩ := linkNlBeta_natΔ_orders_K2r a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD
    hx A hK hfill
  have hnz := (P.natΔ_noise L K xd σ0sq hσ hd hD hxD A hK).2
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hNT : Tendsto (fun n => noiseFreq β0 (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hK)
  have hlogT : ∀ᶠ n in atTop, 1 ≤ Real.log (noiseFreq β0 (K n)) :=
    (Real.tendsto_log_atTop.comp hNT).eventually_ge_atTop 1
  have hΔj : ∀ j : Fin 2, Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc j)) atTop (𝓝 0) := by
    intro j
    refine squeeze_zero' (Eventually.of_forall fun n => (P.natΔ_pos L K xd σ0sq n _).le) ?_ (hlog j)
    filter_upwards [hlogT] with n hn
    have := P.natΔ_pos L K xd σ0sq n (Fin.castSucc j)
    nlinarith
  intro b
  match b with
  | 0 => exact hΔj 0
  | 1 => exact hΔj 1
  | 2 => exact hnz

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes, without `P2LkMain` and without `hΔ0`**
(`affFamilyK_nlbeta_c_box` with `affNat_natΔ_tendsto_zero`). Named: `htr` (`prop:nlkl`), (d3) `hd3` and the
far-region chaos bound `hfarC` on `P2near(2,U)` (`thm:lk-main`(d1)), `cor:far`(c) at `C₀ = 2` (`hfar`). -/
theorem affFamilyK_nlbeta_c_box'_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    {c C : ℝ} (hcpos : 0 < c)
    (htr : ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      c * ‖u‖ ^ 2 - C ≤ ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace)
    (hd3 : let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb C.toExper C.toExper.η₀)
        (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
        (fun n => C.toExper.Γ n C.toExper.η₀) {η0})
    (hfarC : let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
            (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n},
          T < ‖u‖ ∧ ∃ η ∈ ({η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
              (C.chaosMat n u η).trace)|} ≤ ε)
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 :=
  affFamilyK_nlbeta_c_box_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw
    hCn Ds hCm hmenv hB hB0 hB2
    (affNat_natΔ_tendsto_zero_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill) hcpos htr hd3
    hfarC hfar hb hdes

end MLEJets.NlBetaW
end
