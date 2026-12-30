import MLEJets.Bridge.P2CRawChain_51m
import MLEJets.Bridge.K2r.NlBetaMaternAff
import MLEJets.Bridge.K2r.W_NlBetaAffBoxK
import MLEJets.Bridge.K2r.W_NlBetaAffD3K
import MLEJets.Bridge.K2r.W_NlBetaAffHFieldBox
import MLEJets.Bridge.K2r.W_NlBetaAffID2
import MLEJets.Bridge.K2r.W_NlBetaAffNearK
import MLEJets.Bridge.K2r.W_NlBetaAffSigE
import MLEJets.Bridge.K2r.W_NlBetaAffTailDerK
import MLEJets.Bridge.K2r.W_NlBetaAffTrUpK

/-! Generated (version 51m): the theorems of `Bridge/P2CRawChain_51m.lean` used by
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
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox dirMat MatC1On)
open GaussianLean.Skeleton.LK (cubeHull)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes, without `P2LkMain`**: `U = P2box Δ B` (the box
`|ϑ_a - ϑ₀,a| ≤ B_a`), `calU = P2box Δ (2B)`; (P) and the boundedness of `calU` in `τ` and the noise are discharged
(`Δₙₐ → 0`, input `hΔ0`; `s ≥ 2B₀ + 6`, `s + 1 ≥ 2B₂/σ₀²`), (K) is reduced to the identification bound `htr`. Named:
`htr` (`prop:nlkl`), (d3) `hd3` and the far-region chaos bound `hfarC` on `P2near(2,U)` (`thm:lk-main`(d1)),
`cor:far`(c) at `C₀ = 2` (`hfar`). -/
theorem affFamilyK_nlbeta_c_box_U51m_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    (hΔ0 : ∀ b, Tendsto (fun n => (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b) atTop (𝓝 0))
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
    {U : ℕ → Set (P2Vec (2 + 1))}
    (hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  set Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  have hB' : ∀ b, 0 < (2 • B) b := fun b => by simpa [two_mul] using add_pos (hB b) (hB b)
  have hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ P2box Δ (2 • B) n, |Δ n 0 * u 0| ≤ 2 * B 0 ∧
      |Δ n 2 * u 2 / σ0sq| ≤ 2 * B 2 / σ0sq := Eventually.of_forall fun n u hu => by
    refine ⟨by simpa [two_mul] using hu 0, ?_⟩
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (by simpa [two_mul] using hu 2) hσ.le
  -- `V = U ∩ box`: same near region as `U`
  set V : ℕ → Set (P2Vec (2 + 1)) := fun n => U n ∩ P2box Δ B n with hVdef
  have hVb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ V n := fun T =>
    ((hUb T).and (P2box_ball hB hΔ0 T)).mono fun n h u hu => ⟨h.1 hu, h.2 hu⟩
  have hVcub : ∀ᶠ n in atTop, P2cubeHull (V n) ⊆ P2box Δ (2 • B) n :=
    (P2box_cubeHull hB hΔ0).mono fun n h x hx => by
      obtain ⟨k, ⟨y, hy, hky⟩, hkx⟩ := hx
      exact h ⟨k, ⟨y, hy.2, hky⟩, hkx⟩
  have hVeq : P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 V = P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U := funext fun n => Set.ext fun u =>
    ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hUn n h).1⟩, h.2⟩⟩
  have htrV : ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 V n,
      c * ‖u‖ ^ 2 - C ≤ ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace :=
    htr.mono fun n hn u hu => hn u ⟨hu.1.2, hu.2⟩
  have hnearV := affFamilyK_hypNlBetaNear2_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    hcK hKn w Cn hw hCn Ds hCm hmenv (P2box_convex Δ (2 • B)) (fun T => P2box_ball hB' hΔ0 T) hVb hVcub
    (by linarith) hB2 hcalU0
    (fun _ _ => affModelK_hypK_of_trace a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn hVcub
      hcalU0 hcpos htrV)
  have hnearU : P2HypNlBetaNear2 Ds (fun n => (K n : ℝ)) 1 L U (P2box Δ (2 • B)) {η0} := by
    unfold P2HypNlBetaNear2 at hnearV ⊢
    rw [← hVeq]; exact hnearV
  refine (affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).nlbeta_c2_base_cov Ds
    (fun n => (K n : ℝ)) 1 L U (P2box Δ (2 • B)) hfar hnearU hd3 ?_ hb hdes
  intro c' hc' ε hε
  obtain ⟨T, hT⟩ := hfarC hc' hε
  refine ⟨T, hT.mono fun n hn => le_trans (measure_mono fun y hy => ?_) hn⟩
  obtain ⟨u, hu, hP⟩ := hy
  exact ⟨u, hUn n hu, hP⟩

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox dirMat MatC1On)
open GaussianLean.Skeleton.LK (cubeHull)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes, without `P2LkMain` and without `hΔ0`**
(`affFamilyK_nlbeta_c_box` with `affNat_natΔ_tendsto_zero`). Named: `htr` (`prop:nlkl`), (d3) `hd3` and the
far-region chaos bound `hfarC` on `P2near(2,U)` (`thm:lk-main`(d1)), `cor:far`(c) at `C₀ = 2` (`hfar`). -/
theorem affFamilyK_nlbeta_c_box'_U51m_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    {U : ℕ → Set (P2Vec (2 + 1))}
    (hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 :=
  affFamilyK_nlbeta_c_box_U51m_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw
    hCn Ds hCm hmenv hB hB0 hB2
    (affNat_natΔ_tendsto_zero_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill) hcpos htr hd3
    hfarC hUb hUn hfar hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox dirMat MatC1On)
open GaussianLean.Skeleton.LK (cubeHull)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes, with (ID1) in the form of `prop:kl-ID`(a)**
(`affFamilyK_nlbeta_c_box_field` with the field bound carrying the noise remainder `−εₙKₙ(σ_ε²(u) − σ₀²)²`,
`εₙ → 0`, through `affL2RepNat_htr_of_field_rem`). This is the form produced by `aff_field_lower_core`.
Still named: `hfield` (in this form), `hd3`, `hfarC`, `hfar`. -/
theorem affFamilyK_nlbeta_c_box_rem_U51m_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 ≤ ε n)
    (hfield : ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      c₁ * (u 0 ^ 2 + u 1 ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).nv n u - σ0sq) ^ 2) ≤ ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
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
    {U : ℕ → Set (P2Vec (2 + 1))}
    (hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  obtain ⟨C₂, hC₂, hID2⟩ := affID2_near_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
    (B := B)
  obtain ⟨c, C, hc, htr⟩ := affL2RepNat_htr_of_field_rem a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
    (fun n => P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
      (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (B2 := B 2) (fun n u hu => hu.1 2) hc₁ hC₂ (hK.eventually_gt_atTop 0) ε hε hε0 hfield hID2
  exact affFamilyK_nlbeta_c_box'_U51m_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn
    hw hCn Ds hCm hmenv hB hB0 hB2 hc htr hd3 hfarC hUb hUn hfar hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox dirMat MatC1On)
open GaussianLean.Skeleton.LK (cubeHull)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1000000 in
/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes with `htr` discharged up to scalar design conditions**
(`affFamilyK_nlbeta_c_box_rem` with `aff_hfield_rem_of_design`): the field bound of (ID1) is no longer an input; what
remains of `htr` is the choice of the sequences `h, K', ρ, θ, N` and the scalar conditions on them (all elementary
limits for `N = Nₙ`, `K' = c_KN`, `ρ = K'^{1/2}`, `θ = N^{−(2β₀−d)/4}`, `α = (2β₀−d)/4`, `m` large), and `hord`
(`linkNlBeta_natΔ_orders`). Still named: `hd3`, `hfarC`, `hfar`. -/
theorem affFamilyK_nlbeta_c_box_design_U51m_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfillh : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) (hβα : (d : ℝ) < 2 * (β0 - α))
    (Nf : ℕ → ℝ) (hNf : ∀ n, 0 < Nf n) (hLN : ∀ n, L n = Real.log (Nf n)) (hLT : Tendsto L atTop atTop)
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (hθ0 : ∀ n, 0 < θ n)
    {Λ Λ₁ Λ₂ Λ₃ Λb : ℝ} (hΛ₁ : ∀ᶠ n in atTop, |Real.log (Kp n / Nf n)| ≤ Λ₁)
    (hΛb : ∀ᶠ n in atTop, |2 * (L n - Real.log (Kp n))| ≤ Λb)
    (hS1 : ∀ᶠ n in atTop, 2 / L n * Real.log ((a η0 + Kp n ^ 2) / a η0) ≤ Λ)
    (hS2 : ∀ᶠ n in atTop, maternCa (a η0) * (2 / L n) * (1 + Real.log 3 + Real.log (Kp n) + Λ₁) ≤ Λ₂)
    (hS3 : ∀ᶠ n in atTop, 2 / L n * (2 * |L n| + |Real.log (a η0)| + |Real.log (a η0 + Kp n ^ 2)|) ≤ Λ₃)
    {cΔ cK : ℝ} (hcΔ : 0 < cΔ) (hcK : 0 < cK) (hcKN : ∀ᶠ n in atTop, cK * Nf n ≤ Kp n)
    (hord : ∀ᶠ n in atTop, ∀ j : Fin 2,
      cΔ ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 * Nf n ^ d)
    (hεK : Tendsto (fun n => Kp n ^ d / (θ n ^ 2 * (K n : ℝ))) atTop (𝓝 0))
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
    {U : ℕ → Set (P2Vec (2 + 1))}
    (hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  obtain ⟨c₁, C₁, ε, hc₁, hε, hε0, hfield⟩ := aff_hfield_rem_of_design_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ
    A0 w Cn B hDi hx m hmd hβm h hh hh0 hfillh Kp hKp hKpT hKpN ρ hρT hρK hρr hα hβα Nf hNf hLN hLT θ hθ hθ0
    hΛ₁ hΛb hS1 hS2 hS3 hcΔ hcK hcKN hord (hK.eventually_gt_atTop 0) hεK
  exact affFamilyK_nlbeta_c_box_rem_U51m_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hc₁ ε hε hε0 hfield hd3 hfarC hUb hUn hfar hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox dirMat MatC1On)
open GaussianLean.Skeleton.LK (cubeHull)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1000000 in
/-- **`affFamilyK_nlbeta_c_box_design` with `N = max(N_K, 1)`**: the conditions `hNf`, `hLN`, `hLT` and `hord`
are discharged (`Nf_max_props`, `tendsto_L_of_K`, `linkNlBeta_natΔ_orders`). -/
theorem affFamilyK_nlbeta_c_box_design'_U51m_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfillh : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - closeExp d m))) (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * β0) ≤ CK)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) (hβα : (d : ℝ) < 2 * (β0 - α))
    (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) (hθ0 : ∀ n, 0 < θ n)
    {Λ Λ₁ Λ₂ Λ₃ Λb : ℝ} (hΛ₁ : ∀ᶠ n in atTop, |Real.log (Kp n / max (noiseFreq β0 (K n)) 1)| ≤ Λ₁)
    (hΛb : ∀ᶠ n in atTop, |2 * (L n - Real.log (Kp n))| ≤ Λb)
    (hS1 : ∀ᶠ n in atTop, 2 / L n * Real.log ((a η0 + Kp n ^ 2) / a η0) ≤ Λ)
    (hS2 : ∀ᶠ n in atTop, maternCa (a η0) * (2 / L n) * (1 + Real.log 3 + Real.log (Kp n) + Λ₁) ≤ Λ₂)
    (hS3 : ∀ᶠ n in atTop, 2 / L n * (2 * |L n| + |Real.log (a η0)| + |Real.log (a η0 + Kp n ^ 2)|) ≤ Λ₃)
    {cK : ℝ} (hcK : 0 < cK) (hcKN : ∀ᶠ n in atTop, cK * max (noiseFreq β0 (K n)) 1 ≤ Kp n)
    (hεK : Tendsto (fun n => Kp n ^ d / (θ n ^ 2 * (K n : ℝ))) atTop (𝓝 0))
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
    {U : ℕ → Set (P2Vec (2 + 1))}
    (hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  have hβ0 : 0 < β0 := by
    have h1 := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have e : (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).β0 = β0 := rfl
    rw [e] at h1; linarith
  obtain ⟨hNf, hLN, hNe⟩ := Nf_max_props hβ0 hL
  obtain ⟨⟨cΔ, CΔ, hcΔ, hordN⟩, -⟩ := linkNlBeta_natΔ_orders_K2r a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq
    hσ hL hD hDi hxD hx A0 hK hfill
  have hord : ∀ᶠ n in atTop, ∀ j : Fin 2,
      cΔ ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 *
        max (noiseFreq β0 (K n)) 1 ^ d := by
    filter_upwards [hordN, hK.eventually_ge_atTop 1] with n hn hK1 j
    rw [hNe n hK1]; exact (hn j).1
  exact affFamilyK_nlbeta_c_box_design_U51m_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    hcK' hKn w Cn hw hCn Ds hCm hmenv hB hB0 hB2 m hmd hβm h hh hh0 hfillh Kp hKp hKpT hKpN ρ hρT hρK hρr hα hβα
    (fun n => max (noiseFreq β0 (K n)) 1) hNf hLN (tendsto_L_of_K hβ0 hL hK) θ hθ hθ0 hΛ₁ hΛb hS1 hS2 hS3 hcΔ
    hcK hcKN hord hεK hd3 hfarC hUb hUn hfar hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox dirMat MatC1On)
open GaussianLean.Skeleton.LK (cubeHull)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1000000 in
/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes with `htr` fully discharged**: the sequences are
`N = max(N_K, 1)`, `K' = N`, `ρ = K'^{1/2}`, `θ = N^{−(2β₀−d)/4}`, `h = C_h max(K,1)^{−1/d}`, `α = (2β₀−d)/4`,
and an order `m` with `d ≤ m`, `2β₀ < 2m + 2`, `closeExp d m < 1 − d/(2β₀)` (`exists_closeExp_order`). Still named:
`hd3`, `hfarC`, `hfar`. -/
theorem affFamilyK_nlbeta_c_box_htr_U51m_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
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
    {U : ℕ → Set (P2Vec (2 + 1))}
    (hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  have hβ0 : 0 < β0 := by
    have h1 := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have e : (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).β0 = β0 := rfl
    rw [e] at h1; linarith
  have hdβ : (d : ℝ) < 2 * β0 := by
    have h1 := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    exact h1
  obtain ⟨m, hmd, hβm, hm⟩ := exists_closeExp_order hd hdβ
  obtain ⟨hθ0, hθ, hεK, hKpT⟩ := aff_theta_props (d := d) hK hdβ one_pos
  obtain ⟨hρT, hρK, hρr⟩ := aff_rho_props hd hKpT
  obtain ⟨hh, hh0, hfeq, hKp, hKpN⟩ := aff_fill_props hd hK hβ0 hCh one_pos hm
  obtain ⟨hNf, hLN, -⟩ := Nf_max_props hβ0 hL
  obtain ⟨hΛ₁, hΛb, hS1, hS2, hS3⟩ := aff_scalar_logs hNf hLN (tendsto_L_of_K hβ0 hL hK) one_pos (ha η0)
    (maternCa (a η0)) (maternCa_pos (ha η0)).le
  have hfillh : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))) := by
    filter_upwards [hfill, hfeq] with n hn he y hy
    obtain ⟨i, hi⟩ := hn y hy
    exact ⟨i, hi.trans_eq he⟩
  have hα : 0 < (2 * β0 - d) / 4 := by linarith
  have hβα : (d : ℝ) < 2 * (β0 - (2 * β0 - d) / 4) := by linarith
  exact affFamilyK_nlbeta_c_box_design'_U51m_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
    hcK' hKn w Cn hw hCn Ds hCm hmenv hB hB0 hB2 m hmd hβm _ hh hh0 hfillh _ hKp hKpT hKpN _ hρT hρK hρr hα hβα
    _ hθ hθ0 (Eventually.of_forall hΛ₁) (Eventually.of_forall hΛb) hS1 hS2 hS3 one_pos
    (Eventually.of_forall fun n => le_rfl) hεK hd3 hfarC hUb hUn hfar hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox dirMat MatC1On)
open GaussianLean.Skeleton.LK (cubeHull)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes with `htr` and `hd3` discharged**
(`affFamilyK_nlbeta_c_box_htr` with `affModelK_hd3`). Still named: the far-region chaos bound `hfarC` on
`P2near(2, box) × {η₀}` and `hfar` (cor:far(c) at `C₀ = 2`). -/
theorem affFamilyK_nlbeta_c_box_d3_U51m_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (hfarC : let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
            (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n},
          T < ‖u‖ ∧ ∃ η ∈ ({η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
              (C.chaosMat n u η).trace)|} ≤ ε)
    {U : ℕ → Set (P2Vec (2 + 1))}
    (hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  exact affFamilyK_nlbeta_c_box_htr_U51m_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh
    (affModelK_hd3_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn) hfarC hUb hUn hfar hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox dirMat MatC1On)
open GaussianLean.Skeleton.LK (cubeHull)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`thm:part2`(c) for `affModelK s` on the boxes, `hfarC` in the library's form**: the far-region chaos bound is
`farChaos_of_tailHSBody` applied to `TailHSBody affCovK (P2near(2, box)) {η₀}` (lattice centers, Hilbert–Schmidt
growth of the chaos matrix and of its derivatives on the cylinders). Still named: `hTail`, `hfar`. -/
theorem affFamilyK_nlbeta_c_box_tail_U51m_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (hTail : TailHSBody (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn)
      (fun n => {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n}) {η0})
    {U : ℕ → Set (P2Vec (2 + 1))}
    (hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  exact affFamilyK_nlbeta_c_box_d3_U51m_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh (fun {_} hc {_} hε => farChaos_of_tailHSBody hTail hc hε) hUb hUn hfar hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox dirMat MatC1On)
open GaussianLean.Skeleton.LK (cubeHull)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`thm:part2`(c) for `affModelK s` on the boxes, far-region chaos reduced to `(a)` and `(c)`**:
`affFamilyK_nlbeta_c_box_tail` with `hTail := affCovK_tailHSBody_of_der … hC1 hder`. Still named: `hC1`, `hder`,
`hfar`. -/
theorem affFamilyK_nlbeta_c_box_der_U51m_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (Np' : ∀ n, (Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0) →
      Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n) →
      Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n) →
      ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) →L[ℝ] ℝ) {Cd : ℝ}
    (hC1 : ∀ᶠ n in atTop, ∀ j, MatC1On (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ)
      (fun z => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).comp
        (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p +
          (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η₀) 0).chaosMat n z.1 z.2)
      (Np' n) (fun _ => 0) (fun _ => 0))
    (hder : ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ,
      ∀ i, (dirMat (Np' n z) (stdBasis (2 + 1) 0 i) * dirMat (Np' n z) (stdBasis (2 + 1) 0 i)).trace ≤ Cd)
    {U : ℕ → Set (P2Vec (2 + 1))}
    (hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  exact affFamilyK_nlbeta_c_box_tail_U51m_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh
    (affCovK_tailHSBody_of_der_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB Np' hC1
      hder) hUb hUn hfar hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox dirMat MatC1On)
open GaussianLean.Skeleton.LK (cubeHull)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes, `hder` discharged**: `affFamilyK_nlbeta_c_box_der` with
`Np' := affNp'` and `hder := affNp'_hder`. Still named: `hC1` (`MatC1On` of the chaos matrix on the cylinders with the
derivative field `affNp'`, i.e. that `∂ᵥΣₙ(u) = affDerA u v` and continuity in `u`) and `hfar`. -/
theorem affFamilyK_nlbeta_c_box_C1_U51m_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (hC1 : ∀ᶠ n in atTop, ∀ j, MatC1On (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ)
      (fun z => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).comp
        (fun p => (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) p +
          (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η₀) 0).chaosMat n z.1 z.2)
      (affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n) (fun _ => 0) (fun _ => 0))
    {U : ℕ → Set (P2Vec (2 + 1))}
    (hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  obtain ⟨Cd, hder⟩ := affNp'_hder_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB
  exact affFamilyK_nlbeta_c_box_der_U51m_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh (affNp' a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) hC1 hder hUb hUn hfar hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox dirMat MatC1On)
open GaussianLean.Skeleton.LK (cubeHull)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes, reduced to `∂Σₙ`**: `affFamilyK_nlbeta_c_box_C1` with `hC1` from
`affNp'_matC1On_of_Sig`. Still named: `hSig` (on the cylinders, `w ↦ Σₙ(w₁)` has entrywise derivative
`∑ₖ(affDerA w₁ eₖ)·dzₖ`), `hSigc` (continuity of `affDerA · eₖ` there) and `hfar`. -/
theorem affFamilyK_nlbeta_c_box_Sig_U51m_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (hSig : ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ, AsymptoticStats.MatDerivWithin
      (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 η0 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ))
      (fun i l => ∑ k : Fin (2 + 1),
        (affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1)) i l •
          (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin 0))))
      (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ) z)
    (hSigc : ∀ᶠ n in atTop, ∀ j, ∀ k i l, ContinuousOn
      (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1) i l) (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ))
    {U : ℕ → Set (P2Vec (2 + 1))}
    (hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  refine affFamilyK_nlbeta_c_box_C1_U51m_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh ?_ hUb hUn hfar hb hdes
  filter_upwards [hSig, hSigc] with n hn hcn j
  exact affNp'_matC1On_of_Sig a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n _ (hn j) (hcn j)

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox dirMat MatC1On)
open GaussianLean.Skeleton.LK (cubeHull)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes, reduced to the derivative of `Σₙ`**: `affFamilyK_nlbeta_c_box_Sig`
with `hSigc := affDerA_contOn_cyl`. Still named: `hSig` (on the cylinders, `w ↦ Σₙ(w₁)` has entrywise derivative
`∑ₖ(affDerA w₁ eₖ)·dzₖ` within the cylinder) and `hfar`. -/
theorem affFamilyK_nlbeta_c_box_SigD_U51m_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    (hSig : ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ, AsymptoticStats.MatDerivWithin
      (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 η0 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ))
      (fun i l => ∑ k : Fin (2 + 1),
        (affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1)) i l •
          (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin 0))))
      (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ) z)
    {U : ℕ → Set (P2Vec (2 + 1))}
    (hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  exact affFamilyK_nlbeta_c_box_Sig_U51m_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh hSig
    (affDerA_contOn_cyl_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB) hUb hUn hfar hb hdes

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression MLEJets.QuClose GaussianLean.R1 GaussianLean.Taper
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox dirMat MatC1On)
open GaussianLean.Skeleton.LK (cubeHull)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes, with `hSig` discharged** (`affSig_cyl`): the only named
analytic input left is `hfar` (`cor:far`(c) at `C₀ = 2`), plus the design inputs. -/
theorem affFamilyK_nlbeta_c_box_Far_U51m_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hCh : 0 < Ch)
    {U : ℕ → Set (P2Vec (2 + 1))}
    (hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hUn : ∀ n, P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n ⊆
      P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  exact affFamilyK_nlbeta_c_box_SigD_U51m_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh
    (affSig_cyl_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB) hUb hUn hfar hb hdes

end MLEJets.NlBetaW
end
