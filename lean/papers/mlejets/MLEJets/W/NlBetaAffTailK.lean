import MLEJets.NlBetaAffTailK
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffD3K
import MLEJets.W.NlBetaAffTrUpK

/-!
# `thm:part2`(c) for `affModelK`: `hTail` reduced to the `C¹` of the chaos matrix and its derivative bound

* **`affFamilyK_nlbeta_c_box_der`**: `affFamilyK_nlbeta_c_box_tail` with `hTail` replaced by
  `affCovK_tailHSBody_of_der` (cover, lattice tail and the `(b)` growth `tr N² ≤ C(1+‖u‖)²` discharged). Still named:
  `hC1` (`MatC1On` of the chaos matrix on the cylinders, derivative field `Np'`), `hder` (`tr (∂ᵢN)² ≤ C_d` there),
  `hfar` (plus the design inputs of `_htr` and `0 < Ch`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (dirMat MatC1On)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`thm:part2`(c) for `affModelK s` on the boxes, far-region chaos reduced to `(a)` and `(c)`**:
`affFamilyK_nlbeta_c_box_tail` with `hTail := affCovK_tailHSBody_of_der … hC1 hder`. Still named: `hC1`, `hder`,
`hfar`. -/
theorem affFamilyK_nlbeta_c_box_der (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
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
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  exact affFamilyK_nlbeta_c_box_tail a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh
    (affCovK_tailHSBody_of_der a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB Np' hC1
      hder) hfar hb hdes

end MLEJets.NlBetaW
