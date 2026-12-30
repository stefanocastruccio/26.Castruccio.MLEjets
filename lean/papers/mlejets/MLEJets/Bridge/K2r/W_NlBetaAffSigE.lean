import MLEJets.W.NlBetaAffSigE
import MLEJets.Bridge.K2r.W_NlBetaAffTailDerK

/-! Generated (version 51m): the theorems of `W/NlBetaAffSigE.lean` used by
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
open scoped Matrix InnerProductSpace
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 3200000 in
/-- **`hSig` of `affFamilyK_nlbeta_c_box_SigD`** (no named input): on the cylinders (inside
`P2near(1, L, 4, 2·box)`, `affCyl_subset_near4`), `w ↦ Σₙ(w₁)` has entrywise derivative `∑ₖ(affDerA w₁ eₖ)·dzₖ`
(`affSig_hasFDerivAt` with `T₀ = 2B₀ + 1`, `c = 4/Lₙ`). -/
theorem affSig_cyl_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) :
    ∀ᶠ n in atTop, ∀ j, ∀ z ∈ cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ, AsymptoticStats.MatDerivWithin
      (fun z : ((Fin (2 + 1) → ℝ) × EuclideanSpace ℝ (Fin 0)) => ((affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Sig n z.1 η0 : Matrix (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) (Fin ((affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).N n)) ℝ))
      (fun i l => ∑ k : Fin (2 + 1),
        (affDerA a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn n z.1 (Pi.single k 1)) i l •
          (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin (2 + 1) → ℝ) (EuclideanSpace ℝ (Fin 0))))
      (cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ) z := by
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hdl : (d : ℝ) < 2 * β0 := by
    have := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt; simpa [linkNlBeta] using this
  have hgap : 0 < β0 - d / 2 := by linarith
  have hgm : 0 < Wq.h := by (have := Wq.pos; have := Wq.lt; linarith)
  set Mx := max (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).Cβ 2
  have hM : 0 ≤ Mx := le_max_of_le_right zero_le_two
  have hcyl := affCyl_subset_near4_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB univ
  have hLT := tendsto_L_of_K hβ0 hL hK
  filter_upwards [hcyl, hK.eventually_ge_atTop 1, hLT.eventually_gt_atTop 0,
    hLT.eventually_ge_atTop (4 * Mx / (β0 - d / 2)), hLT.eventually_ge_atTop (4 / (Wq.h))]
    with n hcn hK1 hL0 hLδ hLm j z hz i l
  have hcβ : Mx * (4 / L n) ≤ β0 - d / 2 := by
    rw [div_le_iff₀ hgap] at hLδ
    rw [mul_div_assoc', div_le_iff₀ hL0]; linarith
  have hcL : Mx * (4 / L n) * L n ≤ 8 * Mx := by
    rw [mul_assoc, div_mul_cancel₀ _ hL0.ne']; linarith
  have hcb : 4 / L n ≤ Wq.h := by
    rw [div_le_iff₀ hgm] at hLm
    rw [div_le_iff₀ hL0]; linarith
  have hu := hcn j z hz
  have h0 : |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * z.1 0| < 2 * B 0 + 1 := by
    have : |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * z.1 0| ≤ 2 * B 0 := hu.1 0
    linarith
  have h1 : |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * z.1 1| < 4 / L n := hu.2
  have H := affSig_hasFDerivAt a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD A0 w Cn n hK1 (2 * B 0 + 1) (4 / L n)
    (by positivity) hcb hcβ hcL z.1 h0 h1 i l
  have H2 := (H.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).hasFDerivWithinAt (s := cyl (GaussianLean.TailLattice.ctrOf
        {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n} j) univ)
  refine H2.congr_fderiv ?_
  ext v <;> simp

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open scoped Matrix InnerProductSpace
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes, with `hSig` discharged** (`affSig_cyl`): the only named
analytic input left is `hfar` (`cor:far`(c) at `C₀ = 2`), plus the design inputs. -/
theorem affFamilyK_nlbeta_c_box_Far_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  exact affFamilyK_nlbeta_c_box_SigD_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh
    (affSig_cyl_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hB) hfar hb hdes

end MLEJets.NlBetaW
end
