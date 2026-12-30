import MLEJets.NlBetaAffFarBlocks
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffSigE
import MLEJets.Bridge.P2FarBlocks

/-!
# `thm:part2`(c) for `affModelK`: `hfar` reduced to the block inputs of `cor:far`(c)

Paper: `supp/tool_far.tex`, `cor:far`(c) (l. 227) and its proof. `affFamilyK_nlbeta_c_box_Far` takes
`hfar = P2HypCorFarNoise2` (the far bound `P₀(sup_far Lₙ ≥ -K) → 0` at `C₀ = 2` on the boxes, `H = {η₀}`). Here it is
derived (`P2FarBlocksC.farBound`: transport of `Lₙ` to the density form, `prop:far` on the blocks, `cor_far_budget_c`)
from the block inputs of `cor:far`(c) at its rates (`P2FarBlocksC`: brackets FR1, blocks FR2, separation FR3, packed in a
`FarBlockData` at each `n`). The rate side conditions are derived for `affModelK`: `Lₙ → ∞`, `d < 2β₀`,
`Kₙ = e^{2β₀Lₙ}` eventually.

* `affK_hN`: `Kₙ = e^{2β₀Lₙ}` once `Kₙ ≥ 1`.
* `affK_hfar_of_blocks`: `hfar` from `P2FarBlocksC`.
* **`affFamilyK_nlbeta_c_box_Blocks`**: `thm:part2`(c) for `affModelK s` on the boxes with `hfar` replaced by
  `P2FarBlocksC` (named analytic input: the `cor:far`(c) block data for `affModelK`'s covariances).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- `Kₙ = e^{2β₀Lₙ}` (`Lₙ = log Kₙ/(2β₀)`) whenever `Kₙ ≥ 1`. -/
lemma affK_hN (hβ0 : 0 < β0) (L : ℕ → ℝ) (K : ℕ → ℕ) (hL : ∀ n, L n = Lsc β0 (K n))
    (hK : Tendsto K atTop atTop) : ∀ᶠ n in atTop, ((K n : ℕ) : ℝ) = Real.exp (2 * β0 * L n) := by
  filter_upwards [hK.eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < K n := by exact_mod_cast hn
  rw [hL n, Lsc_eq, mul_div_cancel₀ _ (by positivity), Real.exp_log hpos]

/-- **`hfar` of `affFamilyK_nlbeta_c_box_Far` from the block inputs of `cor:far`(c)** (`P2FarBlocksC` for the
covariances of `affModelK`, far region `P2far(1, L, 2, box) × {η₀}`). -/
theorem affK_hfar_of_blocks (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) (w : ℝ → ℝ) (Cn : ℝ)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn)) {B : Fin (2 + 1) → ℝ}
    {ι κ' : Type} [DecidableEq κ']
    (hblocks : Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
      P2FarBlocksC (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss
        (P2far (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0}) ι κ' L d) :
    P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0} := by
  intro hb hdes
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  exact (hblocks hb hdes).farBound (affAtomsK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn)
    (affNat_L_tendsto hd L K hL hK hβ0) hd (by linarith) (affK_hN hβ0 L K hL hK)

set_option maxHeartbeats 800000 in
/-- **`thm:part2`(c) for `affModelK s` on the boxes, `hfar` reduced to the block data of `cor:far`(c)**: the only named
analytic input is `hblocks` (`P2FarBlocksC`: FR1 brackets, FR2 blocks, FR3 separation at the rates of `cor:far`(c), for
the covariances of `affModelK` on `P2far(1, L, 2, box) × {η₀}`), plus the design inputs. -/
theorem affFamilyK_nlbeta_c_box_Blocks (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    (hCh : 0 < Ch) {ι κ' : Type} [DecidableEq κ']
    (hblocks : Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
      P2FarBlocksC (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss
        (P2far (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
          (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0}) ι κ' L d)
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 :=
  affFamilyK_nlbeta_c_box_Far a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK' hKn
    w Cn hw hCn Ds hCm hmenv hB hB0 hB2 hCh
    (affK_hfar_of_blocks a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL A0 hK w Cn Ds hblocks) hb hdes

end MLEJets.NlBetaW
