import MLEJets.Bridge.RemlAffKJoint_53f
import MLEJets.Bridge.P2CNuisC3_51p

/-!
# `cor:reml` clause F: contiguity at a nuisance value `η* ≠ η₀` for the affine-link Matérn model (53j)

* **`affK_contig_eta_53j`**: `P_{ϑ₀,η*}` is contiguous to `P_{ϑ₀,η₀}` for the covariance data `affCovK`
  (`d ≤ 3`, designs in a bounded set), the input `hcf` of `affK_reml_red_53f`
  (`NlBetaFamily.noisy_mutContig_eta` with the Matérn nuisance bound `linkNlBeta_nuisDecay`, `γ' = 2`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.Skeleton.LK

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **Contiguity at every nuisance value** for `affCovK` (`d ≤ 3`, designs in a bounded set). -/
theorem affK_contig_eta_53j (hd3 : d ≤ 3) (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) (η : P2Vec r) :
    AsymptoticStats.Contig (Pb (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper η)
      (Pb (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper
        (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toExper.η₀) :=
  ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisy_mutContig_eta L K xd _
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ hD hxD
    (linkNlBeta_nuisDecay_le3 a Wq.data ha hdm hmβ τ0 η0 hd3 η).1
    (fun ω => linkNlBeta_nuisDecay a Wq.data ha hdm hmβ τ0 η0 η ω)).2

end MLEJets.NlBetaW
