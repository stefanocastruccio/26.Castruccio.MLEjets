import MLEJets.Bridge.P1MleDerived
import MLEJets.Bridge.P1LkKLMatL2

/-!
# Part 1: the inputs `LkD3` and `LkRate` of `thm:lk-field`(iv) on the concrete model (`L²` route)

* `P1ScoreFamily.lkD3_model`: (d3), expansion part, on the Part 1 model of a jointly `C²` family
  (`lkD3_of_lkSupMatWithin ∘ lkSupMatWithin_of_sigC1Hyp ∘ sigC1Hyp_model`);
* `P1ScoreFamily.lkRate_model`: the rate `ûₙ = O_P(1)` for maximizer selections (`LkRate`), with the Gaussian
  divergence `kl₂ = klM'`, given contiguity `P_{ϑ₀,η₁} ◁ P_{ϑ₀,η₀}` at some `η₁ ∈ H₁` for each admissible `H₁`
  (`bddP_maxSel_of_cov_far_at` with `lkKLMat_model` and `lkFarChaos_of_lkTailHS (lkTailHS_model …)`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

namespace P1ScoreFamily

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] [FiniteDimensional ℝ N] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

/-- **(d3), expansion part, on the Part 1 model** (`L²` route). -/
theorem lkD3_model (hJ : P.JointC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hU : P.U ∈ 𝓝 P.θ0) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d)
    (hinfo : InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂)) :
    LkD3 (P.model K x hx Θ Dset O trE2 kl₁ kl₂).E (P.model K x hx Θ Dset O trE2 kl₁ kl₂).R :=
  lkD3_of_lkSupMatWithin (CovData.isCovExper_toExper _)
    (lkSupMatWithin_of_sigC1Hyp (CovData.isCovExper_toExper _) (P.sigC1Hyp_model hx hJ hD hxD hK hU hKt hγd hinfo))

/-- **The rate of maximizer selections on the Part 1 model** (`L²` route; Gaussian divergence `kl₂ = klM'`), given
contiguity of `P_{ϑ₀,η₁}` to the truth at one `η₁ ∈ H₁` for each admissible `H₁`. -/
theorem lkRate_model [MeasurableSpace N] [BorelSpace N] (hJ : P.JointC2) (hD : Bornology.IsBounded Dset)
    (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n) (hU : P.U ∈ 𝓝 P.θ0) (hKt : Tendsto K atTop atTop)
    (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (P.model K x hx Θ Dset O trE2 kl₁ (P.klM' K x hx)))
    (hcontig : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N),
      AllHyp (P.model K x hx Θ Dset O trE2 kl₁ (P.klM' K x hx)).E
        (P.model K x hx Θ Dset O trE2 kl₁ (P.klM' K x hx)).R U 𝒰 H H₁ →
      ∃ η₁ ∈ H₁, Contig (Pb (P.model K x hx Θ Dset O trE2 kl₁ (P.klM' K x hx)).E η₁)
        (Pb (P.model K x hx Θ Dset O trE2 kl₁ (P.klM' K x hx)).E
          (P.model K x hx Θ Dset O trE2 kl₁ (P.klM' K x hx)).E.η₀)) :
    LkRate (P.model K x hx Θ Dset O trE2 kl₁ (P.klM' K x hx)).E
      (P.model K x hx Θ Dset O trE2 kl₁ (P.klM' K x hx)).R := by
  intro U 𝒰 H H₁ hAll D hD' S hS
  obtain ⟨η₁, hη₁, hc⟩ := hcontig U 𝒰 H H₁ hAll
  exact bddP_maxSel_of_cov_far_at (CovData.isCovExper_toExper _) (P.lkKLMat_model K x hx hD hxD)
    (lkFarChaos_of_lkTailHS (P.lkTailHS_model hx hJ hD hxD hK hU hKt hγd hinfo)) hAll hη₁ hc hD' hS

end P1ScoreFamily

end MLEJets.Bridge
