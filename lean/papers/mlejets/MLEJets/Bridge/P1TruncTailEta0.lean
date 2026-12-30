import MLEJets.Bridge.P1TruncL2Local
import MLEJets.Bridge.L2TailHSBaseL4
import MLEJets.Bridge.P1L2Lik
import MLEJets.DeriveScoreTail

/-!
# Step 2 of the proof of `thm:lk-main`(d) for `toRepTr` with the nuisance known

For the noiseless data `C : P1CovData` on an arbitrary design and the skeleton representation
`C.toRepTr Wh DrE D2rE Me 𝒰 {η₀} …` (truncated case of `thm:lk-verify`, nuisance known), the Hilbert–Schmidt
growth form of Step 2 (`LkTailHS`) follows from the hypotheses of `sec:lk-hyp` alone (measurable envelopes): (F1),
(F4), (E) of the skeleton are transferred to the `L²` representation `C.l2Rep` (`P1TruncL2Local`) and
`L2Rep.tailHSBody_base_L4` applies. Hence the far chaos bound `LkFarChaos` (`lkFarChaos_of_lkTailHS`).

* **`P1CovData.lkTailHS_tr_eta0`**, **`P1CovData.lkFarChaos_tr_eta0`**.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.Skeleton.LK
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace P1CovData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Step 2 (`LkTailHS`) for `toRepTr` with `H = {η₀}`**, from the skeleton hypotheses (`AllHyp`) and measurable
envelopes. -/
theorem lkTailHS_tr_eta0 (C : P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω) (Wh : C.Whitening)
    (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (Me : ℕ → Fin q → E → ℝ)
    (𝒰R : ℕ → Set (Fin q → ℝ)) (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) (hMm : ∀ n a, Measurable (Me n a)) :
    LkTailHS (C.toCovData hx hpos DrE).toExper (C.toRepTr Wh DrE D2rE Me 𝒰R {C.η0} kl₁ kl₂)
      (C.toCovData hx hpos DrE) := by
  intro U 𝒰 H H₁ hA
  obtain ⟨hP, hF1, -, -, h4, -, hE, -, -, -, hB⟩ := hA
  obtain ⟨h𝒰c, h𝒰b, -, hhull, -, -, hη0, -, hH₁, -, hH₁n⟩ := hP
  have hH : H = {C.η0} := by
    refine Subset.antisymm (fun η hη => hB η hη) (singleton_subset_iff.2 hη0)
  have h₁ : H₁ = {C.η0} := hH₁n.subset_singleton_iff.1 (hH₁.trans hH.le)
  subst hH h₁
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  have hL4 := l2_HF4_of_tr Wh hMm h4
  have hMm' : ∀ n a, AEStronglyMeasurable ((C.l2Rep Wh DrE D2rE Me).M n a) ((C.l2Rep Wh DrE D2rE Me).ν n) :=
    fun n a => ((hMm n a).comp measurable_fst).aestronglyMeasurable
  have hI : ∀ᶠ n in atTop, (C.l2Rep Wh DrE D2rE Me).EnvInt n :=
    hL4.2.mono fun n hn => ⟨hMm' n, hn⟩
  have hrm : ∀ n u, AEStronglyMeasurable ((C.l2Rep Wh DrE D2rE Me).r n u (C.l2Rep Wh DrE D2rE Me).η₀)
      ((C.l2Rep Wh DrE D2rE Me).ν n) := fun n u =>
    ((((C.F_meas n u C.η0).div C.f0_meas).sub_const 1).comp measurable_fst).aestronglyMeasurable
  have hSpec : (C.l2Rep Wh DrE D2rE Me).SpecOn 𝒰 {(C.l2Rep Wh DrE D2rE Me).η₀} c₁ C₁ := hF1ev
  have hE' : (C.l2Rep Wh DrE D2rE Me).HE 𝒰 {(C.l2Rep Wh DrE D2rE Me).η₀} := l2_HE_of_tr Wh hE
  exact L2Rep.tailHSBody_base_L4 (C := C.toCovData hx hpos DrE) (l2Rep_whitens DrE D2rE Me) rfl h𝒰c h𝒰b
    hhull hc₁ hSpec hL4.1 hMm' hI hrm hE'

/-- **Step 2 of the proof of `thm:lk-main`(d), far chaos bound, for `toRepTr` with `H = {η₀}`.** -/
theorem lkFarChaos_tr_eta0 (C : P1CovData q N d) (hx : ∀ n, Function.Injective (C.x n))
    (hpos : ∀ n u η ω, 0 < C.F n u η ω) (Wh : C.Whitening)
    (DrE : ℕ → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin q → (Fin q → ℝ) → N → E → ((Fin q → ℝ) →L[ℝ] ℝ)) (Me : ℕ → Fin q → E → ℝ)
    (𝒰R : ℕ → Set (Fin q → ℝ)) (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) (hMm : ∀ n a, Measurable (Me n a)) :
    LkFarChaos (C.toCovData hx hpos DrE).toExper (C.toRepTr Wh DrE D2rE Me 𝒰R {C.η0} kl₁ kl₂)
      (C.toCovData hx hpos DrE) :=
  lkFarChaos_of_lkTailHS (C.lkTailHS_tr_eta0 hx hpos Wh DrE D2rE Me 𝒰R kl₁ kl₂ hMm)

end P1CovData

end MLEJets.Bridge
