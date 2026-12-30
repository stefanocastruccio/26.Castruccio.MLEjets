import MLEJets.Bridge.LemMixingPaper_58b
open MeasureTheory ProbabilityTheory Filter Topology Complex GaussianLean AsymptoticStats MLEJets.Mixing58b
namespace RvE

/-- `lem:mixing` on an arbitrary probability space: `S` a Gaussian space, `V` measurable for (the completion of) `σ(S)`. -/
theorem mixing_sigmaS {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (S : Submodule ℝ (Lp ℝ 2 P)) (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) (X : ℕ → Lp ℝ 2 P) (hX : ∀ n, X n ∈ chaos2_58b S)
    {σ2 : NNReal} (hvar : Tendsto (fun n => Var[X n; P]) atTop (𝓝 (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 σ2) P')
    (hconv : TendstoInDistribution (fun n => (X n : Ω → ℝ)) atTop W (fun _ => P) P') (t : ℝ) {V : Ω → ℂ}
    (hVm : AEStronglyMeasurable[gaussSpaceSigma S] V P) {C : ℝ} (hVC : ∀ᵐ ω ∂P, ‖V ω‖ ≤ C) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * X n ω : ℝ) : ℂ)) * V ω ∂P) atTop
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂P)) :=
  mixing_58b S hS (expSpanDenseL1_gaussSpaceSigma S) X hX hvar hW hconv t hVm (gaussSpaceSigma_le S) hVC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-- `lem:mixing` with `𝓕_D = σ(H_D)` literally. -/
theorem lem_mixing_sigmaHD (D : Set E) (X : ℕ → Lp ℝ 2 (gaussianField μ)) (hX : ∀ n, X n ∈ chaos2_58b (gaussianSpace μ D))
    {σ2 : NNReal} (hvar : Tendsto (fun n => Var[X n; gaussianField μ]) atTop (𝓝 (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 σ2) P')
    (hconv : TendstoInDistribution (fun n => (X n : (E → ℝ) → ℝ)) atTop W (fun _ => gaussianField μ) P')
    (t : ℝ) {V : (E → ℝ) → ℂ} (hVm : AEStronglyMeasurable[gaussSpaceSigma (gaussianSpace μ D)] V (gaussianField μ)) {C : ℝ}
    (hVC : ∀ᵐ ω ∂(gaussianField μ), ‖V ω‖ ≤ C) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * X n ω : ℝ) : ℂ)) * V ω ∂(gaussianField μ)) atTop
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂(gaussianField μ))) :=
  mixing_sigmaS _ (isCenteredGaussianL2_of_mem_gaussianSpace_mix μ D) X hX hvar hW hconv t hVm hVC
end RvE
