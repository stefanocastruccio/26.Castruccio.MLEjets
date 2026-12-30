import MLEJets.Bridge.ClausesM_58n
set_option autoImplicit false
noncomputable section
namespace RvR
open Real MeasureTheory ProbabilityTheory Filter Topology GaussianLean Microergodic Matrix
variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- **Smoothness known: the variance in `RvM.effRatio` is that of the estimator** (companion Theorem 5(a)), under the hypothesis of
`RvM.cor_closedform_known` (`GridModelPaperEv`: any taper `χ ≢ 0`). -/
theorem cor_closedform_known_estimator (Mo : GridModelPaperEv D f μ e β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))} (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧ TendstoInDistribution (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ)) atTop Y P P' := by
  obtain ⟨N₀, Ms⟩ := Mo.exists_shift
  obtain ⟨hG, H⟩ := thm_grid_a_J_full (D.shift N₀) f μ e β γ γR Ms (Ω := fun N => Ω (N + N₀)) (P := fun N => P (N + N₀))
    (fun N => ξ (N + N₀)) (fun N => hξ (N + N₀)) hY
  have hest : ∀ N, Continuous (D.est N) := fun N => by
    refine continuous_pi fun j => ?_
    unfold GridDesign.est gridEstimator
    first | fun_prop | (unfold lsPgram; fun_prop) | (simp only [lsPgram, coefVal]; fun_prop)
  have hm : ∀ N, AEMeasurable (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ)) (P N) := fun N => by
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin (D.n N)) => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N x.ofLp) - WithLp.toLp 2 μ) :=
      (ContinuousLinearMap.continuous _).comp ((((PiLp.continuous_toLp 2 _).comp ((hest N).comp (PiLp.continuous_ofLp 2 _)))).sub continuous_const)
    exact hc.measurable.comp_aemeasurable (hξ N).aemeasurable
  exact ⟨hG, hm, hY.aemeasurable, (tendsto_add_atTop_iff_nat (f := fun N => (⟨(P N).map fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ), (by have := hm N; first | exact Measure.isProbabilityMeasure_map this | exact MeasureTheory.isProbabilityMeasure_map this | exact ⟨by rw [Measure.map_apply_of_aemeasurable this MeasurableSet.univ]; simp⟩)⟩ : ProbabilityMeasure _)) N₀).1 H.tendsto⟩
end RvR
