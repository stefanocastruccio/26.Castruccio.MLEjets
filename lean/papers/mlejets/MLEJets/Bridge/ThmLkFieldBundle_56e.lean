import MLEJets.Bridge.LkFieldUnbdd_56n

/-!
# `thm:lk-field`, bundle with unbounded symbols

`thm_lk_field_bundle_56e`: (i) from the equivalence and the density of the design only; (ii) under the local hypotheses
`RevR.LkLocalU` and (iii) under `RevR.LkNuisU` at every `η ∈ H`, both with no bound on symbols or envelopes for fixed
`n` (only `∫M²Π`, `∫M⁴Π` finite, as in the paper); (iv) from the conclusions (d1), (d3) of `thm:lk-main`(d), with
unbounded symbols, and (iv) from the hypotheses `LkGlobal_56e` of (d) themselves when the symbols are bounded for each
`n` (then (d1), (d3) are derived). The "e.g." condition for the equivalence is `fieldEquiv_of_ellip_log_56e`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton Set
open AsymptoticStats (FieldEquiv scoreLikVec ExperimentsConverge_56e LipInProb)
open scoped ENNReal InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- **`thm:lk-field`**, clauses (i)-(iv) (see the module docstring). -/
theorem thm_lk_field_bundle_56e (D : P3CovData q r) (μ : P3Vec r → Measure E) [∀ η, IsFiniteMeasure (μ η)]
    (x : ∀ n, Fin (D.N n) → E) (hcov : ∀ n η i j, D.Sig n 0 η i j = spectralCov (μ η) (x n i - x n j))
    {Dd : Set E} (hD : FieldDesignDense Dd x) {H : Set (P3Vec r)} (h0H : D.η0 ∈ H)
    (hequiv : ∀ η ∈ H, FieldEquiv (μ D.η0) Dd (gaussianField (μ η))) :
    -- (i)
    (∀ η ∈ H, TendstoInMeasure (gaussianField (μ D.η0)) (fun n y => dataL_56e D n 0 η (fieldEval (x n) y)) atTop
        (fun y => limL_56e Dd (μ D.η0) (μ η) fun t => y t) ∧
      P3MutContig (fun n => D.law n 0 η) (fun n => D.law n 0 D.η0)) ∧
    ∀ (R : L2Rep q (P3Vec r) D.N X) (V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ), RevR.LkLocalU D R V →
    -- (ii)
    ((∀ u : ℕ → P3Vec q, (∃ B, ∀ n, ‖u n‖ ≤ B) → ∀ (s : ℝ) (W : (E → ℝ) → ℝ),
        Measurable[GaussianLean.fieldSigma Dd] W → (∃ B, ∀ y, |W y| ≤ B) →
        Tendsto (fun n =>
          (∫ y, Complex.exp (Complex.I * s * inner ℝ (u n) (dataZ_56e D n D.η0 (fieldEval (x n) y))) * W y
            ∂(gaussianField (μ D.η0))) -
          Complex.exp (-(s ^ 2 / 2 * P3qf (infoN_56e D n D.η0) (u n))) * ∫ y, (W y : ℂ) ∂(gaussianField (μ D.η0)))
          atTop (𝓝 0)) ∧
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), Tendsto φ atTop atTop →
        Tendsto (fun i => infoN_56e D (φ i) D.η0) atTop (𝓝 Γ) →
        ∀ (k : ℕ) (ηs : Fin k → P3Vec r), (∀ j, ηs j ∈ H) → TendstoInDistribution
          (fun i y => scoreLikVec (dataZ_56e D (φ i) D.η0 (fieldEval (x (φ i)) y)).ofLp
            (fun j => dataL_56e D (φ i) 0 (ηs j) (fieldEval (x (φ i)) y))) atTop
          (fun p => scoreLikVec p.2.ofLp fun j => limL_56e Dd (μ D.η0) (μ (ηs j)) fun t => p.1 t)
          (fun _ => gaussianField (μ D.η0)) ((gaussianField (μ D.η0)).prod (multivariateGaussian 0 Γ))) ∧
    -- (iii)
    ((∀ η ∈ H, RevR.LkNuisU D R η) → ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), Tendsto φ atTop atTop →
        Tendsto (fun i => infoN_56e D (φ i) D.η0) atTop (𝓝 Γ) → Γ.PosDef ∧
        ExperimentsConverge_56e (I := P3Vec q × H) (fun i p => D.law (φ i) p.1 p.2)
          (fun p => (multivariateGaussian p.1 Γ⁻¹).prod (fieldOn_56e Dd (μ p.2)))) ∧
    -- (iv) from (d1), (d3), unbounded symbols
    (IsCompact H → ∀ (H₁ : Set (P3Vec r)), IsClosed H₁ → H₁ ⊆ H → H₁.Nonempty →
      ∀ (U : ℕ → Set (P3Vec q)) (uh : ℕ → (E → ℝ) → P3Vec q) (eh : ℕ → (E → ℝ) → P3Vec r),
      Tendsto (fun n => gaussianField (μ D.η0) {y | ¬ (uh n y ∈ U n ∧ eh n y ∈ H₁ ∧ ∀ u ∈ U n, ∀ η ∈ H₁,
          dataL_56e D n u η (fieldEval (x n) y) ≤ dataL_56e D n (uh n y) (eh n y) (fieldEval (x n) y))})
          atTop (𝓝 0) →
      TendstoInMeasure (gaussianField (μ D.η0))
          (fun n y => uh n y - P3act (infoN_56e D n D.η0)⁻¹ (dataZ_56e D n D.η0 (fieldEval (x n) y))) atTop 0 →
      (∀ T ε : ℝ, 0 < ε → Tendsto (fun n => gaussianField (μ D.η0) {y | ∃ u : P3Vec q, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
          ε ≤ |dataL_56e D n u η (fieldEval (x n) y) - dataL_56e D n 0 η (fieldEval (x n) y) -
          (inner ℝ u (dataZ_56e D n D.η0 (fieldEval (x n) y)) - P3qf (infoN_56e D n D.η0) u / 2)|}) atTop (𝓝 0)) →
      LipInProb (Ω := fun _ => E → ℝ) (fun _ => gaussianField (μ D.η0))
        (fun n η y => dataL_56e D n 0 η (fieldEval (x n) y)) H →
      FieldArgmax_56e D μ x Dd H H₁ uh eh) ∧
    -- (iv) from the hypotheses of (d), symbols bounded for each `n`; maximisation over any `U'ₙ ⊇ Uₙ`
    (LkLocal_56e D R V → ∀ (𝒰 U U' : ℕ → Set (P3Vec q)) (H₁ : Set (P3Vec r)), LkGlobal_56e D R 𝒰 U H H₁ →
      (∀ n, U n ⊆ U' n) → ∀ (uh : ℕ → (E → ℝ) → P3Vec q) (eh : ℕ → (E → ℝ) → P3Vec r),
        Tendsto (fun n => gaussianField (μ D.η0) {y | ¬ (uh n y ∈ U n ∧ eh n y ∈ H₁ ∧ ∀ u ∈ U' n, ∀ η ∈ H₁,
          dataL_56e D n u η (fieldEval (x n) y) ≤ dataL_56e D n (uh n y) (eh n y) (fieldEval (x n) y))})
          atTop (𝓝 0) →
        TendstoInMeasure (gaussianField (μ D.η0))
          (fun n y => uh n y - P3act (infoN_56e D n D.η0)⁻¹ (dataZ_56e D n D.η0 (fieldEval (x n) y))) atTop 0 ∧
        FieldArgmax_56e D μ x Dd H H₁ uh eh) := by
  obtain ⟨h1, -, -, h4⟩ := thm_lk_field_paper_56e (X := X) D μ x hcov hD h0H hequiv
  refine ⟨h1, fun R V h => ?_⟩
  obtain ⟨a, b, c⟩ := RevR.lk_field_unbounded D μ x hcov hD h0H hequiv R V h
  exact ⟨a, b, c, fun hb 𝒰 U U' H₁ hG hU uh eh hm => h4 R V 𝒰 U U' H₁ hb hG hU uh eh hm⟩

end MLEJets.Bridge
