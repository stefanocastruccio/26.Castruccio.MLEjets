import Mathlib
import MLEJets.Bridge.CorQuadStratConditional_53i

/-!
# The limit of the quadrature estimator for any jet, both designs

Main-text `cor:quad`, first sentence: "the quadrature estimator has the limit of Theorem 3 ... with this `N`" — for
any jet (any `J`, orders `0 = γ₀ < … ≤ d/2`), not only the `J = 1` case of (a).

* **`quad_limit_designI_53i`**: design (I), `n` i.i.d. points (`DesignI`), `h = n^{-1/d}`, `0 < a < a_iid`;
* **`quad_limit_strat_53i`**: design (II), the stratified design on `stratLaw_53i`, `0 < a < a_strat`.

Both are `prop:quad`(a) for the concrete estimator (`prop_quad_a_*_contPath_53b`) with the coupling discharged
(`coupling_designI_53e`, `coupling_strat_53i`). No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology ComplexConjugate NNReal

namespace MLEJets.StratInfoR53i

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e AsymptoticStats.RandomDesign

variable {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The limit of the quadrature estimator, design (I), any jet.** -/
theorem quad_limit_designI_53i {J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {ρ : Measure (Freq d)} [IsProbabilityMeasure ρ] {p : Freq d → ℝ≥0} {p₀ : ℝ}
    (hD : DesignI volume ρ p χ p₀)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aIid β d) :
    TendstoInDistribution (fun (n : ℕ) ω => MLEJets.Quad.sqrtDiag
        (contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
          (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω) - MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • Z ω)
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) P' ∧
    HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P' := by
  have hχm : Measurable χ := hχ.smooth.continuous.measurable
  have hX : ∀ k, AEStronglyMeasurable
      (fun ω : (Freq d → ℝ) × (ℕ → Freq d) => pathCoeff_52s volume χ Y' (freqPt L k) ω.1)
      ((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) := fun k =>
    ((stronglyMeasurable_pathCoeff_53e hYcont hm hχm (freqPt L k)).comp_measurable
      measurable_fst).aestronglyMeasurable
  exact prop_quad_a_iid_contPath_53b HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYcont hm hmod
    (Measure.infinitePi fun _ : ℕ => ρ)
    (fun n => aemeasurable_quadMuHat_53e _ _ hX fun k _ =>
      (measurable_quadErrI_53e hYcont hm hD.meas hχm n (freqPt L k)).aestronglyMeasurable)
    hZ ha0 ha (tendsto_hIid_53e hd) (fun _ _ => 0) (fun _ _ _ => le_rfl)
    ⟨0, Eventually.of_forall fun _ _ _ => by simp⟩ (fun _ => 0) (fun _ => le_rfl)
    ⟨0, Eventually.of_forall fun _ => by simp⟩
    (fun _ => coupling_designI_53e HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYcont hm hmod hD ha0 ha)

set_option maxHeartbeats 4000000 in
/-- **The limit of the quadrature estimator, design (II), any jet** (stratified design on `stratLaw_53i`). -/
theorem quad_limit_strat_53i {J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {D : Set (Freq d)} (hDb : Bornology.IsBounded D) (hsupp : tsupport χ ⊆ interior D)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (hhpos : ∀ i, 0 < h i)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aStrat β d) :
    TendstoInDistribution (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
          (fun k => quadErrII_53i (D := D) (hs := h) i Y' χ (freqPt L k)) (cutoff_53b a (h i)) ω) -
          MLEJets.Quad.vartheta (toLp 2 μ))) l
      (fun ω => (μ 0)⁻¹ • Z ω) (fun _ => (gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h)) P' ∧
    HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P' := by
  have hχm : Measurable χ := hχ.smooth.continuous.measurable
  have hX : ∀ k, AEStronglyMeasurable
      (fun ω : (Freq d → ℝ) × StratSpace_53i D h => pathCoeff_52s volume χ Y' (freqPt L k) ω.1)
      ((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h)) := fun k =>
    ((stronglyMeasurable_pathCoeff_53e hYcont hm hχm (freqPt L k)).comp_measurable
      measurable_fst).aestronglyMeasurable
  exact prop_quad_a_strat_contPath_53b HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYcont hm hmod
    (stratLaw_53i D h)
    (fun i => aemeasurable_quadMuHat_53e _ _ hX fun k _ =>
      (measurable_quadErrII_53i hYcont hm hχm i (freqPt L k)).aestronglyMeasurable)
    hZ ha0 ha hh (δ := fun _ => 0) (fun _ => le_rfl) ⟨0, Eventually.of_forall fun _ => by simp⟩
    (fun _ _ => 0) (fun _ _ _ => le_rfl) ⟨0, Eventually.of_forall fun _ _ _ => by simp⟩
    (fun _ => 0) (fun _ => le_rfl) ⟨0, Eventually.of_forall fun _ => by simp⟩
    (fun _ => coupling_strat_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYcont hm hmod hDb hsupp
      hh hhpos ha0 ha)

end MLEJets.StratInfoR53i
