import Mathlib
import MLEJets.Bridge.CorQuadDesignI_53e
import MLEJets.QuadLimit

/-!
# `cor:quad`, design (I): the coupling, and "also conditionally on the design"

Main-text `cor:quad`: "the quadrature estimator has the limit of Theorem 3 ... also conditionally on the design".
Proof of `prop:quad`(a): `μ̂_N` does not depend on the design, and `P(|D_N^{1/2}(μ̂^T_N - μ̂_N)| > ε | T) → 0` in
probability, its expectation tending to zero (`MLEJets.Quad.quad_a_conditional`).

* **`coupling_designI_53e`**: `D_N^{1/2}(μ̂^T_N - μ̂_N) → 0` in probability on `field × ρ^{⊗ℕ}` (design (I), all
  inputs of `lem:quadcoup`/`lem:quadleak` discharged);
* `measurable_quadMuHat_53e`, `measurable_contMuHat_53e`: measurability (needed for conditional probabilities);
* **`cor_quad_conditional_designI_53e`**: for every `ε > 0`, the conditional probability given the design
  `P_Y{y : ‖D_N^{1/2}(μ̂^T_N - μ̂_N)(y, T)‖ ≥ ε}` tends to `0` in probability over the design `T ∼ ρ^{⊗ℕ}`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics
open scoped Topology ComplexConjugate NNReal

namespace MLEJets.QuadCoupR53e

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e

variable {d : ℕ}

/-- The quadrature estimator is measurable when the errors are. -/
lemma measurable_quadMuHat_53e {J : ℕ} {b : Fin (J + 1) → Freq d → ℝ} {χ : Freq d → ℝ} {L K₀ : ℝ}
    {Y' : Freq d → (Freq d → ℝ) → ℝ} {Ωd : Type*} [MeasurableSpace Ωd]
    (Ek : (Fin d → ℤ) → (Freq d → ℝ) × Ωd → ℂ) (N : ℕ)
    (hX : ∀ k, Measurable (fun ω : (Freq d → ℝ) × Ωd => pathCoeff_52s volume χ Y' (freqPt L k) ω.1))
    (hE : ∀ k, Measurable (Ek k)) :
    Measurable (quadMuHat_53e b χ L K₀ Y' Ek N) := by
  have hsum : Measurable (fun ω => ∑ k ∈ KN_52s d L K₀ N,
      (Complex.normSq (pathCoeff_52s volume χ Y' (freqPt L k) ω.1 + Ek k ω) / contB0_52s (b 0) χ (2 * π / L) k) •
        contReg_52s b χ (2 * π / L) k) :=
    Finset.measurable_sum _ fun k _ =>
      ((Complex.continuous_normSq.div_const _).smul continuous_const).measurable.comp ((hX k).add (hE k))
  exact ((PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec continuous_id)).measurable.comp hsum

/-- The continuous-path estimator is a measurable function of the field path. -/
lemma measurable_contMuHat_53e {J : ℕ} {b : Fin (J + 1) → Freq d → ℝ} {χ : Freq d → ℝ} {L K₀ : ℝ}
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (N : ℕ)
    (hX : ∀ k, Measurable (fun ω : Freq d → ℝ => pathCoeff_52s volume χ Y' (freqPt L k) ω)) :
    Measurable (contMuHat_53b b χ L K₀ Y' N) := by
  have hsum : Measurable (fun ω => ∑ k ∈ KN_52s d L K₀ N,
      (Complex.normSq (pathCoeff_52s volume χ Y' (freqPt L k) ω) / contB0_52s (b 0) χ (2 * π / L) k) •
        contReg_52s b χ (2 * π / L) k) :=
    Finset.measurable_sum _ fun k _ =>
      ((Complex.continuous_normSq.div_const _).smul continuous_const).measurable.comp (hX k)
  exact ((PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec continuous_id)).measurable.comp hsum

/-- **The coupling, design (I)**: `D_N^{1/2}(μ̂^T_N - μ̂_N) → 0` in probability on `field × ρ^{⊗ℕ}`,
`h = n^{-1/d}`, `N = h^{-a}`, `0 < a < a_iid`. -/
theorem coupling_designI_53e {J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {ρ : Measure (Freq d)} [IsProbabilityMeasure ρ] {p : Freq d → ℝ≥0} {p₀ : ℝ}
    (hD : DesignI volume ρ p χ p₀) {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aIid β d) :
    AsymptoticStats.TendstoInProb
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) atTop
      (fun (n : ℕ) ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
            (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω -
          contMuHat_53b b χ L K₀ Y' (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω.1)) 0 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 ≤ β := by linarith
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hχc : Continuous χ := hχ.smooth.continuous
  have hχi : Integrable χ volume := hχc.integrable_of_hasCompactSupport hχ.compact
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  obtain ⟨cf, Cf, hcf, hfb⟩ := HAB.asymp
  obtain ⟨G, hG0, hG⟩ := schur_pathCoeff_53e hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) hβ HAB.meas heven
    hχC hsC hχ0' hχi hχc.measurable hYcont hm hmod hL
  set σ2 := spectralCov (specMeasure_52s f) 0
  have hσ : 0 ≤ σ2 := by
    simp only [σ2, spectralCov, inner_zero_right, Real.cos_zero]
    exact integral_nonneg fun _ => zero_le_one
  have hw : 0 ≤ ∫ t, χ t ^ 2 / p t := integral_nonneg fun t => div_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_gt_atTop 0
  have hh := tendsto_hIid_53e hd
  set h : ℕ → ℝ := fun n => (n : ℝ) ^ (-(1 / (d : ℝ)))
  have H := step2GenHyp_cont_53b HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hL hK
  have hφ := cutoff_tendsto_53b ha0 hh
  have hDlow : ∀ j, ∃ c > 0, ∀ᶠ n in atTop, c * (h n ^ (-a)) ^ ((d : ℝ) - 2 * γ j) ≤
      contD_53b b χ L K₀ (cutoff_53b a (h n)) j := fun j =>
    diag_lower_rpow_53b H hφ ((cutoff_bounds_53b ha0 hh).mono fun i hi => ⟨hi.1, hi.2.1⟩) j
  have hcoup := hcoup_contPath_53e HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hχi hχc.measurable hL hK heven
    hYcont hm hmod (Measure.infinitePi fun _ : ℕ => ρ) ha0 hh
    (fun N k => quadErrI_53e N p Y' χ (freqPt L k))
    (fun N => 3 * σ2 * G * (N : ℝ)⁻¹ * ∫ t, χ t ^ 2 / p t)
    (Eventually.of_forall fun N k _ =>
      (measurable_quadErrI_53e hYcont hm hD.meas hχc.measurable N (freqPt L k)).aestronglyMeasurable)
    (hpos.mono fun N hN k _ => integrable_quadErrI_sq_53e hD hN hYcont hm hmod (freqPt L k))
    (hpos.mono fun N hN k _ => integrable_pathCoeff_mul_quadErrI_sq_53e hD hN hYcont hm hmod (freqPt L k))
    (Eventually.of_forall fun N => by positivity)
    (hpos.mono fun N hN c => quadErrI_cross_53e hD hN hYcont hm hmod hL _ c hG0 (hG _))
    (fun N k => ∫ ω, ‖quadErrI_53e N p Y' χ (freqPt L k) ω‖ ^ 2
      ∂((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))) (fun _ _ => rfl)
  refine hcoup fun j => MLEJets.Quad.quadcoup_conditions_iid (γ := γ j)
    (D := fun n => contD_53b b χ L K₀ (cutoff_53b a (h n)) j) (by exact_mod_cast hd) hβd (HV.gamma_nonneg j)
    (hγle j) ha0 ha hh (fun n => rfl) (fun n => KN_52s d L K₀ (cutoff_53b a (h n))) (fun k => ‖freqPt L k‖)
    (fun _ _ _ => norm_nonneg _) (hsum_KN_53b ha0 hh hL _ fun _ => subset_rfl) (hDlow j) _
    (fun n k _ => integral_nonneg fun _ => sq_nonneg _)
    ⟨σ2 * ∫ t, χ t ^ 2 / p t, hpos.mono fun N hN k _ => by
      rw [hIid_pow_53e hd N]
      have := integral_quadErrI_sq_le_53e hD hN hYcont hm hmod (freqPt L k)
      linarith⟩
    (fun N => by positivity)
    ⟨3 * σ2 * G * ∫ t, χ t ^ 2 / p t, hpos.mono fun N hN => by
      rw [hIid_pow_53e hd N]
      exact le_of_eq (by ring)⟩

/-- `W_N = D_N^{1/2}(μ̂^T_N - μ̂_N)` for design (I) with `n` points, `h = n^{-1/d}`, `N = h^{-a}`. -/
noncomputable def quadDiffI_53e {J : ℕ} (b : Fin (J + 1) → Freq d → ℝ) (χ : Freq d → ℝ) (L K₀ : ℝ)
    (Y' : Freq d → (Freq d → ℝ) → ℝ) (p : Freq d → ℝ≥0) (a : ℝ) (n : ℕ)
    (ω : (Freq d → ℝ) × (ℕ → Freq d)) : EuclideanSpace ℝ (Fin (J + 1)) :=
  MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))))
    (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
        (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω -
      contMuHat_53b b χ L K₀ Y' (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω.1)

lemma measurable_quadDiffI_53e {J : ℕ} {b : Fin (J + 1) → Freq d → ℝ} {χ : Freq d → ℝ} {L K₀ : ℝ}
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    {p : Freq d → ℝ≥0} (hp : Measurable p) (hχm : Measurable χ) (a : ℝ) (n : ℕ) :
    Measurable (quadDiffI_53e b χ L K₀ Y' p a n) := by
  have hXm : ∀ x, Measurable fun ω : Freq d → ℝ => pathCoeff_52s volume χ Y' x ω := fun x =>
    (stronglyMeasurable_pathCoeff_53e hYcont hm hχm x).measurable
  exact (MLEJets.Quad.sqrtDiag _).continuous.measurable.comp
    ((measurable_quadMuHat_53e _ _ (fun k => (hXm _).comp measurable_fst)
      (fun k => (measurable_quadErrI_53e hYcont hm hp hχm n (freqPt L k)).measurable)).sub
      ((measurable_contMuHat_53e _ (fun k => hXm _)).comp measurable_fst))

/-- **"Also conditionally on the design"**, design (I): for every `ε > 0`,
`P(‖D_N^{1/2}(μ̂^T_N - μ̂_N)‖ ≥ ε | T) → 0` in probability over the design `T ∼ ρ^{⊗ℕ}` (`quadDiffI_53e`). Together
with `cor_quad_a_designI_53e` (where `μ̂_N` does not depend on the design), the limit holds conditionally on the
design. -/
theorem cor_quad_conditional_designI_53e {J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {ρ : Measure (Freq d)} [IsProbabilityMeasure ρ] {p : Freq d → ℝ≥0} {p₀ : ℝ}
    (hD : DesignI volume ρ p χ p₀) {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aIid β d) :
    ∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
      (fun (n : ℕ) Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffI_53e b χ L K₀ Y' p a n (y, Θ)‖}).toReal) 0 := by
  have hχm : Measurable χ := hχ.smooth.continuous.measurable
  have hWm : ∀ n, Measurable (quadDiffI_53e b χ L K₀ Y' p a n) := fun n =>
    measurable_quadDiffI_53e hYcont hm hD.meas hχm a n
  have hcoup : AsymptoticStats.TendstoInProb
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) atTop
      (fun n => quadDiffI_53e b χ L K₀ Y' p a n) 0 :=
    coupling_designI_53e HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYcont hm hmod hD ha0 ha
  -- swap the factors: design first, field second
  have hcoup' : AsymptoticStats.TendstoInProb
      (fun _ => (Measure.infinitePi fun _ : ℕ => ρ).prod (gaussianField (specMeasure_52s f))) atTop
      (fun n (z : (ℕ → Freq d) × (Freq d → ℝ)) => quadDiffI_53e b χ L K₀ Y' p a n z.swap) 0 := by
    intro ε hε
    refine (hcoup ε hε).congr fun n => ?_
    have hs : MeasurableSet {z : (Freq d → ℝ) × (ℕ → Freq d) | ε ≤ ‖quadDiffI_53e b χ L K₀ Y' p a n z - 0‖} :=
      measurableSet_le measurable_const ((hWm n).sub measurable_const).norm
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hs]
    rfl
  have hWs : ∀ n, Measurable (fun z : (ℕ → Freq d) × (Freq d → ℝ) => quadDiffI_53e b χ L K₀ Y' p a n z.swap) :=
    fun n => (hWm n).comp measurable_swap
  have key := MLEJets.Quad.quad_a_conditional (fun _ => Measure.infinitePi fun _ : ℕ => ρ)
    (fun _ => gaussianField (specMeasure_52s f))
    (W := fun n (z : (ℕ → Freq d) × (Freq d → ℝ)) => quadDiffI_53e b χ L K₀ Y' p a n z.swap) hWs hcoup'
  intro ε hε
  exact key ε hε

end MLEJets.QuadCoupR53e
