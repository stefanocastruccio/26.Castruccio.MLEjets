import Mathlib
import MLEJets.Bridge.QuadleakIContPath_53e
import GaussianLean.Moments.GaussianProductBound

/-!
# Design (I): square integrability of `E_k` and `X_kE_k` on `field × design`

The two integrability inputs of `lem:quadcoup` (`hEi`, `hXEi`) for the concrete design-(I) errors
`E_k = X^T_k - X_k` (`quadErrI_53e`) on `field × ρ^{⊗ℕ}`:

* `integrable_quadErrI_sq_53e`: `E|E_k|² < ∞` (sections: the design mean is in `L²(ρ^{⊗n})`; marginal: the conditional
  variance `n⁻¹(∫χ²Y²/p - |X_k|²)` is integrable);
* `integrable_pathCoeff_mul_quadErrI_sq_53e`: `E|X_kE_k|² < ∞` (the marginal is `n⁻¹(|X_k|²∫χ²Y²/p - |X_k|⁴)`;
  `E Y_t²|X_k|² ≤ 3σ_Y²v_k` and Tonelli for the first term, the fourth-moment bound for the second).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric
open scoped Topology ComplexConjugate NNReal InnerProductSpace

namespace MLEJets.QuadCoupR53e

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b

variable {d : ℕ} {f χ : Freq d → ℝ} [IsFiniteMeasure (specMeasure_52s f)]
  {Y' : Freq d → (Freq d → ℝ) → ℝ} {ρ : Measure (Freq d)} [IsProbabilityMeasure ρ] {p : Freq d → ℝ≥0}
  {p₀ : ℝ}

/-- Transport of integrability from `field × ρ^{⊗n}` to `field × ρ^{⊗ℕ}` along the first `n` points. -/
lemma integrable_firstN_53e (n : ℕ) {g : (Freq d → ℝ) × (Fin n → Freq d) → ℝ}
    (hg : Integrable g ((gaussianField (specMeasure_52s f)).prod (Measure.pi fun _ : Fin n => ρ))) :
    Integrable (fun ω : (Freq d → ℝ) × (ℕ → Freq d) => g (ω.1, firstN_53e n ω.2))
      ((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) := by
  have hmp : MeasurePreserving (firstN_53e (E := Freq d) n) (Measure.infinitePi fun _ : ℕ => ρ)
      (Measure.pi fun _ : Fin n => ρ) := ⟨measurable_firstN_53e n, infinitePi_map_firstN_53e ρ n⟩
  exact (((MeasurePreserving.id _).prod hmp).integrable_comp hg.aestronglyMeasurable).2 hg

/-- For a fixed field path, the design-(I) error is in `L²(ρ^{⊗n})`. -/
lemma memLp_quadErrI_section_53e (hD : DesignI volume ρ p χ p₀) (hYcont : ∀ ω, Continuous fun t => Y' t ω)
    (n : ℕ) (x : Freq d) (ω : Freq d → ℝ) :
    MemLp (fun θ => quadCoeffI n p Y' χ x ω θ - pathX volume Y' χ x ω) 2 (Measure.pi fun _ : Fin n => ρ) := by
  have hh : Continuous fun t => ew x t * (Y' t ω : ℂ) :=
    (continuous_ew x).mul (Complex.continuous_ofReal.comp (hYcont ω))
  set G : Freq d → ℂ := fun t => ((χ t / p t : ℝ) : ℂ) * ew x t * (Y' t ω : ℂ) with hG
  have hg : MemLp G 2 ρ := by
    have h0 := hD.memLp hh
    have he : (fun t => ((χ t / p t : ℝ) : ℂ) * (ew x t * (Y' t ω : ℂ))) = G := by
      funext t; simp only [hG, mul_assoc]
    rwa [he] at h0
  have hs : MemLp (fun θ : Fin n → Freq d => ∑ i, G (θ i)) 2 (Measure.pi fun _ : Fin n => ρ) :=
    memLp_finsetSum _ fun i _ => memLp_comp_eval (fun _ : Fin n => ρ) i hg
  exact (hs.const_mul ((n : ℂ)⁻¹)).sub (memLp_const _)

omit [IsFiniteMeasure (specMeasure_52s f)] [IsProbabilityMeasure ρ] in
lemma measurable_quadErr_uncurry_53e (hD : DesignI volume ρ p χ p₀) (hYcont : ∀ ω, Continuous fun t => Y' t ω)
    (hm : ∀ t, Measurable (Y' t)) (n : ℕ) (x : Freq d) :
    Measurable (fun q : (Freq d → ℝ) × (Fin n → Freq d) => quadCoeffI n p Y' χ x q.1 q.2 - pathX volume Y' χ x q.1) :=
  (measurable_uncurry_quadCoeffI_53e hYcont hm hD.meas hD.cont.measurable n x).sub
    ((stronglyMeasurable_pathCoeff_53e hYcont hm hD.cont.measurable x).measurable.comp measurable_fst)

/-- **`E|E_k|² < ∞`** on `field × ρ^{⊗ℕ}` (design (I)). -/
theorem integrable_quadErrI_sq_53e (hD : DesignI volume ρ p χ p₀) {n : ℕ} (hn : 0 < n)
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) (x : Freq d) :
    Integrable (fun ω => ‖quadErrI_53e n p Y' χ x ω‖ ^ 2)
      ((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) := by
  have hY := isContMod_53e hYcont hm hmod
  have hχi : Integrable χ volume := hD.cont.integrable_of_hasCompactSupport hD.supp
  set g : (Freq d → ℝ) × (Fin n → Freq d) → ℝ := fun q =>
    ‖quadCoeffI n p Y' χ x q.1 q.2 - pathX volume Y' χ x q.1‖ ^ 2
  have hgm : Measurable g := (measurable_quadErr_uncurry_53e hD hYcont hm n x).norm.pow_const 2
  refine integrable_firstN_53e (g := g) n ?_
  refine (integrable_prod_iff hgm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun ω => ?_, ?_⟩
  · have := memLp_quadErrI_section_53e hD hYcont n x ω
    exact (memLp_two_iff_integrable_sq_norm this.aestronglyMeasurable).1 this
  · have hcv : ∀ ω, ∫ θ, ‖g (ω, θ)‖ ∂(Measure.pi fun _ : Fin n => ρ) =
        (n : ℝ)⁻¹ * ((∫ t, χ t ^ 2 / p t * Y' t ω ^ 2) - ‖pathX volume Y' χ x ω‖ ^ 2) := fun ω => by
      simp only [g, norm_pow, norm_norm]
      rw [quadleakI_condVar hY hD hn x ω]
      have : ∫ t, χ t ^ 2 * Y' t ω ^ 2 / p t = ∫ t, χ t ^ 2 / p t * Y' t ω ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun t => by simp only; ring)
      rw [this]
    have hw := hY.integral_weight (ν := volume) hD.integrable_weight
      ((hD.cont.measurable.pow_const 2).div hD.measurable_p)
    have hB := (hY.gaussC_pathX (ν := volume) hχi x).integrable_normSq
    exact ((hw.1.sub hB).const_mul ((n : ℝ)⁻¹)).congr (Eventually.of_forall fun ω => (hcv ω).symm)

/-- `E|z|²|w|² < ∞` for complex Gaussian `z`, `w` of the field. -/
lemma integrable_normSq_mul_normSq_53e {z w : (Freq d → ℝ) → ℂ} (hz : GaussC (specMeasure_52s f) z)
    (hw : GaussC (specMeasure_52s f) w) :
    Integrable (fun ω => ‖z ω‖ ^ 2 * ‖w ω‖ ^ 2) (gaussianField (specMeasure_52s f)) := by
  have hn : (fun ω => ‖z ω‖ ^ 2 * ‖w ω‖ ^ 2) =
      fun ω => (z ω).re ^ 2 * ‖w ω‖ ^ 2 + (z ω).im ^ 2 * ‖w ω‖ ^ 2 := by
    funext ω; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hn]
  exact (integrable_sq_mul_normSq hS_gauss hz.1 hw.1 hw.2).add
    (integrable_sq_mul_normSq hS_gauss hz.2 hw.1 hw.2)

/-- **`E|X_kE_k|² < ∞`** on `field × ρ^{⊗ℕ}` (design (I)). -/
theorem integrable_pathCoeff_mul_quadErrI_sq_53e (hD : DesignI volume ρ p χ p₀) {n : ℕ} (hn : 0 < n)
    (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) (x : Freq d) :
    Integrable (fun ω => ‖pathCoeff_52s volume χ Y' x ω.1 * quadErrI_53e n p Y' χ x ω‖ ^ 2)
      ((gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) := by
  have hY := isContMod_53e hYcont hm hmod
  have hχi : Integrable χ volume := hD.cont.integrable_of_hasCompactSupport hD.supp
  set X : (Freq d → ℝ) → ℂ := pathX volume Y' χ x with hX
  have hXm : Measurable X := (stronglyMeasurable_pathCoeff_53e hYcont hm hD.cont.measurable x).measurable
  have hGC : GaussC (specMeasure_52s f) X := hY.gaussC_pathX hχi x
  set g : (Freq d → ℝ) × (Fin n → Freq d) → ℝ := fun q =>
    ‖X q.1 * (quadCoeffI n p Y' χ x q.1 q.2 - X q.1)‖ ^ 2
  have hgm : Measurable g :=
    ((hXm.comp measurable_fst).mul (measurable_quadErr_uncurry_53e hD hYcont hm n x)).norm.pow_const 2
  refine integrable_firstN_53e (g := g) n ?_
  refine (integrable_prod_iff hgm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun ω => ?_, ?_⟩
  · have := memLp_quadErrI_section_53e hD hYcont n x ω
    have h2 := ((memLp_two_iff_integrable_sq_norm this.aestronglyMeasurable).1 this).const_mul (‖X ω‖ ^ 2)
    refine h2.congr (Eventually.of_forall fun θ => ?_)
    simp only [g, norm_mul, mul_pow, hX]
  · have hcv : ∀ ω, ∫ θ, ‖g (ω, θ)‖ ∂(Measure.pi fun _ : Fin n => ρ) =
        (n : ℝ)⁻¹ * (‖X ω‖ ^ 2 * (∫ t, χ t ^ 2 / p t * Y' t ω ^ 2) - ‖X ω‖ ^ 2 * ‖X ω‖ ^ 2) := fun ω => by
      simp only [g, norm_pow, norm_norm, norm_mul, mul_pow]
      rw [integral_const_mul, quadleakI_condVar hY hD hn x ω]
      have : ∫ t, χ t ^ 2 * Y' t ω ^ 2 / p t = ∫ t, χ t ^ 2 / p t * Y' t ω ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun t => by simp only; ring)
      rw [this]; ring
    -- `|X|²∫ wY²` by Tonelli on `field × volume`
    set w : Freq d → ℝ := fun t => χ t ^ 2 / p t
    have hwm : Measurable w := (hD.cont.measurable.pow_const 2).div hD.measurable_p
    have hw0 : ∀ t, 0 ≤ w t := fun t => div_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)
    set F : (Freq d → ℝ) × Freq d → ℝ := fun q => w q.2 * (Y' q.2 q.1 ^ 2 * ‖X q.1‖ ^ 2)
    have hFm : Measurable F :=
      (hwm.comp measurable_snd).mul ((hY.measurable_uncurry.pow_const 2).mul
        ((hXm.comp measurable_fst).norm.pow_const 2))
    set σ2 := spectralCov (specMeasure_52s f) 0
    set V := ∫ ω, ‖X ω‖ ^ 2 ∂(gaussianField (specMeasure_52s f))
    have hFi : Integrable F ((gaussianField (specMeasure_52s f)).prod volume) := by
      refine (integrable_prod_iff' hFm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun t => ?_, ?_⟩
      · exact (integrable_sq_mul_normSq hS_gauss (hY.inGauss t) hGC.1 hGC.2).const_mul (w t)
      · refine (hD.integrable_weight.mul_const (3 * (σ2 * V))).mono'
          (hFm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
          (Eventually.of_forall fun t => ?_)
        have hnn : ∀ ω, ‖F (ω, t)‖ = w t * (Y' t ω ^ 2 * ‖X ω‖ ^ 2) := fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 t) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
        simp_rw [hnn]
        rw [integral_const_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 t)
          (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
        refine mul_le_mul_of_nonneg_left ?_ (hw0 t)
        have := integral_sq_mul_normSq_le hS_gauss (hY.inGauss t) hGC.1 hGC.2
        rwa [hY.integral_sq t] at this
    have hA : Integrable (fun ω => ‖X ω‖ ^ 2 * ∫ t, χ t ^ 2 / p t * Y' t ω ^ 2)
        (gaussianField (specMeasure_52s f)) := by
      refine hFi.integral_prod_left.congr (Eventually.of_forall fun ω => ?_)
      simp only [F, w]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => by simp only; ring)
    exact ((hA.sub (integrable_normSq_mul_normSq_53e hGC hGC)).const_mul ((n : ℝ)⁻¹)).congr
      (Eventually.of_forall fun ω => (hcv ω).symm)

end MLEJets.QuadCoupR53e
