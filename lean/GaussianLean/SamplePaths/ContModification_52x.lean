import Mathlib
import GaussianLean.SamplePaths.KolmogorovChentsov
import GaussianLean.Quadrature.DeltaRate
import GaussianLean.Fourier.ContPathCLTAssA_52s

/-!
# Existence of a continuous modification of the field with spectral density `f ≲ (1+|ω|)^{-s}`, `s > d`

Companion paper, `thm:clt`: the data are the path of `Y` on `D`, which presupposes a continuous version of `Y`.
The theorems/52x take a continuous modification `Y'` of the library's field
`gaussianField (specMeasure_52s f)` as a hypothesis (`hcont`, `hm`, `hmod`); here it is constructed, under the decay
`f(ω) ≤ C(1+|ω|)^{-s}` with `s > d` alone (Assumption A gives `s = 2β > d`).

Proof: `2(c(0) - c(x)) = ∫ 2(1 - cos⟨ω,x⟩) f(ω)dω ≤ ∫ min(4, |ω|²|x|²) f(ω)dω ≤ C' |x|^{s'-d}` with
`s' = min(s, d+1) ∈ (d, d+2)` (`deltaRate_lt` of the library), and the library's Kolmogorov–Chentsov theorem
(`exists_continuous_modification_gaussianField`).

* `two_sub_two_cos_le_52x`, `deltaRate_spec_52x`, **`exists_contMod_specMeasure_52x`**.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace GaussianLean.ContPathR52x

open GaussianLean.ContPathR52s

variable {d : ℕ}

/-- `2(1 - cos⟨ω,x⟩) ≤ min(4, |ω|²|x|²)`. -/
lemma two_sub_two_cos_le_52x {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ω x : E) :
    2 * (1 - Real.cos ⟪ω, x⟫) ≤ min 4 (‖ω‖ ^ 2 * ‖x‖ ^ 2) := by
  refine le_min ?_ ?_
  · nlinarith [Real.neg_one_le_cos ⟪ω, x⟫]
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := ⟪ω, x⟫)
    have h2 : ⟪ω, x⟫ ^ 2 ≤ (‖ω‖ * ‖x‖) ^ 2 := by
      have := abs_real_inner_le_norm ω x
      exact sq_le_sq' (by linarith [abs_le.1 this]) (abs_le.1 this).2
    nlinarith

/-- **The variogram bound**: `2(c(0) - c(x)) ≤ C'|x|^α`, `α = min(s,d+1) - d > 0`. -/
theorem deltaRate_spec_52x (hd : 0 < d) {f : Freq d → ℝ} {C s : ℝ} (hs : (d : ℝ) < s)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hf0 : ∀ ω, 0 ≤ f ω) (hf : Measurable f) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x : Freq d, 2 * (spectralCov (specMeasure_52s f) 0 - spectralCov (specMeasure_52s f) x) ≤
      C' * ‖x‖ ^ (min s ((d : ℝ) + 1) - d) := by
  have : Nontrivial (Freq d) := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    infer_instance
  have hfin : (Module.finrank ℝ (Freq d) : ℝ) = d := by simp
  set s' := min s ((d : ℝ) + 1)
  have hs' : (d : ℝ) < s' := lt_min hs (by linarith)
  have hs'2 : s' < (d : ℝ) + 2 := (min_le_right _ _).trans_lt (by linarith)
  have hC : 0 ≤ C := by
    have h := (hf0 0).trans (hup 0)
    exact nonneg_of_mul_nonneg_left h (rpow_pos_of_pos (by positivity) _)
  set g : Freq d → ℝ≥0 := fun ω => (f ω).toNNReal
  have hg : Measurable g := hf.real_toNNReal
  have hgf : ∀ ω, (g ω : ℝ) = f ω := fun ω => Real.coe_toNNReal _ (hf0 ω)
  have hgb : ∀ ω, (g ω : ℝ) ≤ C * (1 + ‖ω‖) ^ (-s') := fun ω => by
    rw [hgf]
    refine (hup ω).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith [min_le_left s ((d : ℝ) + 1)])
  have hpd : (Module.finrank ℝ (Freq d) : ℝ) < s' := by rw [hfin]; exact hs'
  have hpd2 : s' < (Module.finrank ℝ (Freq d) : ℝ) + 2 := by rw [hfin]; exact hs'2
  set C' := C * ∫ u, deltaProfile (E := Freq d) s' u
  have hC' : 0 ≤ C' := mul_nonneg hC (integral_nonneg fun u => deltaProfile_nonneg _ _)
  refine ⟨C', hC', fun x => ?_⟩
  have hfi : Integrable (fun ω : Freq d => f ω) := by
    refine ((integrable_one_add_norm hpd).const_mul C).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hf0 ω), ← hgf]; exact hgb ω
  have hrep : ∀ y : Freq d, spectralCov (specMeasure_52s f) y = ∫ ω, f ω * Real.cos ⟪ω, y⟫ := by
    intro y
    rw [spectralCov, specMeasure_52s, integral_withDensity_eq_integral_smul hg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [NNReal.smul_def, smul_eq_mul]
    rw [hgf]
  have hint : ∀ y : Freq d, Integrable (fun ω : Freq d => f ω * Real.cos ⟪ω, y⟫) := fun y =>
    hfi.mul_bdd (c := 1) ((Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hdiff : 2 * (spectralCov (specMeasure_52s f) 0 - spectralCov (specMeasure_52s f) x) =
      ∫ ω, (g ω : ℝ) * (2 * (1 - Real.cos ⟪ω, x⟫)) := by
    rw [hrep, hrep, ← integral_sub (hint 0) (hint x), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [inner_zero_right, Real.cos_zero, hgf]
    ring
  rcases eq_or_ne x 0 with rfl | hx
  · rw [sub_self, mul_zero, norm_zero, zero_rpow (by linarith), mul_zero]
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmono : ∫ ω, (g ω : ℝ) * (2 * (1 - Real.cos ⟪ω, x⟫)) ≤
      ∫ ω, (g ω : ℝ) * min 4 (‖ω‖ ^ 2 * ‖x‖ ^ 2) := by
    refine integral_mono ?_ (integrable_delta_weighted volume hpd hg hgb) fun ω =>
      mul_le_mul_of_nonneg_left (two_sub_two_cos_le_52x ω x) (NNReal.coe_nonneg _)
    refine ((hint 0).sub (hint x)).const_mul 2 |>.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, inner_zero_right, Real.cos_zero, hgf]
    ring
  rw [hdiff]
  refine hmono.trans ((deltaRate_lt volume hpd hpd2 hC hg hgb hr).trans (le_of_eq ?_))
  rw [hfin]

/-- **Existence of a continuous modification** of the Gaussian field with spectral density `f`,
`0 ≤ f(ω) ≤ C(1+|ω|)^{-s}`, `s > d` (P17). The finiteness instance is `isFiniteMeasure_specMeasure_52s`. -/
theorem exists_contMod_specMeasure_52x (hd : 0 < d) {f : Freq d → ℝ} {C s : ℝ} (hs : (d : ℝ) < s)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hf0 : ∀ ω, 0 ≤ f ω) (hf : Measurable f)
    [IsFiniteMeasure (specMeasure_52s f)] :
    ∃ Y' : Freq d → (Freq d → ℝ) → ℝ, (∀ ω, Continuous fun t => Y' t ω) ∧ (∀ t, Measurable (Y' t)) ∧
      ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t := by
  obtain ⟨C', hC', hK⟩ := deltaRate_spec_52x hd hs hup hf0 hf
  exact exists_continuous_modification_gaussianField (specMeasure_52s f) hC'
    (sub_pos.2 (lt_min hs (by linarith))) hK

end GaussianLean.ContPathR52x
