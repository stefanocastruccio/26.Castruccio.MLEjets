import Mathlib
import GaussianLean.KarhunenLoeve.FieldDichotomy
import GaussianLean.Dichotomy.Reproducing
import GaussianLean.ComparisonOperator.Transport
import GaussianLean.GaussianFields.Comparable
/-!
# Spectral Feldman–Hájek: equivalence from a square-integrable relative difference of spectral densities

(Skorokhod–Yadrenko 1973, Theorem 4, in the comparable case.) Let `f` satisfy the power-law (ellipticity) bounds
`c(1+|ω|)^{-s} ≤ f ≤ C(1+|ω|)^{-s}`, let `f'` be comparable with `f` (`f' ≤ K f`, `f ≤ K' f'`), and let
`∫ (f'/f - 1)² dω < ∞`. Then for every **bounded** `U` the laws of the stationary Gaussian fields with spectral
densities `f'` and `f`, restricted to `σ_U = σ{Y(t) : t ∈ U}`, are equivalent.

Proof: the relative covariance operator `covOp` on `H_f(U)` is the transported compression `gaussOp` of
multiplication by `f'/f` (`eq_covOp_of_inner`, `inner_gaussOp_fieldL2_density`); its `‖· - I‖²_HS` equals that of the
compression `compOp` (`hsNormSq_gaussOp_sub_one`), which is at most `K_U ∫(f'/f - 1)²` for bounded `U`
(`hsNormSq_compOp_sub_one_le`: reproducing `C_c^∞` window and Peetre); then `fieldLaw_trim_equiv_of_isHilbertSchmidt`.

* `covOp_eq_gaussOp_density`, `isHilbertSchmidt_covOp_sub_one_of_relL2`, `fieldLaw_trim_equiv_of_relL2`;
* `fieldLaw_trim_equiv_of_powerLaw`: both densities with two-sided power bounds of the same order (comparability is
  then automatic).
-/

namespace GaussianLean

open MeasureTheory
open scoped InnerProductSpace NNReal ENNReal

set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [DecidableEq V] {f f' : V → ℝ}

/-- The relative covariance operator of two fields with densities `f, f'` (`f > 0`) is the transported compression of
multiplication by `f'/f`. -/
theorem covOp_eq_gaussOp_density (hfi : Integrable f) (hfpos : ∀ ω, 0 < f ω) (hf'i : Integrable f')
    (hf'0 : ∀ ω, 0 ≤ f' ω) [IsFiniteMeasure (spectralMeasure volume f)]
    [IsFiniteMeasure (spectralMeasure volume f')] {C C' : ℝ≥0}
    (h₁ : spectralMeasure volume f' ≤ C • spectralMeasure volume f)
    (h₂ : spectralMeasure volume f ≤ C' • spectralMeasure volume f')
    (hρ : AEStronglyMeasurable (fun ω => f' ω / f ω) (spectralMeasure volume f)) {B : ℝ}
    (hB : ∀ᵐ ω ∂(spectralMeasure volume f), |f' ω / f ω| ≤ B) (U : Set V) :
    covOp h₁ h₂ U = gaussOp (spectralMeasure volume f) hρ hB U :=
  (eq_covOp_of_inner h₁ h₂ U _ fun _ hs _ ht =>
    inner_gaussOp_fieldL2_density volume hfi hfpos hρ hB U hf'i hf'0 hs ht).symm

/-- **`𝒯 - I` is Hilbert–Schmidt on `H_f(U)`** for bounded `U`, when `f` has power-law bounds, `f'` is comparable with
`f` and `∫(f'/f - 1)² < ∞`. -/
theorem isHilbertSchmidt_covOp_sub_one_of_relL2 (hfm : Measurable f) (hfi : Integrable f) {c Cf s : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-s)) (hf'm : Measurable f') (hf'i : Integrable f')
    (hf'0 : ∀ ω, 0 ≤ f' ω) {K : ℝ≥0} (hK : ∀ ω, f' ω ≤ K * f ω)
    [IsFiniteMeasure (spectralMeasure volume f)] [IsFiniteMeasure (spectralMeasure volume f')] {C C' : ℝ≥0}
    (h₁ : spectralMeasure volume f' ≤ C • spectralMeasure volume f)
    (h₂ : spectralMeasure volume f ≤ C' • spectralMeasure volume f')
    (hL2 : ∫⁻ ω, ENNReal.ofReal ((f' ω / f ω - 1) ^ 2) < ⊤) {U : Set V} (hU : Bornology.IsBounded U) :
    IsHilbertSchmidt (covOp h₁ h₂ U - 1) := by
  have hfpos : ∀ ω, 0 < f ω := fun ω =>
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)) (hlow ω)
  have hρ : AEStronglyMeasurable (fun ω => f' ω / f ω) (spectralMeasure volume f) :=
    (hf'm.div hfm).aestronglyMeasurable
  have hB : ∀ᵐ ω ∂(spectralMeasure volume f), |f' ω / f ω| ≤ (K : ℝ) :=
    Filter.Eventually.of_forall fun ω => by
      rw [abs_of_nonneg (div_nonneg (hf'0 ω) (hfpos ω).le), div_le_iff₀ (hfpos ω)]
      exact hK ω
  obtain ⟨Kc, hKc⟩ := hsNormSq_compOp_sub_one_le hfm hfi hc hs hlow hup hf'm hρ hB hU
  rw [covOp_eq_gaussOp_density hfi hfpos hf'i hf'0 h₁ h₂ hρ hB U, IsHilbertSchmidt,
    hsNormSq_gaussOp_sub_one]
  exact lt_of_le_of_lt hKc (ENNReal.mul_lt_top ENNReal.coe_lt_top hL2)

/-- **Spectral Feldman–Hájek (Skorokhod–Yadrenko), comparable case**: power-law `f`, comparable `f'`,
`∫(f'/f - 1)² < ∞`, `U` bounded ⇒ the laws of the two fields on `σ_U` are equivalent. -/
theorem fieldLaw_trim_equiv_of_relL2 (hfm : Measurable f) (hfi : Integrable f) {c Cf s : ℝ}
    (hc : 0 < c) (hs : 0 ≤ s) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-s)) (hf'm : Measurable f') (hf'i : Integrable f')
    (hf'0 : ∀ ω, 0 ≤ f' ω) {K K' : ℝ≥0} (hK : ∀ ω, f' ω ≤ K * f ω) (hK' : ∀ ω, f ω ≤ K' * f' ω)
    (hL2 : ∫⁻ ω, ENNReal.ofReal ((f' ω / f ω - 1) ^ 2) < ⊤) {U : Set V} (hU : Bornology.IsBounded U)
    [IsFiniteMeasure (spectralMeasure volume f)] [IsFiniteMeasure (spectralMeasure volume f')] :
    (gaussianField (spectralMeasure volume f')).trim (sigmaU_le U) ≪
        (gaussianField (spectralMeasure volume f)).trim (sigmaU_le U) ∧
      (gaussianField (spectralMeasure volume f)).trim (sigmaU_le U) ≪
        (gaussianField (spectralMeasure volume f')).trim (sigmaU_le U) := by
  have h₁ := spectralMeasure_le_smul volume hK
  have h₂ := spectralMeasure_le_smul volume hK'
  exact fieldLaw_trim_equiv_of_isHilbertSchmidt h₁ h₂ U
    (isHilbertSchmidt_covOp_sub_one_of_relL2 hfm hfi hc hs hlow hup hf'm hf'i hf'0 hK h₁ h₂ hL2 hU)

/-- **Same, with power-law bounds of the same order for both densities** (comparability `f' ≤ (C'/c) f`,
`f ≤ (C/c') f'` follows). -/
theorem fieldLaw_trim_equiv_of_powerLaw (hfm : Measurable f) (hfi : Integrable f) (hf'm : Measurable f')
    (hf'i : Integrable f') {c Cf c' Cf' s : ℝ} (hc : 0 < c) (hc' : 0 < c') (hs : 0 ≤ s)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-s))
    (hlow' : ∀ ω, c' * (1 + ‖ω‖) ^ (-s) ≤ f' ω) (hup' : ∀ ω, f' ω ≤ Cf' * (1 + ‖ω‖) ^ (-s))
    (hL2 : ∫⁻ ω, ENNReal.ofReal ((f' ω / f ω - 1) ^ 2) < ⊤) {U : Set V} (hU : Bornology.IsBounded U)
    [IsFiniteMeasure (spectralMeasure volume f)] [IsFiniteMeasure (spectralMeasure volume f')] :
    (gaussianField (spectralMeasure volume f')).trim (sigmaU_le U) ≪
        (gaussianField (spectralMeasure volume f)).trim (sigmaU_le U) ∧
      (gaussianField (spectralMeasure volume f)).trim (sigmaU_le U) ≪
        (gaussianField (spectralMeasure volume f')).trim (sigmaU_le U) := by
  have hcomp : ∀ {a b : V → ℝ} {ca Cb : ℝ}, 0 < ca → (∀ ω, ca * (1 + ‖ω‖) ^ (-s) ≤ a ω) →
      (∀ ω, 0 ≤ b ω) → (∀ ω, b ω ≤ Cb * (1 + ‖ω‖) ^ (-s)) → ∀ ω, b ω ≤ ((Cb / ca).toNNReal : ℝ) * a ω := by
    intro a b ca Cb hca ha hb0 hb ω
    have hp : 0 < (1 + ‖ω‖) ^ (-s) := Real.rpow_pos_of_pos (by positivity) _
    have hCb : 0 ≤ Cb := nonneg_of_mul_nonneg_left ((hb0 ω).trans (hb ω)) hp
    rw [Real.coe_toNNReal _ (div_nonneg hCb hca.le)]
    calc b ω ≤ Cb * (1 + ‖ω‖) ^ (-s) := hb ω
      _ = Cb / ca * (ca * (1 + ‖ω‖) ^ (-s)) := by field_simp
      _ ≤ Cb / ca * a ω := mul_le_mul_of_nonneg_left (ha ω) (div_nonneg hCb hca.le)
  have hf'0 : ∀ ω, 0 ≤ f' ω := fun ω =>
    (mul_pos hc' (Real.rpow_pos_of_pos (by positivity) _)).le.trans (hlow' ω)
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω =>
    (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)).le.trans (hlow ω)
  exact fieldLaw_trim_equiv_of_relL2 hfm hfi hc hs hlow hup hf'm hf'i hf'0 (hcomp hc hlow hf'0 hup')
    (hcomp hc' hlow' hf0 hup) hL2 hU

end GaussianLean
