import Mathlib
import GaussianLean.PeriodogramRegression.SpecInputs_52s
import GaussianLean.SamplePaths.SpectralCov
import GaussianLean.SamplePaths.Pathwise
import GaussianLean.SamplePaths.CoeffIsserlis

/-!
# The continuous-path CLT of the spectral moment estimator, reduced to spectral inputs

Companion paper (Castruccio 2026), Theorem `thm:clt` ("Theorem 3"): for the path of a stationary Gaussian field `Y`
observed on `D`, with the localized coefficients `X_k = ∫ χ(t) e^{-ik·t} Y(t) dt` and the estimator
`μ̂_N = H_N⁻¹ ∑_{k ∈ 𝒦_N} a(k) |X_k|²/B₀(k)`, `D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ_χ G⁻¹)`.

This file proves the **probabilistic part** of that theorem for the genuine field of the library
(`gaussianField μ`, Kolmogorov construction, spectral measure `μ`): with `X_k` the mean-square coefficients
(`fourierCoeff`), or the pathwise integrals of any continuous modification, the CLT holds as soon as the
**deterministic** inputs `SpecInputs_52s` hold for the spectral covariances

`Σ_{kℓ} = ∫ χ̂(k - ω) conj χ̂(ℓ - ω) dμ(ω)`, `Π_{kℓ} = ∫ χ̂(k - ω) χ̂(ℓ + ω) dμ(ω)`

(`specSigma_52s`, `specPi_52s`). What remains for `thm:clt` is therefore purely analytic: Lemma `lem:G` (Gram limit),
the smoothing lemma (C1)–(C3), Lemma `lem:loc` (row sums) and the three Step-2 limits, for the continuous window
`|χ̂|²` (see the plan in the round-52s hand-off).

* `hasGaussianLaw_fourierCoeff_52s`, `integral_re_fourierCoeff_52s`, `integral_im_fourierCoeff_52s`;
* **`thm_clt_field_of_specInputs_52s`** (mean-square coefficients);
* **`thm_clt_path_of_specInputs_52s`** (pathwise coefficients of a continuous modification: the paper's
  "path of `Y` observed on `D`").

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Matrix WithLp Complex
open scoped Topology ComplexConjugate InnerProductSpace

namespace GaussianLean.ContPathR52s

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E] (μ : Measure E) [IsFiniteMeasure μ]
  (ν : Measure E) [SFinite ν]

/-- `Σ_{kℓ} = ∫ χ̂(φ(k) - ω) conj χ̂(φ(ℓ) - ω) dμ(ω)`. -/
noncomputable def specSigma_52s {ι : Type*} (χ : E → ℝ) (φ : ι → E) (k l : ι) : ℂ :=
  ∫ ω, taperFT ν χ (φ k - ω) * conj (taperFT ν χ (φ l - ω)) ∂μ

/-- `Π_{kℓ} = ∫ χ̂(φ(k) - ω) χ̂(φ(ℓ) + ω) dμ(ω)`. -/
noncomputable def specPi_52s {ι : Type*} (χ : E → ℝ) (φ : ι → E) (k l : ι) : ℂ :=
  ∫ ω, taperFT ν χ (φ k - ω) * taperFT ν χ (φ l + ω) ∂μ

omit [SFinite ν] in
/-- The real and imaginary parts of finitely many coefficients are jointly Gaussian. -/
theorem hasGaussianLaw_fourierCoeff_52s {ι : Type*} {χ : E → ℝ} (hχ : Integrable χ ν) (φ : ι → E)
    (K : Finset ι) :
    HasGaussianLaw (fun ω (q : K × Bool) => if q.2 then (fourierCoeff μ ν χ (φ q.1) ω).re
      else (fourierCoeff μ ν χ (φ q.1) ω).im) (gaussianField μ) :=
  hasGaussianLaw_re_im_fieldIntegralC μ ν (a := fun q : K => coeffWeight χ (φ q))
    fun _ => integrable_coeffWeight hχ _

omit [SFinite ν] in
/-- `E[Re X_k] = 0`. -/
theorem integral_re_fourierCoeff_52s {χ : E → ℝ} (hχ : Integrable χ ν) (k : E) :
    ∫ ω, (fourierCoeff μ ν χ k ω).re ∂(gaussianField μ) = 0 := by
  rw [fourierCoeff, integral_congr_ae (re_fieldIntegralC_ae μ ν (integrable_coeffWeight hχ k))]
  exact integral_eq_zero_of_isCenteredGaussianL2 (isCenteredGaussianL2_fieldIntegral μ ν _)

omit [SFinite ν] in
/-- `E[Im X_k] = 0`. -/
theorem integral_im_fourierCoeff_52s {χ : E → ℝ} (hχ : Integrable χ ν) (k : E) :
    ∫ ω, (fourierCoeff μ ν χ k ω).im ∂(gaussianField μ) = 0 := by
  rw [fourierCoeff, integral_congr_ae (im_fieldIntegralC_ae μ ν (integrable_coeffWeight hχ k))]
  exact integral_eq_zero_of_isCenteredGaussianL2 (isCenteredGaussianL2_fieldIntegral μ ν _)

/-- **Theorem `thm:clt` (companion paper) for the mean-square coefficients, from the spectral inputs.** For the
stationary Gaussian field with symmetric finite spectral measure `μ`, an integrable real taper `χ`, frequencies
`φ : ι → E` (the lattice `Λ`), frequency sets `𝒦_N`, regressors `a_N` and normalizations `B₀`, if the deterministic
inputs `SpecInputs_52s` hold for the spectral covariances `Σ`, `Π`, then
`D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ G⁻¹)`. -/
theorem thm_clt_field_of_specInputs_52s (hsymm : μ.map Neg.neg = μ) {χ : E → ℝ} (hχ : Integrable χ ν)
    {ι : Type*} [DecidableEq ι] {p : ℕ} (φ : ι → E) {K : ℕ → Finset ι} {a : ℕ → ι → Fin p → ℝ}
    {B0 : ℕ → ι → ℝ} {μv : Fin p → ℝ} {μ0 κ : ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
    (H : SpecInputs_52s (specSigma_52s μ ν χ φ) (specPi_52s μ ν χ φ) K a B0 μv μ0 κ G)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin p)} (hY : HasLaw Y (multivariateGaussian 0 ((μ0 ^ 2 * κ) • G⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (K N) (a N))
        (toLp 2 (contEst_52s (K N) (a N) (B0 N) (fun k => fourierCoeff μ ν χ (φ k) ω)) - toLp 2 μv))
      atTop Y (fun _ => gaussianField μ) P' :=
  clt_of_specInputs_52s (fun k ω => fourierCoeff μ ν χ (φ k) ω)
    (fun N => hasGaussianLaw_fourierCoeff_52s μ ν hχ φ (K N))
    (fun k => integral_re_fourierCoeff_52s μ ν hχ (φ k))
    (fun k => integral_im_fourierCoeff_52s μ ν hχ (φ k))
    (fun k l => covCoeff_eq μ hsymm hχ (φ k) (φ l))
    (fun k l => pcovCoeff_eq μ hsymm hχ (φ k) (φ l)) H hY

/-- The pathwise coefficient `∫ χ(t) e^{-i⟪k, t⟫} Y'(t, ω) dν(t)` of a process `Y'`. -/
noncomputable def pathCoeff_52s (χ : E → ℝ) (Y' : E → (E → ℝ) → ℝ) (k : E) (ω : E → ℝ) : ℂ :=
  ∫ t, (χ t : ℂ) * Complex.exp (-(⟪k, t⟫_ℝ : ℂ) * I) * (Y' t ω : ℂ) ∂ν

/-- **Theorem `thm:clt` (companion paper) for the path of `Y` observed on `D`, from the spectral inputs.** Let `Y'` be
a modification of the field with continuous paths and measurable coordinates (it exists when `β > d/2`), and let
the estimator be computed from the pathwise integrals `X_k(ω) = ∫ χ(t) e^{-i⟪k,t⟫} Y'(t, ω) dt`. Under
`SpecInputs_52s` for the spectral covariances, `D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ G⁻¹)`. -/
theorem thm_clt_path_of_specInputs_52s (hsymm : μ.map Neg.neg = μ) {χ : E → ℝ} (hχ : Integrable χ ν)
    {Y' : E → (E → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField μ] fun ω => ω t)
    {ι : Type*} [DecidableEq ι] {p : ℕ} (φ : ι → E) {K : ℕ → Finset ι} {a : ℕ → ι → Fin p → ℝ}
    {B0 : ℕ → ι → ℝ} {μv : Fin p → ℝ} {μ0 κ : ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
    (H : SpecInputs_52s (specSigma_52s μ ν χ φ) (specPi_52s μ ν χ φ) K a B0 μv μ0 κ G)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin p)} (hY : HasLaw Y (multivariateGaussian 0 ((μ0 ^ 2 * κ) • G⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (K N) (a N))
        (toLp 2 (contEst_52s (K N) (a N) (B0 N) (fun k => pathCoeff_52s ν χ Y' (φ k) ω)) - toLp 2 μv))
      atTop Y (fun _ => gaussianField μ) P' := by
  refine (thm_clt_field_of_specInputs_52s μ ν hsymm hχ φ H hY).congr (fun N => ?_) (ae_eq_refl _)
  have hall : ∀ᵐ ω ∂(gaussianField μ), ∀ k ∈ K N,
      fourierCoeff μ ν χ (φ k) ω = pathCoeff_52s ν χ Y' (φ k) ω := by
    rw [Filter.eventually_all_finset]
    intro k _
    filter_upwards [pathIntegral_ae_eq_fourierCoeff_of_continuous μ ν hcont hm hmod hχ (φ k)] with ω h
    exact h.symm
  filter_upwards [hall] with ω h
  have e : contEst_52s (K N) (a N) (B0 N) (fun k => fourierCoeff μ ν χ (φ k) ω) =
      contEst_52s (K N) (a N) (B0 N) (fun k => pathCoeff_52s ν χ Y' (φ k) ω) := by
    unfold contEst_52s
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [h k hk]
  rw [e]

end GaussianLean.ContPathR52s
