import AsymptoticStats.ChaosMixing
import GaussianLean.GaussianFields.ProjectionConditioning

/-!
# Mixing for the second chaos (`lem:mixing`, Section "The field on `D`")

Paper statement (`tool_lik.tex`, Lemma "Mixing for the second chaos"): *Let `Xₙ` be in the second Wiener chaos of `H_D`,
with `Var Xₙ → σ²` and `Xₙ ⇒ N(0,σ²)`. Then `E₀[e^{itXₙ} V] → e^{-σ²t²/2} E₀[V]` for every `t ∈ ℝ` and bounded
`𝓕_D`-measurable `V`.*

Setting in Lean (as in `GaussianLean.GaussianFields.ProjectionConditioning`): `P = gaussianField μ` (stationary centered Gaussian field with
finite spectral measure `μ`), `Y(t)(ω) = ω t`, `H_D = gaussianSpace μ D` (closed span of the `Y(t)`, `t ∈ D`, in
`L²(P)`), `𝓕_D = fieldSigma D = σ(Y(t) : t ∈ D)`.

* `lem_mixing`: the paper statement, for `Xₙ = ∑ₖ λₖ⁽ⁿ⁾((ζₖ⁽ⁿ⁾)² - 1)` with `ζ⁽ⁿ⁾` a finite orthonormal family in
  `H_D` (the second chaos of a finite-dimensional subspace of `H_D`, the paper's case: the score lives in the second
  chaos of `H_{Tₙ}`). Fully proved: the density of exponentials in `L¹(𝓕_D)` is discharged through
  `GaussianLean.exists_mem_charExpSpan_integral_norm_sub_lt` (`fieldExpSpanDense`).
* `lem_mixing_of_iSup`: the version used in `thm:lk-field`(ii), with `maxₖ |λₖ⁽ⁿ⁾| → 0` and `2∑ₖ(λₖ⁽ⁿ⁾)² → σ²` in
  place of the weak convergence, along any filter.
* `lem_mixing_quadForm`: the same for centred quadratic forms `∑ᵢⱼ Aᵢⱼ ZᵢZⱼ - tr A` of orthonormal families `Z` in
  `H_D` (whitened data), with `maxₖ |μₖ(Aₙ)| → 0` (`‖Aₙ‖_op → 0`) and `2 ∑ᵢⱼ (Aₙ)ᵢⱼ² → σ²`.

Departure from the paper's proof: instead of the multivariate fourth-moment theorem, `E[e^{itXₙ + iξ}]` is factorized
exactly (`AsymptoticStats.integral_exp_chaosTwoSum_mul_exp_eq`) and compared with `e^{-t²∑λ²} E[e^{iξ}]`
(`AsymptoticStats.norm_integral_exp_chaosTwoSum_mul_exp_sub_le`); `maxₖ |λₖ| → 0` is derived from `Xₙ ⇒ N(0,σ²)` via
`|φ(s)|⁴ = 1/(1+4s²)` (`AsymptoticStats.tendsto_iSup_abs_of_tendsto_integral_exp_chaosTwoSum`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Complex GaussianLean AsymptoticStats
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace AsymptoticStats

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-- Exponentials `e^{iξ}`, `ξ ∈ H_D`, are dense in `L¹(𝓕_D)`. -/
theorem fieldExpSpanDense (D : Set E) : ExpSpanDenseL1 (gaussianSpace μ D) (fieldSigma D) := by
  unfold fieldSigma
  exact expSpanDenseL1_sigmaOfFamily _ _ (fun t => measurable_pi_apply (t : E)) (fun t : D => fieldL2 μ t)
    (fun t => fieldL2_mem_gaussianSpace μ t.2) (fun t => fieldL2_ae μ (t : E))

lemma isCenteredGaussianL2_of_mem_gaussianSpace_mix (D : Set E) :
    ∀ X ∈ gaussianSpace μ D, IsCenteredGaussianL2 X :=
  fun _ hX => isCenteredGaussianL2_of_mem_gaussianSpace μ hX

/-- **`lem:mixing`** (paper form). -/
theorem lem_mixing (D : Set E) {m : ℕ → ℕ} (lam : ∀ n, Fin (m n) → ℝ)
    (ζ : ∀ n, Fin (m n) → Lp ℝ 2 (gaussianField μ)) (hζH : ∀ n k, ζ n k ∈ gaussianSpace μ D)
    (hζ : ∀ n, Orthonormal ℝ (ζ n)) {σ2 : NNReal}
    (hvar : Tendsto (fun n => ∫ ω, chaosTwoSum (lam n) (ζ n) ω ^ 2 ∂(gaussianField μ)) atTop (𝓝 (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 σ2) P')
    (hconv : TendstoInDistribution (fun n => chaosTwoSum (lam n) (ζ n)) atTop W (fun _ => gaussianField μ) P')
    (t : ℝ) {V : (E → ℝ) → ℂ} (hVm : StronglyMeasurable[fieldSigma D] V) {C : ℝ} (hVC : ∀ ω, ‖V ω‖ ≤ C) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ)) * V ω ∂(gaussianField μ)) atTop
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂(gaussianField μ))) :=
  tendsto_integral_exp_chaosTwoSum_mul_of_tendstoInDistribution (gaussianSpace μ D)
    (isCenteredGaussianL2_of_mem_gaussianSpace_mix μ D) (fieldExpSpanDense μ D) lam ζ hζH hζ hvar hW hconv t hVm
    (Integrable.of_bound (hVm.mono (fieldSigma_le D)).aestronglyMeasurable C (Eventually.of_forall hVC))

/-- **`lem:mixing`, operator-norm form** (as used in `thm:lk-field`(ii)): `maxₖ |λₖ⁽ⁿ⁾| → 0` and
`Var Xₙ = 2∑ₖ(λₖ⁽ⁿ⁾)² → σ²`, along any filter; `V` bounded and `𝓕_D`-measurable. -/
theorem lem_mixing_of_iSup (D : Set E) {ι : Type*} {l : Filter ι} {m : ι → ℕ} (lam : ∀ n, Fin (m n) → ℝ)
    (ζ : ∀ n, Fin (m n) → Lp ℝ 2 (gaussianField μ)) (hζH : ∀ n k, ζ n k ∈ gaussianSpace μ D)
    (hζ : ∀ n, Orthonormal ℝ (ζ n)) {σ2 : ℝ}
    (hmax : Tendsto (fun n => ⨆ k, |lam n k|) l (𝓝 0))
    (hvar : Tendsto (fun n => 2 * ∑ k, lam n k ^ 2) l (𝓝 σ2)) (t : ℝ) {V : (E → ℝ) → ℂ}
    (hVm : StronglyMeasurable[fieldSigma D] V) {C : ℝ} (hVC : ∀ ω, ‖V ω‖ ≤ C) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ)) * V ω ∂(gaussianField μ)) l
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂(gaussianField μ))) :=
  tendsto_integral_exp_chaosTwoSum_mul_of_bdd (gaussianSpace μ D) (isCenteredGaussianL2_of_mem_gaussianSpace_mix μ D)
    (fieldExpSpanDense μ D) lam ζ hζH hζ hmax hvar t hVm (fieldSigma_le D) hVC

/-- **`lem:mixing` for centred quadratic forms** of orthonormal families `Z⁽ⁿ⁾` in `H_D`:
`Xₙ = ∑ᵢⱼ (Aₙ)ᵢⱼ Zᵢ⁽ⁿ⁾Zⱼ⁽ⁿ⁾ - tr Aₙ` with `Aₙ` symmetric, `maxₖ |μₖ(Aₙ)| → 0` (`‖Aₙ‖_op → 0`) and
`2 ∑ᵢⱼ (Aₙ)ᵢⱼ² → σ²`. -/
theorem lem_mixing_quadForm (D : Set E) {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (Z : ∀ n, Fin (N n) → Lp ℝ 2 (gaussianField μ)) (hZH : ∀ n i, Z n i ∈ gaussianSpace μ D)
    (hZ : ∀ n, Orthonormal ℝ (Z n))
    (A : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ) (hA : ∀ n, (A n).IsHermitian) {σ2 : ℝ}
    (hmax : Tendsto (fun n => ⨆ k, |(hA n).eigenvalues k|) l (𝓝 0))
    (hvar : Tendsto (fun n => 2 * ∑ i, ∑ j, A n i j ^ 2) l (𝓝 σ2)) (t : ℝ) {V : (E → ℝ) → ℂ}
    (hVm : StronglyMeasurable[fieldSigma D] V) {C : ℝ} (hVC : ∀ ω, ‖V ω‖ ≤ C) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * (∑ i, ∑ j, A n i j * Z n i ω * Z n j ω - (A n).trace) : ℝ) : ℂ))
        * V ω ∂(gaussianField μ)) l
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂(gaussianField μ))) := by
  choose ζ hζH hζ hsq hae using fun n =>
    exists_chaosTwoSum_eq_quadForm (gaussianSpace μ D) (Z n) (hZH n) (hZ n) (A n) (hA n)
  have hvar' : Tendsto (fun n => 2 * ∑ k, (hA n).eigenvalues k ^ 2) l (𝓝 σ2) :=
    hvar.congr fun n => by rw [hsq n]
  have h := lem_mixing_of_iSup μ D (fun n k => (hA n).eigenvalues k) ζ hζH hζ hmax hvar' t hVm hVC
  refine h.congr fun n => integral_congr_ae ?_
  filter_upwards [hae n] with ω hω
  rw [hω]

end AsymptoticStats
