import Mathlib
import GaussianLean.GaussianFields.Conditioning
import GaussianLean.GaussianFields.GaussianSpace
import GaussianLean.KarhunenLoeve.CovOperator
/-!
# The field on `D`: projections and conditional expectations (`lem:proj`, `lem:condexp`)

Source: `tool_lik.tex`, §"The field on `D`". Let `P = gaussianField μ` be the stationary centered Gaussian field on
`E` with finite spectral measure `μ` (covariance `K(x) = ∫ cos⟪ω, x⟫ dμ`, continuous), `Y(t)(ω) = ω t`, and for
`D ⊆ E`:
* `H_D = gaussianSpace μ D`, the closed span of `{Y(t) : t ∈ D}` in `L²(P)`;
* `H_T = fieldSpan μ T = span{Y(t) : t ∈ T}` for a finite `T` (finite-dimensional), `P_T` its orthogonal projection;
* `𝓕_T = fieldSigma T = σ(Y(t) : t ∈ T)` (`𝓕_D = fieldSigma D`).

Main results:
* `fieldSpan_starProjection_tendsto` (**`lem:proj`**): if every `t ∈ D` is a limit of points `t_n ∈ T_n`, then
  `P_{T_n} ξ → ξ` for every `ξ ∈ H_D`;
* `exists_seq_tendsto_of_uniform_dist` (remark after `lem:proj`): the hypothesis holds when
  `sup_{x ∈ D} dist(x, T_n) → 0`;
* `field_condExp_cexp_eq` (Gaussian conditioning, the identity in the proof of `lem:condexp`):
  `E[e^{iξ} | 𝓕_T] = exp(i P_T ξ - ½ ‖ξ - P_T ξ‖²)` for `ξ ∈ H_D`, `T ⊆ D` finite;
* `field_tendsto_condExp` (**`lem:condexp`**): under the hypothesis of `lem:proj`, `E[V | 𝓕_{T_n}] → V` in
  `L¹(P)` for every integrable `𝓕_D`-measurable `V` (complex-valued).
-/

open MeasureTheory ProbabilityTheory Filter Topology Complex GaussianLean
open scoped InnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-- `H_T = span{Y(t) : t ∈ T}` in `L²(P)`. -/
noncomputable def fieldSpan (T : Finset E) : Submodule ℝ (Lp ℝ 2 (gaussianField μ)) :=
  Submodule.span ℝ (Set.range fun t : T => fieldL2 μ (t : E))

instance finiteDimensional_fieldSpan (T : Finset E) : FiniteDimensional ℝ (fieldSpan μ T) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

instance hasOrthogonalProjection_fieldSpan (T : Finset E) : (fieldSpan μ T).HasOrthogonalProjection :=
  inferInstance

set_option warn.classDefReducibility false in
/-- `𝓕_T = σ(Y(t) : t ∈ T)` on the path space. -/
noncomputable def fieldSigma (T : Set E) : MeasurableSpace (E → ℝ) :=
  sigmaOfFamily fun t : T => fun ω : E → ℝ => ω t

lemma fieldSigma_le (T : Set E) : fieldSigma T ≤ (inferInstance : MeasurableSpace (E → ℝ)) :=
  sigmaOfFamily_le fun t => measurable_pi_apply (t : E)

/-- **`lem:proj`.** If every `t ∈ D` is a limit of points `t_n ∈ T_n` (`T_n` finite), then `P_{T_n} → I` strongly
on `H_D`: `‖Y(t) - P_{T_n} Y(t)‖² ≤ ‖Y(t) - Y(t_n)‖² = 2 (K(0) - K(t - t_n)) → 0` (`K` continuous), extended to
`H_D` by density and `‖I - P_{T_n}‖ ≤ 1`. -/
theorem fieldSpan_starProjection_tendsto (D : Set E) (T : ℕ → Finset E)
    (hT : ∀ t ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t))
    {ξ : Lp ℝ 2 (gaussianField μ)} (hξ : ξ ∈ gaussianSpace μ D) :
    Tendsto (fun n => (fieldSpan μ (T n)).starProjection ξ) atTop (𝓝 ξ) := by
  refine tendsto_starProjection_of_approx (fun n => fieldSpan μ (T n)) (fun t : D => fieldL2 μ (t : E))
    (fun t => ?_) hξ
  obtain ⟨tn, hmem, hlim⟩ := hT t t.2
  refine ⟨fun n => fieldL2 μ (tn n), ?_, ((continuous_fieldL2 μ).tendsto _).comp hlim⟩
  filter_upwards [hmem] with n hn
  exact Submodule.subset_span ⟨⟨tn n, hn⟩, rfl⟩

/-- Remark after `lem:proj`: the hypothesis of `lem:proj` holds when `sup_{x ∈ D} dist(x, T_n) → 0`, i.e. when for
every `ε > 0`, eventually every `x ∈ D` is within `ε` of a point of `T_n`. -/
theorem exists_seq_tendsto_of_uniform_dist (D : Set E) (T : ℕ → Finset E)
    (hsup : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D, ∃ y ∈ T n, dist x y < ε) :
    ∀ t ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t) := by
  classical
  intro t ht
  set tn : ℕ → E := fun n => if h : (T n).Nonempty then
    Classical.choose ((T n).exists_min_image (fun y => dist t y) h) else t
  have hspec : ∀ n (h : (T n).Nonempty), tn n ∈ T n ∧ ∀ y ∈ T n, dist t (tn n) ≤ dist t y := by
    intro n h
    have := Classical.choose_spec ((T n).exists_min_image (fun y => dist t y) h)
    simp only [tn, h, ↓reduceDIte]
    exact this
  refine ⟨tn, ?_, ?_⟩
  · filter_upwards [hsup 1 one_pos] with n hn
    obtain ⟨y, hy, -⟩ := hn t ht
    exact (hspec n ⟨y, hy⟩).1
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hsup ε hε] with n hn
    obtain ⟨y, hy, hd⟩ := hn t ht
    rw [dist_comm]
    exact lt_of_le_of_lt ((hspec n ⟨y, hy⟩).2 y hy) hd

/-- Every element of `H_T` is (a.e.) `𝓕_T`-measurable. -/
lemma aestronglyMeasurable_fieldSigma_of_mem_fieldSpan (T : Finset E) {ξ : Lp ℝ 2 (gaussianField μ)}
    (hξ : ξ ∈ fieldSpan μ T) :
    AEStronglyMeasurable[fieldSigma (T : Set E)] (ξ : (E → ℝ) → ℝ) (gaussianField μ) := by
  have : fieldSpan μ T ≤ lpMeas ℝ ℝ (fieldSigma (T : Set E)) 2 (gaussianField μ) := by
    rw [fieldSpan, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    rw [SetLike.mem_coe, mem_lpMeas_iff_aestronglyMeasurable]
    exact (measurable_sigmaOfFamily (fun t : (T : Set E) => fun ω : E → ℝ => ω t)
      t).stronglyMeasurable.aestronglyMeasurable.congr (fieldL2_ae μ (t : E)).symm
  exact mem_lpMeas_iff_aestronglyMeasurable.1 (this hξ)

/-- **Gaussian conditioning for the field** (the identity in the proof of `lem:condexp`): for `T ⊆ D` finite and
`ξ ∈ H_D`, `ξ - P_T ξ` is independent of `𝓕_T` and `E[e^{iξ} | 𝓕_T] = exp(i P_T ξ - ½‖ξ - P_T ξ‖²)` a.e. -/
theorem field_condExp_cexp_eq (D : Set E) (T : Finset E) (hTD : (T : Set E) ⊆ D)
    {ξ : Lp ℝ 2 (gaussianField μ)} (hξ : ξ ∈ gaussianSpace μ D) :
    (gaussianField μ)[fun ω => cexp ((ξ ω : ℂ) * I) | fieldSigma (T : Set E)] =ᵐ[gaussianField μ]
      fun ω => cexp ((((fieldSpan μ T).starProjection ξ) ω : ℂ) * I -
        ((‖ξ - (fieldSpan μ T).starProjection ξ‖ ^ 2 / 2 : ℝ) : ℂ)) :=
  condExp_cexp_eq_of_isCenteredGaussianL2 (gaussianSpace μ D)
    (fun _ hX => isCenteredGaussianL2_of_mem_gaussianSpace μ hX)
    (W := fun t : (T : Set E) => fun ω : E → ℝ => ω t) (fun t => measurable_pi_apply (t : E))
    (fun t => memLp_eval_gaussianField μ t) (fun t => fieldL2_mem_gaussianSpace μ (hTD t.2))
    (fieldSpan μ T) rfl hξ

/-- **`lem:condexp`.** Under the hypothesis of `lem:proj` (every `t ∈ D` is a limit of points `t_n ∈ T_n`),
`E[V | 𝓕_{T_n}] → V` in `L¹(P)` for every integrable `𝓕_D`-measurable `V`. -/
theorem field_tendsto_condExp (D : Set E) (T : ℕ → Finset E)
    (hT : ∀ t ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t))
    (V : (E → ℝ) → ℂ) (hV : Integrable V (gaussianField μ))
    (hVm : AEStronglyMeasurable[fieldSigma D] V (gaussianField μ)) :
    Tendsto (fun n => ∫ ω, ‖((gaussianField μ)[V | fieldSigma (T n : Set E)]) ω - V ω‖ ∂(gaussianField μ))
      atTop (𝓝 0) :=
  tendsto_integral_norm_condExp_sub_of_tendsto_proj_on (Z := fun t : D => fun ω : E → ℝ => ω t)
    (fun t => measurable_pi_apply (t : E)) (fun t => memLp_eval_gaussianField μ t) (gaussianSpace μ D)
    (fun t => fieldL2_mem_gaussianSpace μ t.2) (fun n => fieldSpan μ (T n))
    (fun _ hξ => fieldSpan_starProjection_tendsto μ D T hT hξ) (fun n => fieldSigma (T n : Set E))
    (fun _ => fieldSigma_le _) (fun n _ hξ => aestronglyMeasurable_fieldSigma_of_mem_fieldSpan μ (T n) hξ)
    V hV hVm

/-- `lem:condexp` under the uniform hypothesis `sup_{x ∈ D} dist(x, T_n) → 0`. -/
theorem field_tendsto_condExp_of_uniform_dist (D : Set E) (T : ℕ → Finset E)
    (hsup : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D, ∃ y ∈ T n, dist x y < ε)
    (V : (E → ℝ) → ℂ) (hV : Integrable V (gaussianField μ))
    (hVm : AEStronglyMeasurable[fieldSigma D] V (gaussianField μ)) :
    Tendsto (fun n => ∫ ω, ‖((gaussianField μ)[V | fieldSigma (T n : Set E)]) ω - V ω‖ ∂(gaussianField μ))
      atTop (𝓝 0) :=
  field_tendsto_condExp μ D T (exists_seq_tendsto_of_uniform_dist D T hsup) V hV hVm

end GaussianLean
