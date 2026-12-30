import Mathlib
import GaussianLean.ComparisonOperator.Compression
/-!
# Fourier transforms of functions supported in `U` span the spectral space (reduction step, piece C.3a)

For `ψ ∈ L¹(λ)` real with `ψ = 0` off `U` (in the paper `λ = dt`, `ψ ∈ L²(U)`, `U` bounded) we define the
`L²(μ)`-valued Bochner integral

  `fourierL2 μ λ ψ = ∫ ψ(t) e_t dλ(t) ∈ L²(μ; ℂ)`,   `e_t = [ω ↦ e^{i⟪ω, t⟫}]`

(the class of `ψ̂(ω) = ∫ ψ(t) e^{i⟪ω,t⟫} dt`, see `ComparisonOperator/FourierPointwise.lean`). Main results:

* `continuous_spectralVec`: `t ↦ e_t` is continuous into `L²(μ)` (`‖e_s - e_t‖² = 2(K(0) - K(s - t))`, `K`
  continuous by dominated convergence, `continuous_spectralCov`);
* `fourierL2_mem_spectralSpace`: `ψ̂ ∈ spectralSpace μ U = closure span_ℝ{e_t : t ∈ U}`;
* `spectralVec_mem_closure_ftSubmodule`: for `U` open, each `e_t` (`t ∈ U`) is a limit of `ψ̂` with `ψ` normalized
  indicators of small balls around `t` (approximate identity);
* `topologicalClosure_ftSubmodule`: **the closure of `{ψ̂ : ψ ∈ L¹(λ), ψ = 0 off U}` is `spectralSpace μ U`**.
-/

namespace GaussianLean

open MeasureTheory Metric Filter Topology
open scoped InnerProductSpace ENNReal

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-- The covariance `K = spectralCov μ` is continuous. -/
theorem continuous_spectralCov : Continuous (spectralCov μ) := by
  refine continuous_of_dominated (bound := fun _ => 1) (fun x => by fun_prop)
    (fun x => Filter.Eventually.of_forall fun ω => ?_) (integrable_const 1)
    (Filter.Eventually.of_forall fun ω => by fun_prop)
  simpa using Real.abs_cos_le_one _

lemma norm_spectralVec_sub_sq (s t : E) :
    ‖spectralVec μ s - spectralVec μ t‖ ^ 2 = 2 * (spectralCov μ 0 - spectralCov μ (s - t)) := by
  rw [@norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, real_inner_spectralVec,
    real_inner_spectralVec, real_inner_spectralVec, sub_self, sub_self]
  ring

/-- `t ↦ e_t ∈ L²(μ; ℂ)` is continuous. -/
theorem continuous_spectralVec : Continuous (spectralVec μ) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun s => Real.sqrt (2 * (spectralCov μ 0 - spectralCov μ (s - t)))) (𝓝 t)
      (𝓝 (Real.sqrt (2 * (spectralCov μ 0 - spectralCov μ (t - t))))) := by
    have hc : Continuous fun s => spectralCov μ (s - t) :=
      (continuous_spectralCov μ).comp (continuous_id.sub continuous_const)
    exact ((tendsto_const_nhds.sub (hc.tendsto t)).const_mul 2).sqrt
  rw [sub_self, sub_self, mul_zero, Real.sqrt_zero] at h
  refine h.congr fun s => ?_
  rw [← norm_spectralVec_sub_sq, Real.sqrt_sq (norm_nonneg _)]

lemma norm_spectralVec (t : E) : ‖spectralVec μ t‖ = Real.sqrt (spectralCov μ 0) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, real_inner_spectralVec, sub_self]

variable [SecondCountableTopology E] (lam : Measure E)

lemma integrable_smul_spectralVec {ψ : E → ℝ} (hψ : Integrable ψ lam) :
    Integrable (fun t => ψ t • spectralVec μ t) lam := by
  refine Integrable.mono' (hψ.norm.mul_const (Real.sqrt (spectralCov μ 0)))
    (hψ.aestronglyMeasurable.smul (continuous_spectralVec μ).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_smul, norm_spectralVec]

/-- `ψ̂ = ∫ ψ(t) e_t dλ(t) ∈ L²(μ; ℂ)` (Bochner integral; `0` if `ψ` is not integrable). -/
noncomputable def fourierL2 (ψ : E → ℝ) : Lp ℂ 2 μ := ∫ t, ψ t • spectralVec μ t ∂lam

lemma fourierL2_add {ψ φ : E → ℝ} (hψ : Integrable ψ lam) (hφ : Integrable φ lam) :
    fourierL2 μ lam (ψ + φ) = fourierL2 μ lam ψ + fourierL2 μ lam φ := by
  rw [fourierL2, fourierL2, fourierL2, ← integral_add (integrable_smul_spectralVec μ lam hψ)
    (integrable_smul_spectralVec μ lam hφ)]
  simp only [Pi.add_apply, add_smul]

lemma fourierL2_smul (c : ℝ) (ψ : E → ℝ) : fourierL2 μ lam (c • ψ) = c • fourierL2 μ lam ψ := by
  rw [fourierL2, fourierL2, ← integral_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- **`ψ̂` lies in the spectral space**: if `ψ = 0` off `U` then `∫ ψ(t) e_t dλ ∈ closure span{e_t : t ∈ U}`. -/
theorem fourierL2_mem_spectralSpace {U : Set E} {ψ : E → ℝ} (hψ : Integrable ψ lam)
    (hU : ∀ t ∉ U, ψ t = 0) : fourierL2 μ lam ψ ∈ spectralSpace μ U := by
  set S := spectralSpace μ U
  have hP : ∀ t, Sᗮ.orthogonalProjectionOnto (ψ t • spectralVec μ t) = 0 := by
    intro t
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
    by_cases ht : t ∈ U
    · exact Submodule.le_orthogonal_orthogonal S
        (S.smul_mem _ (spectralVec_mem_spectralSpace μ ht))
    · rw [hU t ht, zero_smul]; exact Submodule.zero_mem _
  have h := (Sᗮ.orthogonalProjectionOnto).integral_comp_comm (integrable_smul_spectralVec μ lam hψ)
  simp only [hP, integral_zero] at h
  rw [← Submodule.orthogonal_orthogonal S, ← Submodule.orthogonalProjectionOnto_eq_zero_iff]
  exact h.symm

/-- The real subspace `{ψ̂ : ψ ∈ L¹(λ), ψ = 0 off U}` of `L²(μ; ℂ)`. -/
noncomputable def ftSubmodule (U : Set E) : Submodule ℝ (Lp ℂ 2 μ) where
  carrier := {g | ∃ ψ : E → ℝ, Integrable ψ lam ∧ (∀ t ∉ U, ψ t = 0) ∧ g = fourierL2 μ lam ψ}
  add_mem' := by
    rintro _ _ ⟨ψ, hψ, hψU, rfl⟩ ⟨φ, hφ, hφU, rfl⟩
    refine ⟨ψ + φ, hψ.add hφ, fun t ht => by simp [hψU t ht, hφU t ht], ?_⟩
    rw [fourierL2_add μ lam hψ hφ]
  zero_mem' := ⟨0, integrable_zero _ _ _, fun _ _ => rfl, by simp [fourierL2]⟩
  smul_mem' := by
    rintro c _ ⟨ψ, hψ, hψU, rfl⟩
    exact ⟨c • ψ, hψ.smul c, fun t ht => by simp [hψU t ht], (fourierL2_smul μ lam c ψ).symm⟩

lemma ftSubmodule_le (U : Set E) : ftSubmodule μ lam U ≤ spectralSpace μ U := by
  rintro _ ⟨ψ, hψ, hψU, rfl⟩
  exact fourierL2_mem_spectralSpace μ lam hψ hψU

/-- **Approximate identity**: for `U` open and `t ∈ U`, `e_t` is in the closure of any subspace `W` containing the
`ψ̂` of all bounded, integrable, square-integrable `ψ` vanishing off `U` (one uses `ψ` = the normalized indicator
of a small ball around `t`). -/
theorem spectralVec_mem_closure_of_forall [FiniteDimensional ℝ E] [lam.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts lam] {U : Set E} (hU : IsOpen U) {t : E} (ht : t ∈ U)
    (W : Submodule ℝ (Lp ℂ 2 μ))
    (hW : ∀ ψ : E → ℝ, Integrable ψ lam → MemLp ψ 2 lam → (∀ s ∉ U, ψ s = 0) → fourierL2 μ lam ψ ∈ W) :
    spectralVec μ t ∈ W.topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.1 hU t ht
  obtain ⟨δ₂, hδ₂, hcont⟩ := Metric.continuous_iff.1 (continuous_spectralVec μ) t (ε / 2) (half_pos hε)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set B := ball t δ
  have hB0 : 0 < lam.real B := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos lam t hδ).ne' measure_ball_lt_top.ne
  set ψ : E → ℝ := B.indicator fun _ => (lam.real B)⁻¹
  have hψi : Integrable ψ lam :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  have hψU : ∀ s ∉ U, ψ s = 0 := fun s hs => Set.indicator_of_notMem
    (fun hsB => hs (hball (ball_subset_ball (min_le_left _ _) hsB))) _
  have hψ1 : ∫ s, ψ s ∂lam = 1 := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hB0.ne']
  have hψ2 : MemLp ψ 2 lam :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet _ (Or.inr measure_ball_lt_top.ne)
  refine ⟨fourierL2 μ lam ψ, hW ψ hψi hψ2 hψU, ?_⟩
  -- `e_t - ψ̂ = ∫ ψ(s) (e_t - e_s) ds`
  have hdiff : spectralVec μ t - fourierL2 μ lam ψ = ∫ s, ψ s • (spectralVec μ t - spectralVec μ s) ∂lam := by
    simp_rw [smul_sub]
    rw [integral_sub (hψi.smul_const _) (integrable_smul_spectralVec μ lam hψi), integral_smul_const, hψ1,
      one_smul, fourierL2]
  rw [dist_eq_norm, hdiff]
  calc ‖∫ s, ψ s • (spectralVec μ t - spectralVec μ s) ∂lam‖ ≤ ∫ s, ψ s * (ε / 2) ∂lam := by
        refine norm_integral_le_of_norm_le (hψi.mul_const _) (Filter.Eventually.of_forall fun s => ?_)
        rw [norm_smul]
        by_cases hs : s ∈ B
        · have hψs : ψ s = (lam.real B)⁻¹ := Set.indicator_of_mem hs _
          rw [hψs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hB0)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hB0).le
          rw [← dist_eq_norm, dist_comm]
          exact (hcont s (lt_of_lt_of_le (mem_ball.1 hs) (min_le_right _ _))).le
        · have hψs : ψ s = 0 := Set.indicator_of_notMem hs _
          simp [hψs]
    _ = ε / 2 := by rw [integral_mul_const, hψ1, one_mul]
    _ < ε := half_lt_self hε

theorem spectralVec_mem_closure_ftSubmodule [FiniteDimensional ℝ E] [lam.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts lam] {U : Set E} (hU : IsOpen U) {t : E} (ht : t ∈ U) :
    spectralVec μ t ∈ (ftSubmodule μ lam U).topologicalClosure :=
  spectralVec_mem_closure_of_forall μ lam hU ht _ fun ψ hψ _ hψU => ⟨ψ, hψ, hψU, rfl⟩

/-- **The closed span of the Fourier transforms is the spectral space**: for `U` open,
`closure {ψ̂ : ψ ∈ L¹(λ), ψ = 0 off U} = closure span_ℝ{e_t : t ∈ U}` in `L²(μ; ℂ)`. -/
theorem topologicalClosure_ftSubmodule [FiniteDimensional ℝ E] [lam.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts lam] {U : Set E} (hU : IsOpen U) :
    (ftSubmodule μ lam U).topologicalClosure = spectralSpace μ U := by
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ (ftSubmodule_le μ lam U)
      (by unfold spectralSpace; exact isClosed_closedSpan _)
  · unfold spectralSpace closedSpan
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact spectralVec_mem_closure_ftSubmodule μ lam hU t.2

end GaussianLean
