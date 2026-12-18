import Mathlib
import GaussianLean.ComparisonOperator.MulOp
import GaussianLean.GaussianFields.SpectralIsometry
import GaussianLean.HilbertSchmidt.Operators
/-!
# The comparison operator `𝒯` as a compression of a multiplication operator (reduction step, piece C.2)

Let `μ` be a finite spectral measure and `S = spectralSpace μ U = closure span_ℝ{e_t : t ∈ U} ⊆ L²(μ; ℂ)` (a real
Hilbert space, isometric to the Gaussian Hilbert space `H(U)` of the field, `GaussianFields/SpectralIsometry.lean`). For a
second spectral measure `μ' = ρ μ` (in the paper `ρ = f'/f`, `μ = f dω`, `μ' = f' dω`) with `ρ` bounded, the
Feldman–Hájek operator of the pair is the **compression of multiplication by `ρ` to `S`**:

  `𝒯 = compOp μ hρ hB U = P_S M_ρ|_S`,   `⟪𝒯 g, h⟫_{L²(μ)} = ∫ ρ Re(conj(g) h) dμ = Re ∫ conj(g) h f' dω`.

Main results:
* `inner_compOp`, `inner_compOp_density`: the defining form (`Re ∫ conj(g) h f' dω` for densities);
* `inner_compOp_spectralVec`, `inner_compOp_spectralVec_density`: `⟪𝒯 e_s, e_t⟫ = K'(s - t)`, the covariance of the
  second field (i.e. `𝒯` is "`𝒞^{-1/2} 𝒞' 𝒞^{-1/2}`" in the coordinates of the first field);
* `eq_compOp_of_inner_spectralVec`: `𝒯` is the *unique* bounded operator on `S` with these matrix entries;
* `isSymmetric_compOp`, `compOp_bounds`: `𝒯` is symmetric and `a I ≤ 𝒯 ≤ b I` when `a ≤ ρ ≤ b` a.e.;
* `compOp_sub_one`: **`𝒯 - I = P_S M_r|_S`, `r = ρ - 1`** ("compression of multiplication by `r`");
* `inner_compOp_sub_one_self`: diagonal entries `⟪(𝒯 - I) e, e⟫ = ∫ r |e|² dμ`, and
  `tsum_diag_sq_le_hsNormSq`: for an orthonormal family `(e_k)` in `S`, `∑_k (∫ r |e_k|² dμ)² ≤ ‖𝒯 - I‖²_HS`.
-/

namespace GaussianLean

open MeasureTheory
open scoped InnerProductSpace ENNReal

set_option linter.unusedSectionVars false

section ClosedSpanExt

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two continuous linear maps on `closedSpan v` that agree on the generators `v i` are equal. -/
theorem closedSpan_clm_ext (v : ι → E) (L L' : closedSpan v →L[ℝ] F)
    (h : ∀ i, L ⟨v i, mem_closedSpan_self v i⟩ = L' ⟨v i, mem_closedSpan_self v i⟩) : L = L' := by
  have hlin : (L : closedSpan v →ₗ[ℝ] F) ∘ₗ toClosedSpan v = (L' : closedSpan v →ₗ[ℝ] F) ∘ₗ toClosedSpan v := by
    refine Finsupp.lhom_ext fun i r => ?_
    have e : toClosedSpan v (Finsupp.single i r) = r • ⟨v i, mem_closedSpan_self v i⟩ := by
      rw [← toClosedSpan_single, ← map_smul, Finsupp.smul_single_one]
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe, e, map_smul, h i]
  have := DenseRange.equalizer (denseRange_toClosedSpan v) L.continuous L'.continuous
    (funext fun c => LinearMap.congr_fun hlin c)
  ext1 x
  exact congrFun this x

end ClosedSpanExt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E]

instance completeSpace_spectralSpace (μ : Measure E) [IsFiniteMeasure μ] (U : Set E) :
    CompleteSpace (spectralSpace μ U) := by
  unfold spectralSpace; infer_instance

section Compression

variable (μ : Measure E) [IsFiniteMeasure μ] {ρ : E → ℝ} (hρ : AEStronglyMeasurable ρ μ) {B : ℝ}
  (hB : ∀ᵐ ω ∂μ, |ρ ω| ≤ B) (U : Set E)

/-- Two continuous linear maps on `spectralSpace μ U` agreeing on the `e_t`, `t ∈ U`, are equal. -/
theorem spectralSpace_clm_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L L' : spectralSpace μ U →L[ℝ] F)
    (h : ∀ t (ht : t ∈ U), L ⟨spectralVec μ t, spectralVec_mem_spectralSpace μ ht⟩ =
      L' ⟨spectralVec μ t, spectralVec_mem_spectralSpace μ ht⟩) : L = L' :=
  closedSpan_clm_ext (fun t : U => spectralVec μ t) L L' fun t => h t t.2

/-- **The comparison operator** `𝒯 = P_S M_ρ|_S` on the spectral space `S = spectralSpace μ U`. -/
noncomputable def compOp : spectralSpace μ U →L[ℝ] spectralSpace μ U :=
  compression (spectralSpace μ U) (mulOp μ hρ hB)

/-- `𝒯` as a form: `⟪𝒯 g, h⟫ = ∫ ρ ⟪g, h⟫ dμ = ∫ ρ Re(conj(g) h) dμ`. -/
theorem inner_compOp (g h : spectralSpace μ U) :
    ⟪compOp μ hρ hB U g, h⟫_ℝ = ∫ ω, ρ ω * ⟪(g : Lp ℂ 2 μ) ω, (h : Lp ℂ 2 μ) ω⟫_ℝ ∂μ := by
  rw [compOp, inner_compression, inner_mulOp_left]

include hB in
lemma ae_abs_sub_one_le : ∀ᵐ ω ∂μ, |ρ ω - 1| ≤ B + 1 := by
  filter_upwards [hB] with ω h
  calc |ρ ω - 1| ≤ |ρ ω| + |1| := abs_sub _ _
    _ ≤ B + 1 := by rw [abs_one]; linarith

/-- **`𝒯 - I` is the compression of multiplication by `r = ρ - 1`**: `𝒯 - I = P_S M_r|_S`. -/
theorem compOp_sub_one :
    compOp μ hρ hB U - 1 = compression (spectralSpace μ U)
      (mulOp μ (hρ.sub aestronglyMeasurable_const) (ae_abs_sub_one_le μ hB)) := by
  rw [compOp, ← compression_one (spectralSpace μ U), ← compression_sub,
    mulOp_sub_one μ hρ hB (ae_abs_sub_one_le μ hB)]

/-- **Diagonal entries**: `⟪(𝒯 - I) e, e⟫ = ∫ r |e|² dμ`, `r = ρ - 1`. -/
theorem inner_compOp_sub_one_self (e : spectralSpace μ U) :
    ⟪(compOp μ hρ hB U - 1) e, e⟫_ℝ = ∫ ω, (ρ ω - 1) * ‖(e : Lp ℂ 2 μ) ω‖ ^ 2 ∂μ := by
  rw [compOp_sub_one, inner_compression, inner_mulOp_left]
  simp only [Pi.sub_apply, real_inner_self_eq_norm_sq]

/-- **Hilbert–Schmidt lower bound from diagonal entries**: for an orthonormal family `(e_k)` in `S`,
`∑_k |∫ r |e_k|² dμ|² ≤ ‖𝒯 - I‖²_HS`. -/
theorem tsum_diag_sq_le_hsNormSq {κ : Type*} {e : κ → spectralSpace μ U} (he : Orthonormal ℝ e) :
    ∑' k, ‖∫ ω, (ρ ω - 1) * ‖(e k : Lp ℂ 2 μ) ω‖ ^ 2 ∂μ‖ₑ ^ 2 ≤ hsNormSq (compOp μ hρ hB U - 1) := by
  have h := tsum_inner_diag_sq_le_of_orthonormal (𝕜 := ℝ) (compOp μ hρ hB U - 1) he
  simp only [inner_compOp_sub_one_self] at h
  exact h

/-- `𝒯` is symmetric. -/
theorem isSymmetric_compOp : ((compOp μ hρ hB U : spectralSpace μ U →ₗ[ℝ] spectralSpace μ U)).IsSymmetric := by
  intro g h
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm (compOp μ hρ hB U h) g, inner_compOp, inner_compOp]
  simp only [real_inner_comm]

lemma norm_sq_eq_integral (g : Lp ℂ 2 μ) : ‖g‖ ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- **`a I ≤ 𝒯 ≤ b I`** when `a ≤ ρ ≤ b` a.e. (for densities: `a f ≤ f' ≤ b f`). -/
theorem compOp_bounds {a b : ℝ} (hab : ∀ᵐ ω ∂μ, a ≤ ρ ω ∧ ρ ω ≤ b) (g : spectralSpace μ U) :
    a * ‖g‖ ^ 2 ≤ ⟪compOp μ hρ hB U g, g⟫_ℝ ∧ ⟪compOp μ hρ hB U g, g⟫_ℝ ≤ b * ‖g‖ ^ 2 := by
  have hn : ‖g‖ ^ 2 = ∫ ω, ‖(g : Lp ℂ 2 μ) ω‖ ^ 2 ∂μ := by
    rw [← norm_sq_eq_integral]; rfl
  have hint : Integrable (fun ω => ‖(g : Lp ℂ 2 μ) ω‖ ^ 2) μ := by
    have := L2.integrable_inner (𝕜 := ℝ) (g : Lp ℂ 2 μ) (g : Lp ℂ 2 μ)
    simpa only [real_inner_self_eq_norm_sq] using this
  have hint' : Integrable (fun ω => ρ ω * ‖(g : Lp ℂ 2 μ) ω‖ ^ 2) μ :=
    hint.bdd_mul hρ (by filter_upwards [hB] with ω h; rwa [Real.norm_eq_abs])
  rw [inner_compOp, hn, ← integral_const_mul, ← integral_const_mul]
  simp only [real_inner_self_eq_norm_sq]
  constructor
  · refine integral_mono_ae (hint.const_mul a) hint' ?_
    filter_upwards [hab] with ω h
    exact mul_le_mul_of_nonneg_right h.1 (sq_nonneg _)
  · refine integral_mono_ae hint' (hint.const_mul b) ?_
    filter_upwards [hab] with ω h
    exact mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)

variable {U} in
/-- The matrix entries of `𝒯` on the generators: `⟪𝒯 e_s, e_t⟫ = ∫ ρ(ω) cos⟪ω, s - t⟫ dμ(ω)`. -/
theorem inner_compOp_spectralVec {s t : E} (hs : s ∈ U) (ht : t ∈ U) :
    ⟪compOp μ hρ hB U ⟨spectralVec μ s, spectralVec_mem_spectralSpace μ hs⟩,
        ⟨spectralVec μ t, spectralVec_mem_spectralSpace μ ht⟩⟫_ℝ =
      ∫ ω, ρ ω * Real.cos ⟪ω, s - t⟫_ℝ ∂μ := by
  rw [inner_compOp]
  refine integral_congr_ae ?_
  filter_upwards [spectralVec_ae μ s, spectralVec_ae μ t] with ω h1 h2
  simp only [h1, h2, real_inner_spectralExp]

/-- **Uniqueness**: a bounded operator on `S` with the same matrix entries `⟪A e_s, e_t⟫` (`s, t ∈ U`) as `𝒯` is
`𝒯`. -/
theorem eq_compOp_of_inner_spectralVec (A : spectralSpace μ U →L[ℝ] spectralSpace μ U)
    (hA : ∀ s t (hs : s ∈ U) (ht : t ∈ U),
      ⟪A ⟨spectralVec μ s, spectralVec_mem_spectralSpace μ hs⟩,
          ⟨spectralVec μ t, spectralVec_mem_spectralSpace μ ht⟩⟫_ℝ =
        ⟪compOp μ hρ hB U ⟨spectralVec μ s, spectralVec_mem_spectralSpace μ hs⟩,
          ⟨spectralVec μ t, spectralVec_mem_spectralSpace μ ht⟩⟫_ℝ) :
    A = compOp μ hρ hB U := by
  have key : ∀ s : U, A ⟨spectralVec μ s, spectralVec_mem_spectralSpace μ s.2⟩ =
      compOp μ hρ hB U ⟨spectralVec μ s, spectralVec_mem_spectralSpace μ s.2⟩ := by
    intro s
    have hfun := spectralSpace_clm_ext μ U
      (innerSL ℝ (A ⟨spectralVec μ s, spectralVec_mem_spectralSpace μ s.2⟩))
      (innerSL ℝ (compOp μ hρ hB U ⟨spectralVec μ s, spectralVec_mem_spectralSpace μ s.2⟩))
      (fun t ht => by
        simp only [innerSL_apply_apply]
        exact hA s t s.2 ht)
    refine ext_inner_right ℝ fun y => ?_
    exact congrArg (fun L : spectralSpace μ U →L[ℝ] ℝ => L y) hfun
  exact spectralSpace_clm_ext μ U A (compOp μ hρ hB U) fun t ht => key ⟨t, ht⟩

end Compression

/-! ### Spectral densities: `μ = f dω`, `μ' = f' dω`, `ρ = f'/f` -/

section Density

variable (ν : Measure E) {f f' : E → ℝ} (hf : Integrable f ν) (hf0 : ∀ ω, 0 < f ω)
  [IsFiniteMeasure (spectralMeasure ν f)]
  (hρ : AEStronglyMeasurable (fun ω => f' ω / f ω) (spectralMeasure ν f)) {B : ℝ}
  (hB : ∀ᵐ ω ∂(spectralMeasure ν f), |f' ω / f ω| ≤ B) (U : Set E)

include hf hf0 in
/-- **The form of `𝒯` for densities**: `⟪𝒯 g, h⟫_{L²(f dω)} = ∫ f' Re(conj(g) h) dω`. -/
theorem inner_compOp_density (g h : spectralSpace (spectralMeasure ν f) U) :
    ⟪compOp (spectralMeasure ν f) hρ hB U g, h⟫_ℝ =
      ∫ ω, f' ω * ⟪(g : Lp ℂ 2 (spectralMeasure ν f)) ω, (h : Lp ℂ 2 (spectralMeasure ν f)) ω⟫_ℝ ∂ν := by
  rw [inner_compOp, integral_spectralMeasure hf (fun ω => (hf0 ω).le)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [smul_eq_mul]
  field_simp [(hf0 ω).ne']

include hf hf0 in
/-- **`⟪𝒯 e_s, e_t⟫ = K'(s - t)`**: the matrix of `𝒯` in the generators `e_t` of the first field is the covariance
`K'(s - t) = ∫ f' cos⟪ω, s - t⟫ dω` of the second field. -/
theorem inner_compOp_spectralVec_density (hf' : Integrable f' ν) (hf'0 : ∀ ω, 0 ≤ f' ω) {s t : E}
    (hs : s ∈ U) (ht : t ∈ U) :
    ⟪compOp (spectralMeasure ν f) hρ hB U
        ⟨spectralVec (spectralMeasure ν f) s, spectralVec_mem_spectralSpace _ hs⟩,
        ⟨spectralVec (spectralMeasure ν f) t, spectralVec_mem_spectralSpace _ ht⟩⟫_ℝ =
      spectralCov (spectralMeasure ν f') (s - t) := by
  rw [inner_compOp_spectralVec (spectralMeasure ν f) hρ hB hs ht, integral_spectralMeasure hf (fun ω => (hf0 ω).le),
    spectralCov_spectralMeasure hf' hf'0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [smul_eq_mul]
  field_simp [(hf0 ω).ne']

end Density

end GaussianLean
