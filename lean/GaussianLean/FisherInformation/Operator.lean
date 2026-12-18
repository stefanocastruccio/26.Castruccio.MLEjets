import Mathlib
import GaussianLean.ComparisonOperator.Transport
/-!
# Fisher information of path observations I: the operator `𝒜 = 𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}`
(paper: `setting.tex`, Section `sec:fisher`, definition of `𝓘_∞(θ)[Δ]` and the sketch of proof of
Theorem `thm:fisher`; `identifiability.tex`, proof of Theorem `thm:fisher`(b), first display)

The paper defines, for the path of `Y` on a bounded open `D`,
`𝓘_∞(θ)[Δ] = ½ ‖𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}‖²_HS ∈ [0, ∞]`, where `𝒜 = 𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}` is the operator defined by the
form `⟨𝒜 𝒞^{1/2}ψ, 𝒞^{1/2}ψ'⟩ = ⟨(∂_Δ𝒞)ψ, ψ'⟩`, and shows that `𝒜` is unitarily equivalent to the compression
`P M_{s_Δ} P` of multiplication by `s_Δ = ∂_Δ f/f` to `𝒲 = closure{ψ̂}` in `L²(f dω)`.

We work, as for Theorem `thm:dichotomy` (`ComparisonOperator/Compression.lean`, `ComparisonOperator/Transport.lean`), in the spectral space
`S = spectralSpace μ U = closure span_ℝ{e_t : t ∈ U} ⊆ L²(μ; ℂ)`, `μ = f dω`, which is isometric to the Gaussian Hilbert
space `H(U) = closure span{Y(t) : t ∈ U}` of the field (`spectralIsometry`), and define

* `fisherOp μ hs hB U = 𝒜 = P_S M_s|_S` for a bounded measurable `s` (in the paper `s = s_Δ = ∂_Δ f/f`);
* `fisherInfo μ hs hB U = ½ ‖𝒜‖²_HS ∈ [0, ∞]`: **the paper's `𝓘_∞(θ)[Δ]`**.

That this is the paper's operator is checked by its matrix in the generators (`inner_fisherOp_spectralVec_density`):
`⟪𝒜 e_s, e_t⟫ = ∫ ∂_Δ f(ω) cos⟪ω, s - t⟫ dω = ∂_Δ K(s - t)` — the kernel of `∂_Δ𝒞` in the whitened coordinates of
`𝒞` — and `𝒜` is the unique bounded operator with these entries (`eq_fisherOp_of_inner_spectralVec`). On the
Gaussian space, `gaussFisherOp` has `⟪𝒜_H Y(s), Y(t)⟫ = ∂_Δ K(s - t)` and the same Hilbert–Schmidt norm.

Further:
* `compOp_sub_one_eq_smul_fisherOp`, `hsNormSq_compOp_sub_one_eq`: for `ρ = 1 + ε s`, the Feldman–Hájek operator of
  `(f, f + ε ∂_Δ f)` satisfies `𝒯 - I = ε 𝒜` and `‖𝒯 - I‖²_HS = ε² ‖𝒜‖²_HS`;
* `tendsto_inner_compOp_sub_one_div`, `tendsto_inner_compOp_density_div`: **`𝒜` is the derivative at `t = 0` of the
  whitened covariance `𝒞^{-1/2}𝒞_{θ+tΔ}𝒞^{-1/2}`** (in the weak operator topology), under the paper's hypothesis
  that `t ↦ f_{θ+tΔ}(ω)` is differentiable with `|f_{θ+tΔ} - f_θ| ≤ C|t| f_θ`.
-/

namespace GaussianLean

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

set_option linter.unusedSectionVars false

/-! ### Hilbert–Schmidt norm of a multiple -/

section HSSmul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `‖c A‖²_HS = c² ‖A‖²_HS`. -/
theorem hsNormSq_smul (c : ℝ) (A : E →L[ℝ] E) :
    hsNormSq (c • A) = ENNReal.ofReal (c ^ 2) * hsNormSq A := by
  unfold hsNormSq hsSqWith
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  show ‖c • A _‖ₑ ^ 2 = _
  rw [eNorm_smul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs]

end HSSmul

/-! ### Compressions of multiples -/

section CompressionSmul

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (K : Submodule ℝ F)
  [K.HasOrthogonalProjection]

theorem compression_smul (c : ℝ) (A : F →L[ℝ] F) : compression K (c • A) = c • compression K A := by
  ext1 g
  simp [compression_apply]

end CompressionSmul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E]

/-! ### The Fisher operator and the Fisher information -/

section Fisher

variable (μ : Measure E) [IsFiniteMeasure μ] {s : E → ℝ} (hs : AEStronglyMeasurable s μ) {B : ℝ}
  (hB : ∀ᵐ ω ∂μ, |s ω| ≤ B) (U : Set E)

/-- **The operator `𝒜 = 𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}`** on the spectral space `S = spectralSpace μ U`: the compression
`P_S M_s|_S` of multiplication by `s` (`s = ∂_Δ f/f`). -/
noncomputable def fisherOp : spectralSpace μ U →L[ℝ] spectralSpace μ U := compOp μ hs hB U

/-- **The Fisher information of the path on `U` in the direction `Δ`**: `𝓘_∞ = ½ ‖𝒜‖²_HS ∈ [0, ∞]`. -/
noncomputable def fisherInfo : ℝ≥0∞ := 2⁻¹ * hsNormSq (fisherOp μ hs hB U)

/-- `𝒜` as a form: `⟪𝒜 g, h⟫ = ∫ s ⟪g, h⟫ dμ = ∫ s Re(conj(g) h) dμ`. -/
theorem inner_fisherOp (g h : spectralSpace μ U) :
    ⟪fisherOp μ hs hB U g, h⟫_ℝ = ∫ ω, s ω * ⟪(g : Lp ℂ 2 μ) ω, (h : Lp ℂ 2 μ) ω⟫_ℝ ∂μ :=
  inner_compOp μ hs hB U g h

/-- `𝒜` is symmetric. -/
theorem isSymmetric_fisherOp :
    ((fisherOp μ hs hB U : spectralSpace μ U →ₗ[ℝ] spectralSpace μ U)).IsSymmetric :=
  isSymmetric_compOp μ hs hB U

/-- Diagonal entries: `⟪𝒜 e, e⟫ = ∫ s |e|² dμ`. -/
theorem inner_fisherOp_self (e : spectralSpace μ U) :
    ⟪fisherOp μ hs hB U e, e⟫_ℝ = ∫ ω, s ω * ‖(e : Lp ℂ 2 μ) ω‖ ^ 2 ∂μ := by
  rw [inner_fisherOp]
  simp only [real_inner_self_eq_norm_sq]

/-- For an orthonormal family `(e_k)` of `S`, `∑_k ⟪𝒜 e_k, e_k⟫² ≤ ‖𝒜‖²_HS = 2 𝓘_∞`. -/
theorem tsum_diag_sq_le_two_mul_fisherInfo {κ : Type*} {e : κ → spectralSpace μ U} (he : Orthonormal ℝ e) :
    ∑' k, ‖⟪fisherOp μ hs hB U (e k), e k⟫_ℝ‖ₑ ^ 2 ≤ 2 * fisherInfo μ hs hB U := by
  rw [fisherInfo, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  exact tsum_inner_diag_sq_le_of_orthonormal (𝕜 := ℝ) _ he

variable {U} in
/-- The matrix of `𝒜` on the generators: `⟪𝒜 e_s, e_t⟫ = ∫ s(ω) cos⟪ω, s - t⟫ dμ(ω)`. -/
theorem inner_fisherOp_spectralVec {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ⟪fisherOp μ hs hB U ⟨spectralVec μ x, spectralVec_mem_spectralSpace μ hx⟩,
        ⟨spectralVec μ y, spectralVec_mem_spectralSpace μ hy⟩⟫_ℝ =
      ∫ ω, s ω * Real.cos ⟪ω, x - y⟫_ℝ ∂μ :=
  inner_compOp_spectralVec μ hs hB hx hy

/-- **Uniqueness**: `𝒜` is the only bounded operator on `S` with matrix entries `∫ s cos⟪ω, x - y⟫ dμ` on the
generators. -/
theorem eq_fisherOp_of_inner_spectralVec (A : spectralSpace μ U →L[ℝ] spectralSpace μ U)
    (hA : ∀ x y (hx : x ∈ U) (hy : y ∈ U),
      ⟪A ⟨spectralVec μ x, spectralVec_mem_spectralSpace μ hx⟩,
          ⟨spectralVec μ y, spectralVec_mem_spectralSpace μ hy⟩⟫_ℝ =
        ∫ ω, s ω * Real.cos ⟪ω, x - y⟫_ℝ ∂μ) :
    A = fisherOp μ hs hB U :=
  eq_compOp_of_inner_spectralVec μ hs hB U A fun x y hx hy => by
    rw [hA x y hx hy, inner_compOp_spectralVec μ hs hB hx hy]

/-- `𝒜` on the Gaussian Hilbert space `H(U)` of the field: `𝒜_H = L⁻¹ 𝒜 L` (`L` the spectral isometry). -/
noncomputable def gaussFisherOp : gaussianSpace μ U →L[ℝ] gaussianSpace μ U := gaussOp μ hs hB U

/-- `‖𝒜_H‖²_HS = ‖𝒜‖²_HS`: the Fisher information is the same in the Gaussian space. -/
theorem hsNormSq_gaussFisherOp : hsNormSq (gaussFisherOp μ hs hB U) = hsNormSq (fisherOp μ hs hB U) :=
  hsNormSq_conj_linearIsometryEquiv _ _

/-! ### `𝒯 - I = ε 𝒜` for `ρ = 1 + ε s` -/

/-- If `ρ = 1 + ε s` a.e., the comparison operator of `ρ` satisfies `𝒯 - I = ε 𝒜`. -/
theorem compOp_sub_one_eq_smul_fisherOp {ρ : E → ℝ} (hρ : AEStronglyMeasurable ρ μ) {B' : ℝ}
    (hB' : ∀ᵐ ω ∂μ, |ρ ω| ≤ B') {ε : ℝ} (hρs : ∀ᵐ ω ∂μ, ρ ω = 1 + ε * s ω) :
    compOp μ hρ hB' U - 1 = ε • fisherOp μ hs hB U := by
  have hM : mulOp μ hρ hB' - 1 = ε • mulOp μ hs hB := by
    ext1 g
    refine Lp.ext ?_
    have e1 : (mulOp μ hρ hB' - 1) g = mulOp μ hρ hB' g - g := rfl
    have e2 : (ε • mulOp μ hs hB) g = ε • mulOp μ hs hB g := rfl
    rw [e1, e2]
    filter_upwards [mulOp_ae μ hρ hB' g, mulOp_ae μ hs hB g, Lp.coeFn_sub (mulOp μ hρ hB' g) g,
      Lp.coeFn_smul ε (mulOp μ hs hB g), hρs] with ω h1 h2 h3 h4 h5
    rw [h3, Pi.sub_apply, h1, h4, Pi.smul_apply, h2, h5, add_smul, one_smul, smul_smul]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [compOp, fisherOp, compOp, ← compression_one (spectralSpace μ U), ← compression_sub, hM,
    compression_smul]

/-- `‖𝒯 - I‖²_HS = ε² ‖𝒜‖²_HS = 2 ε² 𝓘_∞` for `ρ = 1 + ε s`. -/
theorem hsNormSq_compOp_sub_one_eq {ρ : E → ℝ} (hρ : AEStronglyMeasurable ρ μ) {B' : ℝ}
    (hB' : ∀ᵐ ω ∂μ, |ρ ω| ≤ B') {ε : ℝ} (hρs : ∀ᵐ ω ∂μ, ρ ω = 1 + ε * s ω) :
    hsNormSq (compOp μ hρ hB' U - 1) = ENNReal.ofReal (ε ^ 2) * hsNormSq (fisherOp μ hs hB U) := by
  rw [compOp_sub_one_eq_smul_fisherOp μ hs hB U hρ hB' hρs, hsNormSq_smul]

/-! ### `𝒜` is the derivative of the whitened covariance -/

/-- `⟪(𝒯 - I) g, h⟫ = ∫ (ρ - 1) ⟪g, h⟫ dμ`. -/
theorem inner_compOp_sub_one {ρ : E → ℝ} (hρ : AEStronglyMeasurable ρ μ) {B' : ℝ}
    (hB' : ∀ᵐ ω ∂μ, |ρ ω| ≤ B') (g h : spectralSpace μ U) :
    ⟪(compOp μ hρ hB' U - 1) g, h⟫_ℝ =
      ∫ ω, (ρ ω - 1) * ⟪(g : Lp ℂ 2 μ) ω, (h : Lp ℂ 2 μ) ω⟫_ℝ ∂μ := by
  rw [compOp_sub_one, inner_compression, inner_mulOp_left]
  rfl

/-- **`𝒜` is the derivative of `𝒯_t = 𝒞^{-1/2}𝒞_t𝒞^{-1/2}` at `t = 0`** (weak operator topology): if
`(ρ_t - 1)/t → s` a.e. as `t → 0` and `|(ρ_t - 1)/t| ≤ K` a.e. for `t ≠ 0` (here `ρ_t = f_{θ+tΔ}/f_θ`), then
`⟪(𝒯_t - I) g, h⟫ / t → ⟪𝒜 g, h⟫` for all `g, h ∈ S`. -/
theorem tendsto_inner_compOp_sub_one_div {ρ : ℝ → E → ℝ} (hρ : ∀ t, AEStronglyMeasurable (ρ t) μ)
    {B' : ℝ → ℝ} (hB' : ∀ t, ∀ᵐ ω ∂μ, |ρ t ω| ≤ B' t) {K : ℝ}
    (hK : ∀ t, t ≠ 0 → ∀ᵐ ω ∂μ, |(ρ t ω - 1) / t| ≤ K)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun t => (ρ t ω - 1) / t) (𝓝[≠] 0) (𝓝 (s ω))) (g h : spectralSpace μ U) :
    Tendsto (fun t => ⟪(compOp μ (hρ t) (hB' t) U - 1) g, h⟫_ℝ / t) (𝓝[≠] 0)
      (𝓝 ⟪fisherOp μ hs hB U g, h⟫_ℝ) := by
  set φ : E → ℝ := fun ω => ⟪(g : Lp ℂ 2 μ) ω, (h : Lp ℂ 2 μ) ω⟫_ℝ
  have hφ : Integrable φ μ := L2.integrable_inner (𝕜 := ℝ) (g : Lp ℂ 2 μ) (h : Lp ℂ 2 μ)
  have e : ∀ t, ⟪(compOp μ (hρ t) (hB' t) U - 1) g, h⟫_ℝ / t = ∫ ω, (ρ t ω - 1) * t⁻¹ * φ ω ∂μ := by
    intro t
    rw [inner_compOp_sub_one, div_eq_mul_inv, mul_comm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [φ]
    ring
  simp_rw [e]
  rw [inner_fisherOp]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => K * ‖φ ω‖) ?_ ?_ (hφ.norm.const_mul K) ?_
  · exact Eventually.of_forall fun t =>
      (((hρ t).sub aestronglyMeasurable_const).mul aestronglyMeasurable_const).mul hφ.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hK t ht] with ω hω
    rw [norm_mul, Real.norm_eq_abs, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  · filter_upwards [hlim] with ω hω
    simp_rw [← div_eq_mul_inv]
    exact hω.mul_const _

end Fisher

/-! ### Spectral densities: `μ = f dω`, `s = g/f` with `g = ∂_Δ f` -/

section Density

variable (ν : Measure E) {f g : E → ℝ} (hf : Integrable f ν) (hf0 : ∀ ω, 0 < f ω)
  [IsFiniteMeasure (spectralMeasure ν f)]
  (hs : AEStronglyMeasurable (fun ω => g ω / f ω) (spectralMeasure ν f)) {B : ℝ}
  (hB : ∀ᵐ ω ∂(spectralMeasure ν f), |g ω / f ω| ≤ B) (U : Set E)

include hf hf0 in
/-- **The form of `𝒜` for densities**: `⟪𝒜 G, H⟫_{L²(f dω)} = ∫ ∂_Δf Re(conj(G) H) dω`. This is the paper's
defining identity `⟨𝒜 𝒞^{1/2}ψ, 𝒞^{1/2}ψ'⟩ = ⟨(∂_Δ𝒞)ψ, ψ'⟩ = ∫ ∂_Δ f ψ̂ conj ψ̂' dω` (`G = ψ̂`, `H = ψ̂'`). -/
theorem inner_fisherOp_density (G H : spectralSpace (spectralMeasure ν f) U) :
    ⟪fisherOp (spectralMeasure ν f) hs hB U G, H⟫_ℝ =
      ∫ ω, g ω * ⟪(G : Lp ℂ 2 (spectralMeasure ν f)) ω, (H : Lp ℂ 2 (spectralMeasure ν f)) ω⟫_ℝ ∂ν :=
  inner_compOp_density ν hf hf0 hs hB U G H

include hf hf0 in
/-- **`⟪𝒜 e_x, e_y⟫ = ∂_Δ K(x - y)`**: the matrix of `𝒜` on the generators `e_x` (the whitened coordinates of `𝒞`) is
the kernel `∫ ∂_Δ f(ω) cos⟪ω, x - y⟫ dω` of `∂_Δ𝒞`. -/
theorem inner_fisherOp_spectralVec_density {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ⟪fisherOp (spectralMeasure ν f) hs hB U
        ⟨spectralVec (spectralMeasure ν f) x, spectralVec_mem_spectralSpace _ hx⟩,
        ⟨spectralVec (spectralMeasure ν f) y, spectralVec_mem_spectralSpace _ hy⟩⟫_ℝ =
      ∫ ω, g ω * Real.cos ⟪ω, x - y⟫_ℝ ∂ν := by
  rw [inner_fisherOp_spectralVec _ hs hB hx hy, integral_spectralMeasure hf (fun ω => (hf0 ω).le)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [smul_eq_mul]
  field_simp [(hf0 ω).ne']

include hf hf0 in
/-- **On the Gaussian space**: `⟪𝒜_H Y(x), Y(y)⟫_{L²(P_f)} = ∂_Δ K(x - y)`. -/
theorem inner_gaussFisherOp_fieldL2_density {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ⟪gaussFisherOp (spectralMeasure ν f) hs hB U ⟨fieldL2 _ x, fieldL2_mem_gaussianSpace _ hx⟩,
        ⟨fieldL2 _ y, fieldL2_mem_gaussianSpace _ hy⟩⟫_ℝ =
      ∫ ω, g ω * Real.cos ⟪ω, x - y⟫_ℝ ∂ν := by
  rw [gaussFisherOp, inner_gaussOp, spectralIsometry_apply _ hx, spectralIsometry_apply _ hy]
  exact inner_fisherOp_spectralVec_density ν hf hf0 hs hB U hx hy

include hf hf0 in
/-- **`𝒜` is the derivative of `𝒞^{-1/2}𝒞_{θ+tΔ}𝒞^{-1/2}` at `t = 0`**, for densities, under the paper's hypotheses
(sketch of proof of Theorem `thm:fisher`): `t ↦ f_t(ω)` is differentiable at `0` with derivative `g(ω) = ∂_Δ f(ω)`,
and `|f_t - f| ≤ C|t| f` (which follows from `sup_{|t| ≤ t₀}|∂_t f_t| ≤ C f` by the mean value theorem). Then for
all `G, H ∈ S`, `⟪(𝒯_t - I) G, H⟫ / t → ⟪𝒜 G, H⟫`, where `𝒯_t` is the comparison operator of `(f, f_t)`. -/
theorem tendsto_inner_compOp_density_div {fam : ℝ → E → ℝ} (hfam0 : fam 0 = f)
    (hρ : ∀ t, AEStronglyMeasurable (fun ω => fam t ω / f ω) (spectralMeasure ν f)) {B' : ℝ → ℝ}
    (hB' : ∀ t, ∀ᵐ ω ∂(spectralMeasure ν f), |fam t ω / f ω| ≤ B' t)
    (hder : ∀ ω, HasDerivAt (fun t => fam t ω) (g ω) 0) {C : ℝ}
    (hlip : ∀ t ω, |fam t ω - f ω| ≤ C * |t| * f ω) (G H : spectralSpace (spectralMeasure ν f) U) :
    Tendsto (fun t => ⟪(compOp (spectralMeasure ν f) (hρ t) (hB' t) U - 1) G, H⟫_ℝ / t) (𝓝[≠] 0)
      (𝓝 ⟪fisherOp (spectralMeasure ν f) hs hB U G, H⟫_ℝ) := by
  refine tendsto_inner_compOp_sub_one_div _ hs hB U hρ hB' (K := C) ?_ ?_ G H
  · intro t ht
    refine Eventually.of_forall fun ω => ?_
    have hf' := hf0 ω
    have e : (fam t ω / f ω - 1) / t = (fam t ω - f ω) / (t * f ω) := by field_simp
    rw [e, abs_div, abs_mul, abs_of_pos hf', div_le_iff₀ (by positivity)]
    calc |fam t ω - f ω| ≤ C * |t| * f ω := hlip t ω
      _ = C * (|t| * f ω) := by ring
  · refine Eventually.of_forall fun ω => ?_
    have hf' := hf0 ω
    have h1 := (hder ω).tendsto_slope_zero
    simp only [zero_add, hfam0, smul_eq_mul] at h1
    have h2 := h1.div_const (f ω)
    refine h2.congr' (Eventually.of_forall fun t => ?_)
    simp only
    field_simp

end Density

end GaussianLean
