import Mathlib
import GaussianLean.HilbertSchmidt.ProjectionLimits
import GaussianLean.FisherInformation.Operator
import GaussianLean.GaussianFields.ProjectionConditioning

/-!
# Design spans in the Gaussian space `H_D` (moved from `MLEJets/Part3Limits`, round 17b)

For a stationary Gaussian field with spectral measure `μ` and `D ⊆ E`, `H_D = gaussianSpace μ D`:

* `MLEJets.designSpan μ D T`: `span{Y(t) : t ∈ T ∩ D}` as a (finite-dimensional) subspace of `H_D`;
  `map_designSpan`: its image in `L²` is `fieldSpan μ T` when `T ⊆ D`;
* `MLEJets.starProjection_congr`: equal subspaces have equal orthogonal projections;
* `MLEJets.designSpan_starProjection_tendsto` (`lem:proj` on `H_D`): if every `t ∈ D` is a limit of points of `T_n`,
  the projections onto the design spans converge strongly to the identity;
* `MLEJets.isSymmetric_gaussFisherOp`: the Gaussian-space Fisher operator `gaussFisherOp` is symmetric.

Names and the namespace `MLEJets` are kept from the paper module, so downstream code is unchanged. All class 1.
-/

namespace MLEJets

open MeasureTheory ProbabilityTheory Filter Topology GaussianLean Matrix
open scoped InnerProductSpace ENNReal

section InfoLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-- `span{Y(t) : t ∈ T ∩ D}` as a subspace of `H_D`. -/
noncomputable def designSpan (D : Set E) (T : Finset E) : Submodule ℝ (gaussianSpace μ D) :=
  Submodule.span ℝ (Set.range fun t : {t : E // t ∈ T ∧ t ∈ D} =>
    (⟨fieldL2 μ t, fieldL2_mem_gaussianSpace μ t.2.2⟩ : gaussianSpace μ D))

instance finiteDimensional_designSpan (D : Set E) (T : Finset E) :
    FiniteDimensional ℝ (designSpan μ D T) := by
  haveI : Finite {t : E // t ∈ T ∧ t ∈ D} :=
    Finite.of_injective (fun t => (⟨t.1, t.2.1⟩ : T)) fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

lemma map_designSpan {D : Set E} {T : Finset E} (hTD : (T : Set E) ⊆ D) :
    (designSpan μ D T).map (gaussianSpace μ D).subtype = fieldSpan μ T := by
  rw [designSpan, Submodule.map_span, fieldSpan, ← Set.range_comp]
  congr 1
  ext y
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨⟨t.1, t.2.1⟩, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨⟨t.1, t.2, hTD t.2⟩, rfl⟩

lemma starProjection_congr {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K₁ K₂ : Submodule ℝ F}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ = K₂) :
    K₁.starProjection = K₂.starProjection := by
  subst h; rfl

/-- **`lem:proj` on `H_D`**: the projections onto the design spans converge strongly to the identity. -/
theorem designSpan_starProjection_tendsto (D : Set E) (T : ℕ → Finset E) (hTD : ∀ n, (T n : Set E) ⊆ D)
    (hT : ∀ t ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t))
    (ξ : gaussianSpace μ D) :
    Tendsto (fun n => (designSpan μ D (T n)).starProjection ξ) atTop (𝓝 ξ) := by
  rw [tendsto_subtype_rng]
  have e : ∀ n, (((designSpan μ D (T n)).starProjection ξ : gaussianSpace μ D) : Lp ℝ 2 (gaussianField μ)) =
      (fieldSpan μ (T n)).starProjection (ξ : Lp ℝ 2 (gaussianField μ)) := by
    intro n
    rw [coe_starProjection_eq_map_subtype, starProjection_congr (map_designSpan μ (hTD n))]
  simp_rw [e]
  exact fieldSpan_starProjection_tendsto μ D T hT ξ.2

variable {s : E → ℝ} (hs : AEStronglyMeasurable s μ) {B : ℝ} (hB : ∀ᵐ ω ∂μ, |s ω| ≤ B)

/-- The Gaussian-space Fisher operator `𝒜` on `H_D` is symmetric. -/
theorem isSymmetric_gaussFisherOp (D : Set E) :
    ((gaussFisherOp μ hs hB D : gaussianSpace μ D →ₗ[ℝ] gaussianSpace μ D)).IsSymmetric := by
  intro Z Z'
  simp only [ContinuousLinearMap.coe_coe]
  rw [show ⟪Z, gaussFisherOp μ hs hB D Z'⟫_ℝ = ⟪gaussFisherOp μ hs hB D Z', Z⟫_ℝ from real_inner_comm _ _,
    gaussFisherOp, inner_gaussOp, inner_gaussOp]
  exact (isSymmetric_compOp μ hs hB D _ _).trans (real_inner_comm _ _)

end InfoLimit

end MLEJets
