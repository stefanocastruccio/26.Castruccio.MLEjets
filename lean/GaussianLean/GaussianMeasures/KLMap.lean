import Mathlib

/-!
# Kullback–Leibler divergence under measurable bijections and for products
-/

namespace GaussianLean

open MeasureTheory InformationTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The Kullback–Leibler divergence is invariant under a measurable equivalence. -/
theorem klDiv_map_measurableEquiv (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, Measure.map_map e.symm.measurable e.measurable,
    e.symm_comp_self, Measure.map_id, Measure.map_id] at h

/-- Swapping the factor: `KL(μ ⊗ a ‖ μ ⊗ b) = KL(a ‖ b)`. -/
theorem klDiv_prod_left_same (μ : Measure α) (a b : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] :
    klDiv (μ.prod a) (μ.prod b) = klDiv a b := by
  rw [← klDiv_map_measurableEquiv (μ.prod a) (μ.prod b) MeasurableEquiv.prodComm]
  have ha : (μ.prod a).map MeasurableEquiv.prodComm = a.prod μ := by
    exact Measure.prod_swap (μ := μ) (ν := a)
  have hb : (μ.prod b).map MeasurableEquiv.prodComm = b.prod μ := by
    exact Measure.prod_swap (μ := μ) (ν := b)
  rw [ha, hb, ← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]

/-- **Additivity** of the Kullback–Leibler divergence for products of probability measures. -/
theorem klDiv_prod (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    klDiv (μ₁.prod μ₂) (ν₁.prod ν₂) = klDiv μ₁ ν₁ + klDiv μ₂ ν₂ := by
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_eq_add, Measure.compProd_const,
    Measure.compProd_const, klDiv_prod_left_same]

/-- **Additivity over finitely many independent coordinates.** -/
theorem klDiv_pi_fin {γ : Type*} [MeasurableSpace γ] :
    ∀ (n : ℕ) (μ ν : Fin n → Measure γ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
      klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i)
  | 0, μ, ν, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [Measure.pi_of_empty (x := isEmptyElim) μ, Measure.pi_of_empty (x := isEmptyElim) ν, klDiv_self]
  | n + 1, μ, ν, _, _ => by
    have hμ := (measurePreserving_piFinSuccAbove μ 0).map_eq
    have hν := (measurePreserving_piFinSuccAbove ν 0).map_eq
    rw [← klDiv_map_measurableEquiv (Measure.pi μ) (Measure.pi ν) (MeasurableEquiv.piFinSuccAbove _ 0), hμ, hν,
      klDiv_prod, klDiv_pi_fin n, Fin.sum_univ_succ]
    rfl

/-- The Kullback–Leibler divergence is unchanged when laws on `EuclideanSpace ℝ ι` are transported to `ι → ℝ` by
`WithLp.ofLp` (the form in which laws of data vectors are usually stated). -/
theorem klDiv_map_ofLp {ι : Type*} [Fintype ι] (μ ν : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    klDiv (μ.map WithLp.ofLp) (ν.map WithLp.ofLp) = klDiv μ ν :=
  klDiv_map_measurableEquiv μ ν (MeasurableEquiv.toLp 2 (ι → ℝ)).symm

end GaussianLean
