import Mathlib.Probability.Independence.InfinitePi

/-!
# Outer measure of a coordinate cylinder under an infinite product measure

For a family of probability measures `μ i` and the product `infinitePi μ`, the preimage of **any** set `S ⊆ X i`
under the evaluation `ω ↦ ω i` has the (outer) measure `μ i S`; for measurable `S` this is
`infinitePi_map_eval`, here `S` need not be measurable.

* `infinitePi_preimage_eval`: `infinitePi μ ((· i) ⁻¹' S) = μ i S` for every `S`;
* `infinitePi_contig_eval`: transfer of `→ 0` for coordinate cylinders `{ω | ω i ∈ S i}` (any sets) from one product
  to another, given contiguity of the `i`-th marginals along measurable sets.

All class 1 (no `sorry`, no `axiom`).
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Filter Topology

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- **`μ(ω_i ∈ S) = μ_i(S)` for every set `S`** (outer measures) under `infinitePi μ`. -/
theorem infinitePi_preimage_eval [DecidableEq ι] (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) (S : Set (X i)) :
    Measure.infinitePi μ ((fun ω : (∀ j, X j) => ω i) ⁻¹' S) = μ i S := by
  set P := Measure.infinitePi μ
  -- split off coordinate `i`
  let e : (∀ j, X j) ≃ᵐ (∀ j : ↥({i} : Set ι), X j) × (∀ j : ↥({i} : Set ι)ᶜ, X j) :=
    MeasurableEquiv.piEquivPiSubtypeProd X (fun j => j ∈ ({i} : Set ι))
  have hind : IndepFun (fun ω (j : ↥({i} : Set ι)) => ω j) (fun ω (j : ↥({i} : Set ι)ᶜ) => ω j) P :=
    (iIndepFun_infinitePi (P := μ) (X := fun _ => id) (fun _ => measurable_id)).indepFun_set {i} {i}ᶜ
      disjoint_compl_right (fun j => measurable_pi_apply j)
  have hmap : P.map e = (P.map fun ω (j : ↥({i} : Set ι)) => ω j).prod
      (P.map fun ω (j : ↥({i} : Set ι)ᶜ) => ω j) :=
    (indepFun_iff_map_prod_eq_prod_map_map (Measurable.of_eval fun j => measurable_pi_apply _).aemeasurable
      (Measurable.of_eval fun j => measurable_pi_apply _).aemeasurable).1 hind
  -- the set `S` read on the singleton factor
  let S1 : Set (∀ j : ↥({i} : Set ι), X j) := {x | x ⟨i, rfl⟩ ∈ S}
  have hpre : (fun ω : (∀ j, X j) => ω i) ⁻¹' S = e ⁻¹' (S1 ×ˢ Set.univ) := by
    ext ω; simp [e, S1, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  have hS1 : (P.map fun ω (j : ↥({i} : Set ι)) => ω j) S1 = μ i S := by
    let g : (∀ j : ↥({i} : Set ι), X j) ≃ᵐ X i := MeasurableEquiv.piUnique (fun j : ↥({i} : Set ι) => X j)
    have hg : (P.map fun ω (j : ↥({i} : Set ι)) => ω j) = (μ i).map g.symm := by
      rw [← Measure.infinitePi_map_eval μ i, Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext ω
      funext j
      obtain ⟨j, rfl⟩ := j
      rfl
    rw [hg, MeasurableEquiv.map_apply]
    congr 1
  rw [hpre, ← MeasurableEquiv.map_apply, hmap, Measure.prod_prod, hS1, measure_univ, mul_one]

/-- **Transfer along coordinate cylinders**: for products `infinitePi μ`, `infinitePi ν` over `ℕ` and arbitrary sets
`Sₙ ⊆ Xₙ`, if `infinitePi μ (ωₙ ∈ Sₙ) → 0` and the `n`-th marginals satisfy `μₙ(Aₙ) → 0 ⇒ νₙ(Aₙ) → 0` along
measurable sets (contiguity), then `infinitePi ν (ωₙ ∈ Sₙ) → 0`. -/
theorem tendsto_infinitePi_eval_of_contig {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ ν : (n : ℕ) → Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    (hc : ∀ A : ∀ n, Set (X n), (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n => μ n (A n)) atTop (𝓝 0) → Tendsto (fun n => ν n (A n)) atTop (𝓝 0))
    (S : ∀ n, Set (X n))
    (h : Tendsto (fun n => Measure.infinitePi μ ((fun ω : (∀ j, X j) => ω n) ⁻¹' S n)) atTop (𝓝 0)) :
    Tendsto (fun n => Measure.infinitePi ν ((fun ω : (∀ j, X j) => ω n) ⁻¹' S n)) atTop (𝓝 0) := by
  simp only [infinitePi_preimage_eval] at h ⊢
  have hA := hc (fun n => toMeasurable (μ n) (S n)) (fun n => measurableSet_toMeasurable _ _)
    (by simpa only [measure_toMeasurable] using h)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun _ => zero_le)
    fun n => measure_mono (subset_toMeasurable _ _)

end GaussianLean
