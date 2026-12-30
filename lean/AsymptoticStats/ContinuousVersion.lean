import AsymptoticStats.EquicontVersion

/-!
# A version with continuous paths of the limit of an asymptotically equicontinuous field

(paper: `supp/tool_lik.tex`, `thm:lk-field`(iv): "`L` has a version with continuous paths on `H`".)

If `Xₙ(η) → L(η)` in probability for every `η ∈ H` (`H` a subset of a separable metric space), `Xₙ` is
asymptotically equicontinuous in probability on `H`, and the marginals `L(η)` are measurable, then `L` has a version
`L̃` (`L̃(η) = L(η)` a.s. for every `η`) with measurable marginals and **every** path continuous on `H`.

Construction: a countable dense `D ⊆ H`; a measurable full-measure set `G` on which the paths are uniformly continuous
on `D` (`AsymEquicontInProb.ae_uniformContinuousOn_limit`); on `G` the path is extended from `D` (`extendFrom`, limits
exist by uniform continuity and completeness of `ℝ`: `UniformContinuousOn.exists_tendsto_nhdsWithin`), off `G` it is
`0`. Identification: a.s. the path is uniformly continuous on `insert η D`, so the extension at `η` is `L(η)`.
Measurability: `L̃(η) = lim_j 1_G L(dⱼ)` for `dⱼ ∈ D`, `dⱼ → η`.

* `UniformContinuousOn.exists_tendsto_nhdsWithin`, `AsymEquicontInProb.exists_continuous_version`.

All class 1 (no `sorry`, no `axiom`).
-/

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal Uniformity

namespace AsymptoticStats

/-- A function uniformly continuous on `A` (into a complete space) has a limit within `A` at every point of
`closure A`. -/
theorem _root_.UniformContinuousOn.exists_tendsto_nhdsWithin {α β : Type*} [UniformSpace α] [UniformSpace β]
    [CompleteSpace β] {f : α → β} {A : Set α} (hf : UniformContinuousOn f A) {x : α} (hx : x ∈ closure A) :
    ∃ y, Tendsto f (𝓝[A] x) (𝓝 y) := by
  haveI : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine cauchy_map_iff_exists_tendsto.1 ⟨inferInstance, ?_⟩
  rw [prod_map_map_eq]
  have hle : 𝓝[A] x ×ˢ 𝓝[A] x ≤ 𝓤 α ⊓ 𝓟 (A ×ˢ A) := by
    refine le_inf ((Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds).trans cauchy_nhds.2) ?_
    rw [← prod_principal_principal]
    exact Filter.prod_mono inf_le_right inf_le_right
  exact (map_mono hle).trans hf

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*} [MetricSpace E]
  [TopologicalSpace.SeparableSpace E] {X : ℕ → E → Ω → ℝ} {Lf : E → Ω → ℝ} {H : Set E}

/-- **Continuous version of the limit field.** -/
theorem AsymEquicontInProb.exists_continuous_version
    (hEq : AsymEquicontInProb (Ω := fun _ => Ω) (fun _ => μ) X H)
    (hpt : ∀ η ∈ H, TendstoInMeasure μ (fun n => X n η) atTop (Lf η))
    (hmeas : ∀ η ∈ H, Measurable (Lf η)) :
    ∃ Lc : E → Ω → ℝ, (∀ η, Lc η =ᵐ[μ] Lf η) ∧ (∀ η ∈ H, Measurable (Lc η)) ∧
      ∀ ω, ContinuousOn (fun η => Lc η ω) H := by
  classical
  obtain ⟨D, hDH, hDc, hHD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace H).exists_countable_dense_subset
  have huc := hEq.ae_uniformContinuousOn_limit hpt hDH hDc
  set N := toMeasurable μ {ω | ¬ UniformContinuousOn (fun η => Lf η ω) D} with hNdef
  have hN0 : μ N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 huc
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  set G := Nᶜ with hGdef
  have hGm : MeasurableSet G := hNm.compl
  have hGuc : ∀ ω ∈ G, UniformContinuousOn (fun η => Lf η ω) D := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  have hGae : ∀ᵐ ω ∂μ, ω ∈ G := by
    rw [ae_iff]; simpa [hGdef] using hN0
  set ext : Ω → E → ℝ := fun ω => extendFrom D (fun η => Lf η ω)
  have hlim : ∀ ω ∈ G, ∀ η ∈ H, Tendsto (fun η => Lf η ω) (𝓝[D] η) (𝓝 (ext ω η)) := fun ω hω η hη =>
    tendsto_extendFrom ((hGuc ω hω).exists_tendsto_nhdsWithin (hHD hη))
  set Lc : E → Ω → ℝ := fun η ω => if η ∈ H then (if ω ∈ G then ext ω η else 0) else Lf η ω
  refine ⟨Lc, ?_, ?_, ?_⟩
  · -- identification
    intro η
    by_cases hη : η ∈ H
    · have hD' : insert η D ⊆ H := insert_subset hη hDH
      have huc' := hEq.ae_uniformContinuousOn_limit hpt hD' (hDc.insert η)
      filter_upwards [huc', hGae] with ω h1 hω
      have hcw : Tendsto (fun η => Lf η ω) (𝓝[D] η) (𝓝 (Lf η ω)) :=
        ((h1.continuousOn η (mem_insert _ _)).mono (subset_insert _ _))
      simp only [Lc, ite_eq_left hη, ite_eq_left hω, ext]
      exact extendFrom_eq (hHD hη) hcw
    · exact Eventually.of_forall fun ω => by simp only [Lc, ite_eq_right hη]
  · -- measurability
    intro η hη
    obtain ⟨u, huD, hu⟩ := mem_closure_iff_seq_limit.1 (hHD hη)
    refine measurable_of_tendsto_metrizable (f := fun j => G.indicator (Lf (u j)))
      (fun j => (hmeas _ (hDH (huD j))).indicator hGm) (tendsto_pi_nhds.2 fun ω => ?_)
    simp only [Lc, ite_eq_left hη]
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω, ite_eq_left hω]
      have hu' : Tendsto u atTop (𝓝[D] η) := tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall huD⟩
      exact (hlim ω hω η hη).comp hu'
    · simp only [indicator_of_notMem hω, ite_eq_right hω]
      exact tendsto_const_nhds
  · -- continuity of every path on `H`
    intro ω
    by_cases hω : ω ∈ G
    · refine (continuousOn_extendFrom hHD fun η hη => ⟨_, hlim ω hω η hη⟩).congr fun η hη => ?_
      simp only [Lc, ite_eq_left hη, ite_eq_left hω, ext]
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun η hη => ?_
      simp only [Lc, ite_eq_left hη, ite_eq_right hω]

end AsymptoticStats
