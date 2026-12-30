import GaussianLean.Lattice.FoldSumV

/-!
# Measurability of a parameter derivative from measurability on a convex set

`measurable_apply_of_hasFDerivAt` needs `g(p,·)` measurable for `p` in a neighbourhood of `p₀`. When the parameter
set `C` is convex with nonempty interior and `p₀ ∈ C` (possibly on the boundary), measurability on `C` suffices:
`L x (w - p₀)` is a limit of difference quotients along `p₀ + t(w - p₀) ∈ C` for `w ∈ C`, and every direction `v` is
`δ⁻¹((w₀ + δv - p₀) - (w₀ - p₀))` with `w₀`, `w₀ + δv` interior.

* `measurable_apply_of_hasFDerivAt_convex`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace GaussianLean

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Measurability of a parameter derivative from measurability on a convex set with nonempty interior.** -/
theorem measurable_apply_of_hasFDerivAt_convex {α : Type*} [MeasurableSpace α] {g : E → α → ℝ}
    {L : α → E →L[ℝ] ℝ} {C : Set E} (hC : Convex ℝ C) (hint : (interior C).Nonempty) {p₀ : E} (hp₀ : p₀ ∈ C)
    (hd : ∀ x, HasFDerivAt (fun p => g p x) (L x) p₀) (hm : ∀ p ∈ C, Measurable (g p)) (v : E) :
    Measurable fun x => L x v := by
  have ht0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1))) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall fun k => by
      simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
  -- directions into `C`
  have hdir : ∀ w ∈ C, Measurable fun x => L x (w - p₀) := fun w hw => by
    refine measurable_of_tendsto_metrizable (f := fun k x => (1 / ((k : ℝ) + 1))⁻¹ *
      (g (p₀ + (1 / ((k : ℝ) + 1)) • (w - p₀)) x - g p₀ x)) (fun k => ?_) ?_
    · have hmem : p₀ + (1 / ((k : ℝ) + 1)) • (w - p₀) ∈ C := hC.add_smul_sub_mem hp₀ hw
        ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
      exact ((hm _ hmem).sub (hm _ hp₀)).const_mul _
    · rw [tendsto_pi_nhds]; intro x
      have hda : HasDerivAt (fun t : ℝ => g (p₀ + t • (w - p₀)) x) (L x (w - p₀)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => p₀ + t • (w - p₀)) (w - p₀) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - p₀)).const_add p₀
        have hd' : HasFDerivAt (fun p => g p x) (L x) (p₀ + (0 : ℝ) • (w - p₀)) := by simpa using hd x
        have := hd'.comp_hasDerivAt (0 : ℝ) h1
        simpa [Function.comp_def] using this
      have := (hasDerivAt_iff_tendsto_slope_zero.1 hda).comp ht
      simpa [Function.comp_def] using this
  -- an interior point and a small step along `v`
  obtain ⟨w₀, hw₀⟩ := hint
  have hc : Tendsto (fun δ : ℝ => w₀ + δ • v) (𝓝 0) (𝓝 w₀) := by
    simpa using (tendsto_const_nhds (x := w₀)).add ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const v)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), w₀ + δ • v ∈ interior C ∧ 0 < δ :=
    ((hc.eventually (isOpen_interior.mem_nhds hw₀)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨δ, hδC, hδ⟩ := hev.exists
  have e : (fun x => L x v) = fun x => δ⁻¹ * (L x ((w₀ + δ • v) - p₀) - L x (w₀ - p₀)) := by
    funext x
    rw [← map_sub, show (w₀ + δ • v - p₀) - (w₀ - p₀) = δ • v by abel, map_smul, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
  rw [e]
  exact ((hdir _ (interior_subset hδC)).sub (hdir _ (interior_subset hw₀))).const_mul _

end GaussianLean
