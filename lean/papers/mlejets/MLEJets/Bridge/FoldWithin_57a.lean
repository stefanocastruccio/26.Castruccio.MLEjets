import MLEJets.Bridge.FoldExpC2_57a

/-!
# Termwise differentiation within a convex set (57a)

`hasFDerivWithinAt_tsum_57a`: a series differentiated term by term relative to any convex set `s` (no interior needed),
values and derivatives dominated on `s` by a summable sequence. For `lem:pc-nuis`: `s = K` compact convex.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Filter Topology

theorem hasFDerivWithinAt_tsum_57a {ι V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] {s : Set V} (hs : Convex ℝ s) {g : ι → V → W} {g' : ι → V → V →L[ℝ] W} {u : ι → ℝ}
    (hu : Summable u) (hd : ∀ i, ∀ z ∈ s, HasFDerivWithinAt (g i) (g' i z) s z)
    (hb0 : ∀ i, ∀ z ∈ s, ‖g i z‖ ≤ u i) (hb : ∀ i, ∀ z ∈ s, ‖g' i z‖ ≤ u i) {z₀ : V} (hz₀ : z₀ ∈ s) :
    HasFDerivWithinAt (fun z => ∑' i, g i z) (∑' i, g' i z₀) s z₀ := by
  have hs0 : ∀ z ∈ s, Summable fun i => g i z := fun z hz => Summable.of_norm_bounded hu fun i => hb0 i z hz
  have hs1 : Summable fun i => g' i z₀ := Summable.of_norm_bounded hu fun i => hb i z₀ hz₀
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨T, hT⟩ := ((tendsto_tsum_compl_atTop_zero u).eventually (gt_mem_nhds (show 0 < c / 4 by positivity))).exists
  have hfin : HasFDerivWithinAt (fun z => ∑ i ∈ T, g i z) (∑ i ∈ T, g' i z₀) s z₀ :=
    HasFDerivWithinAt.fun_sum fun i _ => hd i z₀ hz₀
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hfin
  filter_upwards [hfin (show 0 < c / 2 by positivity), self_mem_nhdsWithin] with z h1 hz
  set R : ι → W := fun i => g i z - g i z₀ - g' i z₀ (z - z₀)
  have hR : ∀ i, ‖R i‖ ≤ 2 * ‖z - z₀‖ * u i := fun i => by
    have h2 := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (hd i) (hb i) hz₀ hz
    have h3 : ‖g' i z₀ (z - z₀)‖ ≤ u i * ‖z - z₀‖ :=
      ((g' i z₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb i z₀ hz₀) (norm_nonneg _))
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hsR : Summable R := Summable.of_norm_bounded (hu.mul_left (2 * ‖z - z₀‖)) hR
  have happ : (∑' i, g' i z₀) (z - z₀) = ∑' i, g' i z₀ (z - z₀) :=
    ContinuousLinearMap.map_tsum (ContinuousLinearMap.apply ℝ W (z - z₀)) hs1
  have hsa : Summable fun i => g' i z₀ (z - z₀) := (ContinuousLinearMap.apply ℝ W (z - z₀)).summable hs1
  have e1 : (∑' i, g i z) - (∑' i, g i z₀) - (∑' i, g' i z₀) (z - z₀) = ∑' i, R i := by
    rw [happ, ((hs0 z hz).sub (hs0 z₀ hz₀)).tsum_sub hsa, (hs0 z hz).tsum_sub (hs0 z₀ hz₀)]
  have e2 : ∑ i ∈ T, R i = (∑ i ∈ T, g i z) - (∑ i ∈ T, g i z₀) - (∑ i ∈ T, g' i z₀) (z - z₀) := by
    have e3 : (∑ i ∈ T, g' i z₀) (z - z₀) = ∑ i ∈ T, g' i z₀ (z - z₀) :=
      map_sum (ContinuousLinearMap.apply ℝ W (z - z₀)) (fun i => g' i z₀) T
    rw [e3]
    simp only [R, Finset.sum_sub_distrib]
  have h4 : ‖∑' i : { i // i ∉ T }, R i‖ ≤ c / 2 * ‖z - z₀‖ := by
    have hsu : Summable fun i : { i // i ∉ T } => 2 * ‖z - z₀‖ * u i := (hu.mul_left _).subtype _
    refine (tsum_of_norm_bounded hsu.hasSum fun i => hR i).trans ?_
    rw [tsum_mul_left]
    have := mul_le_mul_of_nonneg_left hT.le (show 0 ≤ 2 * ‖z - z₀‖ by positivity)
    linarith
  show ‖(∑' i, g i z) - (∑' i, g i z₀) - (∑' i, g' i z₀) (z - z₀)‖ ≤ c * ‖z - z₀‖
  rw [e1, ← hsR.sum_add_tsum_subtype_compl T, e2]
  refine (norm_add_le _ _).trans ?_
  have h5 : ‖(∑ i ∈ T, g i z) - (∑ i ∈ T, g i z₀) - (∑ i ∈ T, g' i z₀) (z - z₀)‖ ≤ c / 2 * ‖z - z₀‖ := h1
  linarith

end MLEJets.Bridge
