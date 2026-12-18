import Mathlib
import GaussianLean.Elementary.BandSeparation
import GaussianLean.Lattice.RayAnalytic

/-!
# Band condition for the lattice power sums `Ψ_b` (the Matérn band condition)

(MLE-jets paper, `lem:bandmatern`, `supp/part3.tex`.)

For `d ≥ 1`, `[β₋, β₊] ⊂ (d/2, ∞)`, `β₀ ∈ [β₋, β₊]`, the annulus `A = {π/4 ≤ |w| ≤ π/2}`,
`Ψ_b(w) = ∑_{q∈ℤ^d}|w + 2πq|^{-2b}` (`latPowSum`) and `φ_β = log(Ψ_β/Ψ_{β₀})`, there is `c > 0` with
`inf_a ∫_A min{(φ_β - a)², 1} dw ≥ c min{(β - β₀)², 1}` for all `β ∈ [β₋, β₊]` (`latPowSum_band`).

The proof assembles
* Step 1 (regularity): joint continuity of `Ψ_b(w)` and `∂_bΨ_b(w)` and differentiation in `b`
  (`Lattice/FullPowerSums`), holomorphy along rays (`Lattice/RayAnalytic`);
* Step 2 (no constancy): `latPowSum_ray_not_prop`, `latPowSumD_ray_not_prop` (identity theorem and the
  singularity at `w = 0`), transferred from a.e. on `A` to the open annulus by continuity;
* Steps 3–4 (compactness and the first-order expansion): the abstract `band_separation_iInf`
  (`Elementary/BandSeparation`), with the expansion from the mean value inequality and uniform continuity
  of `∂_b log Ψ_b` on `[β₋, β₊] × A`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped Real

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- The closed annulus `A = {π/4 ≤ |w| ≤ π/2}`. -/
def bandAnnulus (d : ℕ) : Set (Freq d) := {w | π / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ π / 2}

/-- The open annulus `{π/4 < |w| < π/2}`. -/
def bandAnnulusOpen (d : ℕ) : Set (Freq d) := {w | π / 4 < ‖w‖ ∧ ‖w‖ < π / 2}

lemma isClosed_bandAnnulus : IsClosed (bandAnnulus d) := by
  simp only [bandAnnulus, ofPred_and]
  exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

lemma isCompact_bandAnnulus : IsCompact (bandAnnulus d) :=
  (isCompact_closedBall (0 : Freq d) (π / 2)).of_isClosed_subset isClosed_bandAnnulus fun _ hw =>
    mem_closedBall_zero_iff.2 hw.2

lemma isOpen_bandAnnulusOpen : IsOpen (bandAnnulusOpen d) := by
  simp only [bandAnnulusOpen, ofPred_and]
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma bandAnnulusOpen_subset : bandAnnulusOpen d ⊆ bandAnnulus d := fun _ hw => ⟨hw.1.le, hw.2.le⟩

lemma bandAnnulus_norm {w : Freq d} (hw : w ∈ bandAnnulus d) : ‖w‖ ≤ π ∧ w ≠ 0 := by
  have := Real.pi_pos
  refine ⟨by linarith [hw.2], fun h => ?_⟩
  have := hw.1; rw [h, norm_zero] at this; linarith

lemma bandAnnulus_sub_latDom {b₀ : ℝ} (I : Set ℝ) (hI : I ⊆ Ici b₀) :
    I ×ˢ bandAnnulus d ⊆ latDom b₀ := fun _ hx =>
  ⟨hI hx.1, mem_closedBall_zero_iff.2 (bandAnnulus_norm hx.2).1, (bandAnnulus_norm hx.2).2⟩

/-- **Band condition for the lattice power sums** (`lem:bandmatern`). -/
theorem latPowSum_band (hd : 0 < d) {βm βp β₀ : ℝ} (hβm : (d : ℝ) / 2 < βm) (hβ₀ : β₀ ∈ Icc βm βp) :
    ∃ c > 0, ∀ β ∈ Icc βm βp, c * min ((β - β₀) ^ 2) 1 ≤
      ⨅ a : ℝ, ∫ w in bandAnnulus d,
        min ((Real.log (latPowSum β w / latPowSum β₀ w) - a) ^ 2) 1 := by
  set I := Icc βm βp
  set A := bandAnnulus d
  have hm : (d : ℝ) < 2 * βm := by linarith
  have hbI : ∀ b ∈ I, (d : ℝ) < 2 * b := fun b hb => by linarith [hb.1]
  have hb₀ : (d : ℝ) < 2 * β₀ := hbI β₀ hβ₀
  have hIsub : I ⊆ Ici βm := fun b hb => hb.1
  set K := I ×ˢ A
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_bandAnnulus
  have hKsub : K ⊆ latDom βm := bandAnnulus_sub_latDom I hIsub
  have hAm : MeasurableSet A := isClosed_bandAnnulus.measurableSet
  -- continuity
  have hΨ : ContinuousOn (fun x : ℝ × Freq d => latPowSum x.1 x.2) K :=
    (continuousOn_latPowSum hm).mono hKsub
  have hΨ₀ : ContinuousOn (fun x : ℝ × Freq d => latPowSum β₀ x.2) K :=
    ContinuousOn.comp (g := latPowSum β₀) (f := Prod.snd) (continuousOn_latPowSum_left hb₀)
      continuous_snd.continuousOn fun x hx =>
        ⟨mem_closedBall_zero_iff.2 (bandAnnulus_norm hx.2).1, (bandAnnulus_norm hx.2).2⟩
  have hpos : ∀ x ∈ K, 0 < latPowSum x.1 x.2 := fun x hx =>
    latPowSum_pos (hbI _ hx.1) (bandAnnulus_norm hx.2).1 (bandAnnulus_norm hx.2).2
  have hpos₀ : ∀ w ∈ A, 0 < latPowSum β₀ w := fun w hw =>
    latPowSum_pos hb₀ (bandAnnulus_norm hw).1 (bandAnnulus_norm hw).2
  have hΦ : ContinuousOn (fun x : ℝ × Freq d => Real.log (latPowSum x.1 x.2 / latPowSum β₀ x.2)) K :=
    (hΨ.div hΨ₀ fun x hx => (hpos₀ _ hx.2).ne').log fun x hx =>
      (div_pos (hpos x hx) (hpos₀ _ hx.2)).ne'
  have hΛ : ContinuousOn (fun x : ℝ × Freq d => latPowSumD x.1 x.2 / latPowSum x.1 x.2) K :=
    ((continuousOn_latPowSumD hm).mono hKsub).div hΨ fun x hx => (hpos x hx).ne'
  set φ : ℝ → Freq d → ℝ := fun β w => Real.log (latPowSum β w / latPowSum β₀ w)
  set ψ : Freq d → ℝ := fun w => latPowSumD β₀ w / latPowSum β₀ w
  have hφw : ∀ β ∈ I, ContinuousOn (φ β) A := fun β hβ =>
    ContinuousOn.comp (g := fun x : ℝ × Freq d => Real.log (latPowSum x.1 x.2 / latPowSum β₀ x.2))
      (f := fun w : Freq d => ((β, w) : ℝ × Freq d)) hΦ
      (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨hβ, hw⟩
  have hφβ : ∀ w ∈ A, ContinuousOn (fun β => φ β w) I := fun w hw =>
    ContinuousOn.comp (g := fun x : ℝ × Freq d => Real.log (latPowSum x.1 x.2 / latPowSum β₀ x.2))
      (f := fun β : ℝ => ((β, w) : ℝ × Freq d)) hΦ
      (continuous_id.prodMk continuous_const).continuousOn fun β hβ => ⟨hβ, hw⟩
  have hψw : ContinuousOn ψ A :=
    ContinuousOn.comp (g := fun x : ℝ × Freq d => latPowSumD x.1 x.2 / latPowSum x.1 x.2)
      (f := fun w : Freq d => ((β₀, w) : ℝ × Freq d)) hΛ
      (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨hβ₀, hw⟩
  have hφdef : ∀ β w, φ β w = Real.log (latPowSum β w / latPowSum β₀ w) := fun _ _ => rfl
  have hψdef : ∀ w, ψ w = latPowSumD β₀ w / latPowSum β₀ w := fun _ => rfl
  clear_value φ ψ
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hΦ
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hΛ
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.2 isCompact_bandAnnulus.measure_lt_top.ne
  -- a unit vector
  obtain ⟨e, he⟩ : ∃ e : Freq d, ‖e‖ = 1 :=
    ⟨_, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩⟩
  have hray : ∀ t : ℝ, π / 4 < t → t < π / 2 → t • e ∈ bandAnnulusOpen d := fun t h1 h2 => by
    have := norm_smul_unit he (t := t) (by linarith [Real.pi_pos])
    exact ⟨by rw [this]; exact h1, by rw [this]; exact h2⟩
  -- vanishing of an integral of a continuous nonnegative function forces vanishing on the open annulus
  have hzero : ∀ F : Freq d → ℝ, ContinuousOn F A → (∀ w, 0 ≤ F w) → (∀ w, F w ≤ 1 + F w) →
      ∀ B : ℝ, (∀ w ∈ A, |F w| ≤ B) → ¬ 0 < ∫ w in A, F w → ∀ w ∈ bandAnnulusOpen d, F w = 0 := by
    intro F hF hF0 _ B hB hnot
    have hint : Integrable F (volume.restrict A) :=
      Integrable.of_bound (hF.aestronglyMeasurable hAm) B
        ((ae_restrict_iff' hAm).2 (Eventually.of_forall fun w hw => by
          rw [Real.norm_eq_abs]; exact hB w hw))
    have h0 : ∫ w in A, F w = 0 :=
      le_antisymm (not_lt.1 hnot) (integral_nonneg hF0)
    have hae := (integral_eq_zero_iff_of_nonneg (fun w => hF0 w) hint).1 h0
    have hae' : F =ᵐ[volume.restrict (bandAnnulusOpen d)] 0 :=
      ae_restrict_of_ae_restrict_of_subset bandAnnulusOpen_subset hae
    exact Measure.eqOn_open_of_ae_eq hae' isOpen_bandAnnulusOpen (hF.mono bandAnnulusOpen_subset)
      continuousOn_const
  simp only [← hφdef]
  refine band_separation_iInf (volume.restrict A) isCompact_Icc (β₀ := β₀) φ ψ (M := M) (C := C)
    (fun β hβ => (hφw β hβ).aestronglyMeasurable hAm)
    ((ae_restrict_iff' hAm).2 (Eventually.of_forall hφβ))
    (fun β hβ => (ae_restrict_iff' hAm).2 (Eventually.of_forall fun w hw => by
      have h := hM (β, w) ⟨hβ, hw⟩
      rw [Real.norm_eq_abs] at h
      rw [hφdef]; exact h))
    (hψw.aestronglyMeasurable hAm)
    ((ae_restrict_iff' hAm).2 (Eventually.of_forall fun w hw => by
      have h := hC (β₀, w) ⟨hβ₀, hw⟩
      rw [Real.norm_eq_abs] at h
      rw [hψdef]; exact h))
    ?_ ?_ ?_
  · -- first-order expansion (Step 4)
    intro η hη
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
      (hKc.uniformContinuousOn_of_continuous hΛ) η hη
    refine ⟨δ, hδ, fun β hβ hβδ => (ae_restrict_iff' hAm).2 (Eventually.of_forall fun w hw => ?_)⟩
    have hseg : uIcc β₀ β ⊆ I := uIcc_subset_Icc hβ₀ hβ
    have hderiv : ∀ b ∈ uIcc β₀ β, HasDerivWithinAt
        (fun b => Real.log (latPowSum b w) - (b - β₀) * ψ w)
        (latPowSumD b w / latPowSum b w - ψ w) (uIcc β₀ β) b := by
      intro b hb
      have hbI' := hseg hb
      have h1 := (hasDerivAt_latPowSum (hbI b hbI') (bandAnnulus_norm hw).1
        (bandAnnulus_norm hw).2).log (hpos (b, w) ⟨hbI', hw⟩).ne'
      have h2 := ((hasDerivAt_id b).sub_const β₀).mul_const (ψ w)
      exact ((h1.sub h2).congr_deriv (by simp)).hasDerivWithinAt
    have hbound : ∀ b ∈ uIcc β₀ β, ‖latPowSumD b w / latPowSum b w - ψ w‖ ≤ η := by
      intro b hb
      have hd' : dist (b, w) (β₀, w) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        exact lt_of_le_of_lt (max_le (abs_sub_left_of_mem_uIcc hb) (abs_nonneg _)) hβδ
      have := hδ' (b, w) ⟨hseg hb, hw⟩ (β₀, w) ⟨hβ₀, hw⟩ hd'
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs, hψdef]
      exact this.le
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_uIcc β₀ β)
      left_mem_uIcc right_mem_uIcc
    have e1 : φ β w - (β - β₀) * ψ w = (Real.log (latPowSum β w) - (β - β₀) * ψ w) -
        (Real.log (latPowSum β₀ w) - (β₀ - β₀) * ψ w) := by
      rw [hφdef, Real.log_div (hpos (β, w) ⟨hβ, hw⟩).ne' (hpos₀ w hw).ne']
      ring
    rw [e1, ← Real.norm_eq_abs, ← Real.norm_eq_abs (β - β₀)]
    exact key
  · -- `φ_β` is not a.e. constant for `β ≠ β₀` (Steps 2–3)
    intro β hβ hne a
    by_contra hnot
    have hc2 : ContinuousOn (fun w => (φ β w - a) ^ 2) A := ((hφw β hβ).sub continuousOn_const).pow 2
    have hcm : ContinuousOn (fun w => min ((φ β w - a) ^ 2) 1) A :=
      ContinuousOn.comp (g := fun p : ℝ × ℝ => min p.1 p.2) (f := fun w => ((φ β w - a) ^ 2, (1 : ℝ)))
        continuous_min.continuousOn (hc2.prodMk continuousOn_const) (mapsTo_univ _ _)
    have hF := hzero (fun w => min ((φ β w - a) ^ 2) 1) hcm
      (fun w => minSq_nonneg _) (fun w => by linarith [minSq_nonneg (φ β w - a)]) 1
      (fun w _ => by rw [abs_of_nonneg (minSq_nonneg _)]; exact minSq_le_one _) hnot
    refine latPowSum_ray_not_prop (hbI β hβ) hb₀ hne he (Real.exp a) fun t h1 h2 => ?_
    have hw := hray t h1 h2
    have hwA := bandAnnulusOpen_subset hw
    have h0 := hF _ hw
    have hsq : (φ β (t • e) - a) ^ 2 = 0 := by
      rcases min_eq_iff.1 h0 with h | h
      · exact h.1
      · exact absurd h.1 one_ne_zero
    have hφa : φ β (t • e) = a := by nlinarith [sq_nonneg (φ β (t • e) - a)]
    have hp := hpos (β, t • e) ⟨hβ, hwA⟩
    have hp₀ := hpos₀ _ hwA
    rw [hφdef] at hφa
    have := Real.exp_log (div_pos hp hp₀)
    rw [hφa] at this
    field_simp at this
    linarith
  · -- `ψ` is not a.e. constant (Steps 2–3)
    intro a
    by_contra hnot
    obtain ⟨B, hB⟩ := isCompact_bandAnnulus.exists_bound_of_continuousOn
      ((hψw.sub continuousOn_const).pow 2)
    have hF := hzero (fun w => (ψ w - a) ^ 2) ((hψw.sub continuousOn_const).pow 2)
      (fun w => sq_nonneg _) (fun w => by linarith [sq_nonneg (ψ w - a)]) B
      (fun w hw => by simpa [Real.norm_eq_abs] using hB w hw) hnot
    refine latPowSumD_ray_not_prop hb₀ he a fun t h1 h2 => ?_
    have hw := hray t h1 h2
    have hwA := bandAnnulusOpen_subset hw
    have hsq := hF _ hw
    have hψa : ψ (t • e) = a := by nlinarith [sq_nonneg (ψ (t • e) - a)]
    have hp₀ := hpos₀ _ hwA
    rw [hψdef] at hψa
    field_simp at hψa
    linarith

end GaussianLean
