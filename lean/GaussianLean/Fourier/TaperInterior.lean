import GaussianLean.Fourier.TaperChristoffel
import GaussianLean.Tapers.CubeExponentials

/-!
# Tapers with support in the interior, filling a set; compact sets in cubes

* `exists_taper_interior`: for bounded `D` with `|∂D| = 0` and `ε > 0`, a taper `0 ≤ χ ≤ 1` with
  `supp χ ⊆ D°` (closed support) and `∫χ² ≥ |D̄| − ε` (the construction of `exists_taper_vol`, recording that `χ = 1`
  on a compact set of volume `≥ |D̄| − ε` and that its closed support lies in `D°`).
* `exists_cube_of_isBounded`: a bounded set of `ℝ^d` lies in a cube `∏[a_i, a_i + L]`, `L > 0`.
-/

noncomputable section

namespace GaussianLean.TaperChristoffel

open MeasureTheory Set GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Tapers in `D°` filling `D`**: `0 ≤ χ ≤ 1`, `tsupport χ ⊆ D°`, `∫χ² ≥ |D̄| − ε`. -/
theorem exists_taper_interior {D : Set E} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ χ : E → ℝ, IsTaper χ ∧ tsupport χ ⊆ interior D ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (volume (closure D)).toReal - ε ≤ ∫ x, χ x ^ 2 := by
  have hfin : volume (closure D) < ⊤ := hD.closure.measure_lt_top
  by_cases hsmall : (volume (closure D)).toReal ≤ ε
  · refine ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero⟩, by simp, fun x => ⟨le_rfl, zero_le_one⟩,
      by simp; linarith⟩
  push Not at hsmall
  have hint : volume (interior D) = volume (closure D) := by
    refine le_antisymm (measure_mono interior_subset_closure) ?_
    calc volume (closure D) ≤ volume (interior D ∪ frontier D) := by
          refine measure_mono fun x hx => ?_
          by_cases hi : x ∈ interior D
          · exact Or.inl hi
          · exact Or.inr ⟨hx, hi⟩
      _ ≤ volume (interior D) + volume (frontier D) := measure_union_le _ _
      _ = volume (interior D) := by rw [hfr, add_zero]
  set r := ENNReal.ofReal ((volume (closure D)).toReal - ε)
  have hr : r < volume (interior D) := by
    rw [hint]
    refine (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hfin.ne).2 (by linarith)
  obtain ⟨K, hKU, hK, hrK⟩ := isOpen_interior.exists_lt_isCompact hr
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK isOpen_interior hKU
  obtain ⟨χ, hχs, hχr, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    hV.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKV)
  have hbd : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => hχr (mem_range_self x)
  have hsupV : Function.support χ ⊆ V := fun x hx => by
    by_contra hxV; exact hx ((hχ0 x).1 hxV)
  have hts : tsupport χ ⊆ closure V := closure_mono hsupV
  have hcs : HasCompactSupport χ := hVc.of_isClosed_subset (isClosed_tsupport _) hts
  have hT : IsTaper χ := ⟨hχs, hcs⟩
  have hcont : Continuous χ := hχs.continuous
  have hI2 : Integrable fun x => χ x ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (f := fun x => χ x ^ 2) (hcont.pow 2)
      (hcs.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num))
  refine ⟨χ, hT, hts.trans hVU, hbd, ?_⟩
  have hKfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  calc (volume (closure D)).toReal - ε = r.toReal := (ENNReal.toReal_ofReal (by linarith)).symm
    _ ≤ (volume K).toReal := ENNReal.toReal_mono hKfin hrK.le
    _ = ∫ x in K, χ x ^ 2 := by
        rw [setIntegral_congr_fun hK.measurableSet (g := fun _ => (1 : ℝ)) fun x hx => by
          simp [(hχ1 x).1 hx]]
        simp [Measure.real]
    _ ≤ ∫ x, χ x ^ 2 := setIntegral_le_integral hI2 (Filter.Eventually.of_forall fun x => sq_nonneg _)

/-- A bounded set of `ℝ^d` lies in a cube `∏[a_i, a_i + L]` with `L > 0`. -/
theorem exists_cube_of_isBounded {S : Set E} (hS : Bornology.IsBounded S) :
    ∃ (a : Fin d → ℝ) (L : ℝ), 0 < L ∧ S ⊆ cube a L := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  set R' := max R 1
  refine ⟨fun _ => -R', 2 * R', by positivity, fun x hx i => ?_⟩
  have h1 := hR hx
  rw [Metric.mem_closedBall, dist_zero_right] at h1
  have h2 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at h2
  have h3 := abs_le.1 (h2.trans (h1.trans (le_max_left R 1)))
  constructor <;> linarith [h3.1, h3.2]

end GaussianLean.TaperChristoffel
