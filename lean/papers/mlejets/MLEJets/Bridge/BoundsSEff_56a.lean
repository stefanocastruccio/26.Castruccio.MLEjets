import MLEJets.GridTaper.TaperEff

/-!
# `eff(χ)` is arbitrarily close to `1` (`cor:boundsS`(a))

For `D` bounded, measurable, `|D| > 0`, `|∂D| = 0` and every `ε > 0` there is a `C_c^∞` taper `χ` supported in `D`
(and in a cube) with `eff(χ) = (∫χ²)²/(|D|∫χ⁴) > 1 − ε`.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Set MeasureTheory Filter Topology Metric
open scoped Manifold

set_option maxHeartbeats 800000 in
theorem exists_effTap_gt_56a {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (hDf : volume (frontier D) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (χ : EuclideanSpace ℝ (Fin d) → ℝ) (Lc : ℝ), 0 < Lc ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∃ a : EuclideanSpace ℝ (Fin d), tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc}) ∧ tsupport χ ⊆ D ∧
      (∃ x, χ x ≠ 0) ∧ 1 - ε < MLEJets.TaperEff.effTap volume χ D := by
  have hcl : volume (closure D) ≠ ⊤ := hDb.closure.measure_lt_top.ne
  have hle : volume (closure D) ≤ volume (interior D) := by
    have h1 : closure D ⊆ interior D ∪ frontier D := by rw [closure_eq_interior_union_frontier]
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    rw [hDf, add_zero]
  have hi : volume (interior D) = volume (closure D) := le_antisymm (measure_mono (interior_subset.trans subset_closure)) hle
  have hV : volume.real D = (volume (closure D)).toReal := by
    rw [measureReal_def]; congr 1
    exact le_antisymm (measure_mono subset_closure) (hle.trans (measure_mono interior_subset))
  set V := (volume (closure D)).toReal
  -- a compact set of almost full volume
  have hlt : ENNReal.ofReal (max 0 (1 - ε) * V) < volume (interior D) := by
    rw [hi, ← ENNReal.ofReal_toReal hcl]
    refine (ENNReal.ofReal_lt_ofReal_iff hD0).2 ?_
    have : max 0 (1 - ε) < 1 := max_lt one_pos (by linarith)
    calc _ < 1 * V := mul_lt_mul_of_pos_right this hD0
      _ = _ := one_mul _
  obtain ⟨K, hKs, hK, hKv⟩ := isOpen_interior.exists_lt_isCompact hlt
  obtain ⟨K', hK', hKK', hK'D⟩ := exists_compact_between hK isOpen_interior hKs
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
    (isOpen_interior (s := K')).isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKK')
  have hfs : ContDiff ℝ (⊤ : ℕ∞) (f : EuclideanSpace ℝ (Fin d) → ℝ) := f.contMDiff.contDiff
  have hsupp : tsupport (f : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ K' := by
    refine closure_minimal (fun x hx => ?_) hK'.isClosed
    by_contra h
    exact hx (hf0 (fun h' => h (interior_subset h')))
  have hcs : HasCompactSupport (f : EuclideanSpace ℝ (Fin d) → ℝ) := hK'.of_isClosed_subset (isClosed_tsupport _) hsupp
  have hKpos : 0 < volume.real K := by
    refine ENNReal.toReal_pos (lt_of_le_of_lt bot_le hKv).ne' hK.measure_lt_top.ne
  have hKne : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hKpos; simp at hKpos
  obtain ⟨R, hR⟩ := hDb.subset_closedBall 0
  have hsD : tsupport (f : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ D := hsupp.trans (hK'D.trans interior_subset)
  refine ⟨f, 2 * (|R| + 1), by positivity, hfs, hcs, ⟨WithLp.toLp 2 fun _ => -(|R| + 1), fun x hx i => ?_⟩, hsD, ?_, ?_⟩
  · have h1 : ‖x‖ ≤ R := by simpa using hR (hsD hx)
    have h2 := (PiLp.norm_apply_le x i).trans h1
    rw [Real.norm_eq_abs] at h2
    have h3 := abs_le.1 (h2.trans (le_abs_self R))
    constructor
    · show -(|R| + 1) ≤ _; linarith [h3.1]
    · show _ ≤ -(|R| + 1) + _; linarith [h3.2]
  · obtain ⟨x, hx⟩ := hKne
    exact ⟨x, by rw [hf1 hx]; exact one_ne_zero⟩
  · have i2 : Integrable (fun x => f x ^ 2) := (show Continuous (fun x => f x ^ 2) from hfs.continuous.pow 2).integrable_of_hasCompactSupport
      (hcs.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
    have i4 : Integrable (fun x => f x ^ 4) := (show Continuous (fun x => f x ^ 4) from hfs.continuous.pow 4).integrable_of_hasCompactSupport
      (hcs.comp_left (g := fun t : ℝ => t ^ 4) (by simp))
    have h2 : volume.real K ≤ ∫ x, f x ^ 2 := by
      calc volume.real K = ∫ x in K, f x ^ 2 := by
            rw [setIntegral_congr_fun (g := fun _ => (1 : ℝ)) hK.measurableSet (fun x hx => by simp [hf1 hx])]
            simp
        _ ≤ _ := setIntegral_le_integral i2 (Eventually.of_forall fun x => sq_nonneg _)
    have h4 : ∫ x, f x ^ 4 ≤ ∫ x, f x ^ 2 := integral_mono i4 i2 fun x => by
      obtain ⟨h5, h6⟩ := hf x
      exact pow_le_pow_of_le_one h5 h6 (by norm_num)
    have h40 : 0 < ∫ x, f x ^ 4 := by
      have : volume.real K ≤ ∫ x, f x ^ 4 := by
        calc volume.real K = ∫ x in K, f x ^ 4 := by
              rw [setIntegral_congr_fun (g := fun _ => (1 : ℝ)) hK.measurableSet (fun x hx => by simp [hf1 hx])]
              simp
          _ ≤ _ := setIntegral_le_integral i4 (Eventually.of_forall fun x => by positivity)
      linarith
    have h7 : (1 - ε) * V < volume.real K := by
      have h8 := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hK.measure_lt_top.ne).1 hKv
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hD0.le).trans_lt h8
    unfold MLEJets.TaperEff.effTap
    rw [hV, lt_div_iff₀ (by positivity)]
    set I2 := ∫ x, f x ^ 2
    set I4 := ∫ x, f x ^ 4
    have h9 : (1 - ε) * V < I2 := h7.trans_le h2
    nlinarith [mul_lt_mul_of_pos_right h9 h40, mul_le_mul_of_nonneg_left h4 (hKpos.le.trans h2)]

end MLEJets.Bridge
