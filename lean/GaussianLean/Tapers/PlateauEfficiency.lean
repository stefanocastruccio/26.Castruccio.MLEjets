import GaussianLean.Tapers.CauchySchwarz
import GaussianLean.Tapers.Fourier

/-!
# Smooth plateau tapers with efficiency arbitrarily close to one

The remark after `lem:tv-gridsum` (MLE-jets paper, `supp/tool_test.tex`): "as `|∂D| = 0`, `0 ≤ χ ≤ 1` with `χ = 1`
on a compact `K' ⊂ D°` gives `eff(χ) ≥ |K'|²/|D|²`, arbitrarily close to `1`" (also microergodic paper,
Remark `rem:efficiency`).

* `exists_smooth_plateau`: for a compact `K` inside an open `V` of a finite-dimensional real normed space there is a
  `C^∞` function `0 ≤ χ ≤ 1`, `χ = 1` on `K`, with compact topological support inside `V` (Mathlib's
  `exists_contDiff_support_eq_eq_one_iff` on an open `U`, `K ⊆ U ⊆ closure U ⊆ V`, `closure U` compact);
* `exists_plateau_taper_eff_ge`: for every `ε > 0` and every measurable `D` with `0 < μ D < ∞` and
  `μ(∂D) = 0` (`μ` inner regular, finite on compacts) there is a `C^∞` taper `χ`, `0 ≤ χ ≤ 1`, with compact support
  inside `D°`, `χ ≢ 0` and `eff(χ) ≥ 1 - ε` (inner regularity on `D°` plus `eff_ge_of_plateau`);
* `exists_isTaper_eff_ge`: the same on a real inner product space of finite dimension with Lebesgue measure, in the
  form used by `lem:pc-lower` (`IsTaper χ`, `∃ x, χ x ≠ 0`).
-/

open MeasureTheory Set Topology
open scoped ENNReal ContDiff

namespace GaussianLean

section Plateau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Smooth plateau bump.** `K` compact `⊆ V` open: there is `χ ∈ C^∞`, `0 ≤ χ ≤ 1`, `χ = 1` on `K`, with
compact `tsupport χ ⊆ V`. -/
theorem exists_smooth_plateau {K V : Set E} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x, χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨U, hUo, hKU, hUV, hUc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨χ, hχ, hr, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hUo hK.isClosed hKU
  have hts : tsupport χ = closure U := by rw [tsupport, hs]
  refine ⟨χ, hχ, ?_, hts ▸ hUV, fun x => (hr ⟨x, rfl⟩).1, fun x => (hr ⟨x, rfl⟩).2,
    fun x hx => (h1 x).1 hx⟩
  rw [HasCompactSupport, hts]; exact hUc

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
  [μ.InnerRegularCompactLTTop]

/-- **`eff(χ)` arbitrarily close to `1`** (remark after `lem:tv-gridsum`): for `D` measurable, `0 < μ D < ∞`,
`μ(∂D) = 0`, and `ε > 0`, there is a `C^∞` taper `0 ≤ χ ≤ 1` with compact support inside `D°`, `χ ≢ 0` and
`eff(χ) ≥ 1 - ε`. -/
theorem exists_plateau_taper_eff_ge {D : Set E} (hD : MeasurableSet D) (hDfin : μ D ≠ ⊤) (hDpos : μ D ≠ 0)
    (hbd : μ (frontier D) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ interior D ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x, χ x ≤ 1) ∧ (∃ x, χ x ≠ 0) ∧ 1 - ε ≤ eff χ D μ := by
  -- `μ(D°) = μ(D)`
  have hint : μ (interior D) = μ D := by
    refine le_antisymm (measure_mono interior_subset) ?_
    calc μ D ≤ μ (interior D ∪ frontier D) := measure_mono fun x hx => by
          by_cases hi : x ∈ interior D
          · exact Or.inl hi
          · exact Or.inr ⟨subset_closure hx, hi⟩
      _ ≤ μ (interior D) + μ (frontier D) := measure_union_le _ _
      _ = μ (interior D) := by rw [hbd, add_zero]
  set e : ℝ := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  set VD := (μ D).toReal
  have hVD : 0 < VD := ENNReal.toReal_pos hDpos hDfin
  have hδ : ENNReal.ofReal (e / 2 * VD) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  obtain ⟨K, hKD, hKc, hK⟩ := isOpen_interior.measurableSet.exists_isCompact_lt_add
    (by rw [hint]; exact hDfin) hδ
  obtain ⟨χ, hχ, hcs, hts, h0, h1, hpl⟩ := exists_smooth_plateau hKc isOpen_interior hKD
  have hKfin : μ K ≠ ⊤ := hKc.measure_lt_top.ne
  -- `μ K ≥ (1 - e/2) μ D`
  have hKge : (1 - e / 2) * VD ≤ (μ K).toReal := by
    rw [hint] at hK
    have := ENNReal.toReal_mono (by finiteness) hK.le
    rw [ENNReal.toReal_add hKfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at this
    linarith
  have hKpos' : 0 < (μ K).toReal := lt_of_lt_of_le (by nlinarith) hKge
  have hKpos : μ K ≠ 0 := fun h => by simp [h] at hKpos'
  have hsupp : ∀ x, x ∉ D → χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (interior_subset (hts h))
  have hge := eff_ge_of_plateau hD hDfin hKc.measurableSet (hKD.trans interior_subset) hKpos χ
    hχ.continuous.measurable h0 h1 hpl hsupp
  obtain ⟨x0, hx0⟩ : K.Nonempty := by
    by_contra hne; rw [not_nonempty_iff_eq_empty] at hne; simp [hne] at hKpos
  refine ⟨χ, hχ, hcs, hts, h0, h1, ⟨x0, by rw [hpl x0 hx0]; exact one_ne_zero⟩, le_trans ?_ hge⟩
  have hr : 1 - e / 2 ≤ (μ K).toReal / VD := by rw [le_div_iff₀ hVD]; exact hKge
  have hr0 : 0 ≤ 1 - e / 2 := by linarith
  have := pow_le_pow_left₀ hr0 hr 2
  have hεe : 1 - ε ≤ 1 - e := by linarith [min_le_left ε 1]
  nlinarith

end Plateau

section Lebesgue

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Taper with `eff(χ) ≥ 1 - ε`** in the form of `lem:pc-lower` (`IsTaper χ`, `χ ≢ 0`), Lebesgue measure:
`D` measurable, `0 < |D| < ∞`, `|∂D| = 0`. -/
theorem exists_isTaper_eff_ge {D : Set V} (hD : MeasurableSet D) (hDfin : volume D ≠ ⊤) (hDpos : volume D ≠ 0)
    (hbd : volume (frontier D) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : V → ℝ, Taper.IsTaper χ ∧ tsupport χ ⊆ interior D ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ (∃ x, χ x ≠ 0) ∧
      1 - ε ≤ eff χ D volume := by
  obtain ⟨χ, hχ, hcs, hts, h0, h1, hne, he⟩ := exists_plateau_taper_eff_ge volume hD hDfin hDpos hbd hε
  exact ⟨χ, ⟨hχ, hcs⟩, hts, h0, h1, hne, he⟩

end Lebesgue

end GaussianLean
