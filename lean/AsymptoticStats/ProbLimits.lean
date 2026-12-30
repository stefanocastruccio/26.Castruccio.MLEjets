import AsymptoticStats.Basic

/-!
# The `o_P(1)` / `O_P(1)` calculus

Stochastic order symbols on a **sequence of measure spaces** `(Ω n, Pₙ)` (van der Vaart 1998, §2.2), for the definitions
`ConvP` (`Xₙ = o_P(1)`) and `BddP` (`Xₙ = O_P(1)`) of `AsymptoticStats.Basic`, which use measures of arbitrary sets
(outer probabilities), so that no measurability is needed except for the moment (Markov/Chebyshev) bounds.

## Main results

* Monotonicity: `ConvP.of_abs_le_mul`, `ConvP.of_abs_le`, `BddP.of_abs_le` (domination holding a.e., eventually in `n`);
  `ConvP.neg`, `ConvP.abs`, `ConvP.const_mul`, `ConvP.zero`, `ConvP.of_tendsto` (deterministic sequences).
* Algebra: `ConvP.add`, `ConvP.sub`, `ConvP.sum`, `BddP.add`, `BddP.sum`, `BddP.of_bound`, `BddP.const`,
  `ConvP.bddP` (`o_P(1) ⇒ O_P(1)`), `ConvP.mul_bddP`, `BddP.mul_convP`, `BddP.mul`, `ConvP.mul`.
* Vectors: `convP_norm_iff` (`‖Xₙ‖ = o_P(1)` iff every coordinate is, sup norm on `ι → ℝ`), `bddP_norm_iff`.
* Moment bounds: `ConvP.of_lintegral_sq`, `ConvP.of_integral_sq` (Chebyshev), `BddP.of_lintegral_sq_le`,
  `BddP.of_integral_sq_le`.
* Contiguity: `Contig.refl`, `Contig.trans`, `MutContig.symm`, `ConvP.of_contig`, `BddP.of_contig`
  (the latter by a diagonal/subsequence argument).
* Bridge to Mathlib: `convP_const_iff_tendstoInMeasure` (fixed space and measure: `ConvP` is
  `MeasureTheory.TendstoInMeasure` to `0`).

## Relation to Mathlib

Mathlib has convergence in measure on a *single* measure space (`MeasureTheory.TendstoInMeasure`) but no stochastic
order symbols, no notion of `O_P(1)` (uniform tightness of a sequence of real random variables on varying spaces), and no
contiguity. Everything here except the bridge lemma is new relative to Mathlib.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal

namespace AsymptoticStats

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q R : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → ℝ}

/-! ### Monotonicity and simple sequences -/

/-- If `|Xₙ| ≤ C |Yₙ|` `Pₙ`-a.e., eventually in `n`, and `Yₙ = o_P(1)`, then `Xₙ = o_P(1)`. -/
theorem ConvP.of_abs_le_mul (hY : ConvP P Y) (C : ℝ)
    (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, |X n ω| ≤ C * |Y n ω|) : ConvP P X := by
  intro ε hε
  have hC : 0 < |C| + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY (ε / (|C| + 1)) (by positivity))
    (Eventually.of_forall fun _ => zero_le) (h.mono fun n hn => measure_mono_ae ?_)
  filter_upwards [hn] with ω hω hεω
  change ε ≤ |X n ω| at hεω
  rw [div_le_iff₀ hC]
  have : C * |Y n ω| ≤ |Y n ω| * (|C| + 1) := by
    nlinarith [le_abs_self C, abs_nonneg (Y n ω)]
  linarith

/-- If `|Xₙ| ≤ |Yₙ|` `Pₙ`-a.e., eventually in `n`, and `Yₙ = o_P(1)`, then `Xₙ = o_P(1)`. -/
theorem ConvP.of_abs_le_ae (hY : ConvP P Y) (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, |X n ω| ≤ |Y n ω|) :
    ConvP P X :=
  hY.of_abs_le_mul 1 (by simpa using h)

/-- If `|Xₙ| ≤ |Yₙ|` pointwise and `Yₙ = o_P(1)`, then `Xₙ = o_P(1)`. -/
theorem ConvP.of_abs_le (hY : ConvP P Y) (h : ∀ n ω, |X n ω| ≤ |Y n ω|) : ConvP P X :=
  hY.of_abs_le_ae (Eventually.of_forall fun n => ae_of_all _ (h n))

/-- `ConvP` only depends on `|Xₙ|`, a.e. and eventually in `n`. -/
theorem ConvP.congr_abs (hY : ConvP P Y) (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, |X n ω| = |Y n ω|) :
    ConvP P X :=
  hY.of_abs_le_ae (h.mono fun _ hn => hn.mono fun _ h => h.le)

/-- If `|Xₙ| ≤ |Yₙ|` `Pₙ`-a.e., eventually in `n`, and `Yₙ = O_P(1)`, then `Xₙ = O_P(1)`. -/
theorem BddP.of_abs_le_ae (hY : BddP P Y) (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, |X n ω| ≤ |Y n ω|) :
    BddP P X := by
  intro ε hε
  obtain ⟨M, hM⟩ := hY ε hε
  refine ⟨M, (hM.and h).mono fun n ⟨hn, hn'⟩ => le_trans (measure_mono_ae ?_) hn⟩
  filter_upwards [hn'] with ω hω hMω
  exact lt_of_lt_of_le hMω hω

/-- If `|Xₙ| ≤ |Yₙ|` pointwise and `Yₙ = O_P(1)`, then `Xₙ = O_P(1)`. -/
theorem BddP.of_abs_le (hY : BddP P Y) (h : ∀ n ω, |X n ω| ≤ |Y n ω|) : BddP P X :=
  hY.of_abs_le_ae (Eventually.of_forall fun n => ae_of_all _ (h n))

/-- `-Xₙ = o_P(1)` if `Xₙ = o_P(1)`. -/
theorem ConvP.neg (hX : ConvP P X) : ConvP P (fun n ω => -X n ω) :=
  hX.of_abs_le fun n ω => by rw [abs_neg]

/-- `|Xₙ| = o_P(1)` if `Xₙ = o_P(1)`. -/
theorem ConvP.abs (hX : ConvP P X) : ConvP P (fun n ω => |X n ω|) :=
  hX.of_abs_le fun n ω => by rw [abs_abs]

/-- `Xₙ = o_P(1)` iff `|Xₙ| = o_P(1)`. -/
theorem convP_abs_iff : ConvP P (fun n ω => |X n ω|) ↔ ConvP P X :=
  ⟨fun h => h.of_abs_le fun n ω => by rw [abs_abs], ConvP.abs⟩

/-- `-Xₙ = O_P(1)` if `Xₙ = O_P(1)`. -/
theorem BddP.neg (hX : BddP P X) : BddP P (fun n ω => -X n ω) :=
  hX.of_abs_le fun n ω => by rw [abs_neg]

/-- `|Xₙ| = O_P(1)` if `Xₙ = O_P(1)`. -/
theorem BddP.abs (hX : BddP P X) : BddP P (fun n ω => |X n ω|) :=
  hX.of_abs_le fun n ω => by rw [abs_abs]

/-- `c Xₙ = o_P(1)` if `Xₙ = o_P(1)`. -/
theorem ConvP.const_mul (hX : ConvP P X) (c : ℝ) : ConvP P (fun n ω => c * X n ω) :=
  hX.of_abs_le_mul |c| (Eventually.of_forall fun _ => ae_of_all _ fun _ => (abs_mul _ _).le)

/-- `Xₙ c = o_P(1)` if `Xₙ = o_P(1)`. -/
theorem ConvP.mul_const (hX : ConvP P X) (c : ℝ) : ConvP P (fun n ω => X n ω * c) := by
  simpa only [mul_comm] using hX.const_mul c

/-- A deterministic sequence `cₙ → 0` is `o_P(1)` (for any measures). -/
theorem ConvP.of_tendsto {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) : ConvP P (fun n _ => c n) := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_order.1 (by simpa using hc.abs : Tendsto (fun n => |c n|) atTop (𝓝 0))).2 ε hε] with n hn
  have : {ω : Ω n | ε ≤ |c n|} = ∅ := Set.eq_empty_of_forall_notMem fun _ h => (not_le.2 hn) h
  rw [this, measure_empty]

/-- The zero sequence is `o_P(1)`. -/
theorem ConvP.zero : ConvP P (fun _ _ => (0 : ℝ)) :=
  ConvP.of_tendsto (c := fun _ => 0) tendsto_const_nhds

/-- A sequence vanishing `Pₙ`-a.e., eventually in `n`, is `o_P(1)`. -/
theorem ConvP.of_ae_eq_zero (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, X n ω = 0) : ConvP P X :=
  ConvP.zero.of_abs_le_ae (h.mono fun _ hn => hn.mono fun _ h => by simp [h])

/-! ### Sums, `O_P` and products -/

/-- `Xₙ + Yₙ = o_P(1)` if both are `o_P(1)` (union bound). -/
theorem ConvP.add (hX : ConvP P X) (hY : ConvP P Y) : ConvP P (fun n ω => X n ω + Y n ω) := by
  intro ε hε
  have h2 : 0 < ε / 2 := by positivity
  have hsum := (hX _ h2).add (hY _ h2)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
  refine le_trans (measure_mono fun ω hω => ?_) (measure_union_le _ _)
  change ε ≤ |X n ω + Y n ω| at hω
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc
  linarith [abs_add_le (X n ω) (Y n ω)]

/-- `Xₙ - Yₙ = o_P(1)` if both are `o_P(1)`. -/
theorem ConvP.sub (hX : ConvP P X) (hY : ConvP P Y) : ConvP P (fun n ω => X n ω - Y n ω) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- A finite sum of `o_P(1)` sequences is `o_P(1)`. -/
theorem ConvP.sum {ι : Type*} (s : Finset ι) {Z : ι → ∀ n, Ω n → ℝ} (hZ : ∀ i ∈ s, ConvP P (Z i)) :
    ConvP P (fun n ω => ∑ i ∈ s, Z i n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ConvP.zero : ConvP P fun _ _ => (0 : ℝ))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hZ a (Finset.mem_insert_self _ _)).add (ih fun i hi => hZ i (Finset.mem_insert_of_mem hi))

/-- `Xₙ + Yₙ = O_P(1)` if both are `O_P(1)`. -/
theorem BddP.add (hX : BddP P X) (hY : BddP P Y) : BddP P (fun n ω => X n ω + Y n ω) := by
  intro ε hε
  obtain ⟨M₁, h₁⟩ := hX (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨M₂, h₂⟩ := hY (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨M₁ + M₂, (h₁.and h₂).mono fun n ⟨hn₁, hn₂⟩ => ?_⟩
  calc P n {ω | M₁ + M₂ < |X n ω + Y n ω|}
      ≤ P n ({ω | M₁ < |X n ω|} ∪ {ω | M₂ < |Y n ω|}) := by
        refine measure_mono fun ω hω => ?_
        change M₁ + M₂ < |X n ω + Y n ω| at hω
        by_contra hc
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
        linarith [abs_add_le (X n ω) (Y n ω)]
    _ ≤ P n {ω | M₁ < |X n ω|} + P n {ω | M₂ < |Y n ω|} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hn₁ hn₂
    _ = ε := ENNReal.add_halves ε

/-- `Xₙ - Yₙ = O_P(1)` if both are `O_P(1)`. -/
theorem BddP.sub (hX : BddP P X) (hY : BddP P Y) : BddP P (fun n ω => X n ω - Y n ω) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- A sequence bounded by a constant `Pₙ`-a.e., eventually in `n`, is `O_P(1)`. -/
theorem BddP.of_bound (K : ℝ) (h : ∀ᶠ n in atTop, ∀ᵐ ω ∂P n, |X n ω| ≤ K) : BddP P X := by
  intro ε _
  refine ⟨K, h.mono fun n hn => ?_⟩
  have : P n {ω | K < |X n ω|} = 0 := by
    rw [← nonpos_iff_eq_zero, ← measure_empty (μ := P n)]
    refine measure_mono_ae ?_
    filter_upwards [hn] with ω hω hK
    exact absurd hω (not_le.2 hK)
  rw [this]
  exact zero_le

/-- A bounded deterministic sequence is `O_P(1)`. -/
theorem BddP.const {c : ℕ → ℝ} (K : ℝ) (hc : ∀ n, |c n| ≤ K) : BddP P (fun n _ => c n) :=
  BddP.of_bound K (Eventually.of_forall fun n => ae_of_all _ fun _ => hc n)

/-- The zero sequence is `O_P(1)`. -/
theorem BddP.zero : BddP P (fun _ _ => (0 : ℝ)) :=
  BddP.const (c := fun _ => 0) 0 fun _ => by simp

/-- A finite sum of `O_P(1)` sequences is `O_P(1)`. -/
theorem BddP.sum {ι : Type*} (s : Finset ι) {Z : ι → ∀ n, Ω n → ℝ} (hZ : ∀ i ∈ s, BddP P (Z i)) :
    BddP P (fun n ω => ∑ i ∈ s, Z i n ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (BddP.zero : BddP P fun _ _ => (0 : ℝ))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hZ a (Finset.mem_insert_self _ _)).add (ih fun i hi => hZ i (Finset.mem_insert_of_mem hi))

/-- `o_P(1) ⇒ O_P(1)`. (No finiteness of the measures is needed with the outer-probability definitions.) -/
theorem ConvP.bddP (hX : ConvP P X) : BddP P X := by
  intro ε hε
  refine ⟨1, ((tendsto_order.1 (hX 1 one_pos)).2 ε hε).mono fun n hn => le_trans (measure_mono ?_) hn.le⟩
  intro ω hω
  exact le_of_lt (show (1 : ℝ) < |X n ω| from hω)

/-- `o_P(1) · O_P(1) = o_P(1)`. -/
theorem ConvP.mul_bddP (hX : ConvP P X) (hY : BddP P Y) : ConvP P (fun n ω => X n ω * Y n ω) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨M, hM⟩ := hY (δ / 2) (ENNReal.half_pos hδ.ne')
  set M' := max M 1 with hM'
  have hM'pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hXε := (tendsto_order.1 (hX (ε / M') (by positivity))).2 (δ / 2) (ENNReal.half_pos hδ.ne')
  filter_upwards [hM, hXε] with n hn₁ hn₂
  calc P n {ω | ε ≤ |X n ω * Y n ω|}
      ≤ P n ({ω | ε / M' ≤ |X n ω|} ∪ {ω | M < |Y n ω|}) := by
        refine measure_mono fun ω hω => ?_
        change ε ≤ |X n ω * Y n ω| at hω
        by_contra hc
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc
        obtain ⟨h₁, h₂⟩ := hc
        have hY' : |Y n ω| ≤ M' := le_trans (not_lt.1 h₂) (le_max_left _ _)
        rw [abs_mul] at hω
        have : |X n ω| * |Y n ω| ≤ |X n ω| * M' := mul_le_mul_of_nonneg_left hY' (abs_nonneg _)
        have : |X n ω| * M' < ε := by rwa [lt_div_iff₀ hM'pos] at h₁
        linarith
    _ ≤ P n {ω | ε / M' ≤ |X n ω|} + P n {ω | M < |Y n ω|} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hn₂.le hn₁
    _ = δ := ENNReal.add_halves δ

/-- `O_P(1) · o_P(1) = o_P(1)`. -/
theorem BddP.mul_convP (hX : BddP P X) (hY : ConvP P Y) : ConvP P (fun n ω => X n ω * Y n ω) := by
  simpa only [mul_comm] using hY.mul_bddP hX

/-- `O_P(1) · O_P(1) = O_P(1)`. -/
theorem BddP.mul (hX : BddP P X) (hY : BddP P Y) : BddP P (fun n ω => X n ω * Y n ω) := by
  intro ε hε
  obtain ⟨M₁, h₁⟩ := hX (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨M₂, h₂⟩ := hY (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨max M₁ 0 * max M₂ 0, (h₁.and h₂).mono fun n ⟨hn₁, hn₂⟩ => ?_⟩
  calc P n {ω | max M₁ 0 * max M₂ 0 < |X n ω * Y n ω|}
      ≤ P n ({ω | M₁ < |X n ω|} ∪ {ω | M₂ < |Y n ω|}) := by
        refine measure_mono fun ω hω => ?_
        change max M₁ 0 * max M₂ 0 < |X n ω * Y n ω| at hω
        by_contra hc
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
        rw [abs_mul] at hω
        have : |X n ω| * |Y n ω| ≤ max M₁ 0 * max M₂ 0 :=
          mul_le_mul (le_trans hc.1 (le_max_left _ _)) (le_trans hc.2 (le_max_left _ _)) (abs_nonneg _)
            (le_max_right _ _)
        linarith
    _ ≤ P n {ω | M₁ < |X n ω|} + P n {ω | M₂ < |Y n ω|} := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hn₁ hn₂
    _ = ε := ENNReal.add_halves ε

/-- `o_P(1) · o_P(1) = o_P(1)`. -/
theorem ConvP.mul (hX : ConvP P X) (hY : ConvP P Y) : ConvP P (fun n ω => X n ω * Y n ω) :=
  hX.mul_bddP hY.bddP

/-- `o_P(1) + O_P(1) = O_P(1)`. -/
theorem ConvP.add_bddP (hX : ConvP P X) (hY : BddP P Y) : BddP P (fun n ω => X n ω + Y n ω) :=
  hX.bddP.add hY

/-! ### Vector-valued sequences -/

/-- For `Xₙ` with values in `ι → ℝ` (sup norm), `‖Xₙ‖ = o_P(1)` iff every coordinate is `o_P(1)`. -/
theorem convP_norm_iff {ι : Type*} [Fintype ι] {Z : ∀ n, Ω n → (ι → ℝ)} :
    ConvP P (fun n ω => ‖Z n ω‖) ↔ ∀ a, ConvP P (fun n ω => Z n ω a) := by
  refine ⟨fun h a => h.of_abs_le fun n ω => ?_, fun h => ?_⟩
  · rw [abs_norm, ← Real.norm_eq_abs]
    exact norm_le_pi_norm _ a
  · refine (ConvP.sum Finset.univ (Z := fun a n ω => |Z n ω a|) fun a _ => (h a).abs).of_abs_le
      fun n ω => ?_
    rw [abs_norm, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun a => ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun a => |Z n ω a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

/-- For `Xₙ` with values in `ι → ℝ` (sup norm), `‖Xₙ‖ = O_P(1)` iff every coordinate is `O_P(1)`. -/
theorem bddP_norm_iff {ι : Type*} [Fintype ι] {Z : ∀ n, Ω n → (ι → ℝ)} :
    BddP P (fun n ω => ‖Z n ω‖) ↔ ∀ a, BddP P (fun n ω => Z n ω a) := by
  refine ⟨fun h a => h.of_abs_le fun n ω => ?_, fun h => ?_⟩
  · rw [abs_norm, ← Real.norm_eq_abs]
    exact norm_le_pi_norm _ a
  · refine (BddP.sum Finset.univ (Z := fun a n ω => |Z n ω a|) fun a _ => (h a).abs).of_abs_le
      fun n ω => ?_
    rw [abs_norm, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun a => ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun a => |Z n ω a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

/-! ### Moment (Markov / Chebyshev) bounds -/

/-- Inclusion used by the Chebyshev bounds: `{ε ≤ |x|} ⊆ {ε² ≤ x²}` in `ℝ≥0∞`. -/
private lemma setOf_le_abs_subset {α : Type*} (f : α → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    {ω | ε ≤ |f ω|} ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (f ω ^ 2)} := by
  intro ω hω
  change ε ≤ |f ω| at hω
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sq_abs (f ω)]
  exact pow_le_pow_left₀ hε hω 2

/-- **Chebyshev**: if `E Xₙ² → 0` (as a lower Lebesgue integral) then `Xₙ = o_P(1)`. -/
theorem ConvP.of_lintegral_sq (hm : ∀ n, AEMeasurable (X n) (P n))
    (h : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω ^ 2) ∂P n) atTop (𝓝 0)) : ConvP P X := by
  intro ε hε
  have hε2 : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hlim : Tendsto (fun n => (∫⁻ ω, ENNReal.ofReal (X n ω ^ 2) ∂P n) / ENNReal.ofReal (ε ^ 2))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const h (Or.inr hε2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) fun n => ?_
  exact le_trans (measure_mono (setOf_le_abs_subset (X n) hε.le))
    (meas_ge_le_lintegral_div (by fun_prop) hε2 ENNReal.ofReal_ne_top)

/-- **Chebyshev** (Bochner integral form): if `Xₙ²` is integrable and `E Xₙ² → 0` then `Xₙ = o_P(1)`. -/
theorem ConvP.of_integral_sq (hm : ∀ n, AEMeasurable (X n) (P n))
    (hi : ∀ n, Integrable (fun ω => X n ω ^ 2) (P n))
    (h : Tendsto (fun n => ∫ ω, X n ω ^ 2 ∂P n) atTop (𝓝 0)) : ConvP P X := by
  refine ConvP.of_lintegral_sq hm ?_
  have := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at this
  refine this.congr fun n => ?_
  exact ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun ω => sq_nonneg _)

/-- **Markov / Chebyshev** for tightness: if `E Xₙ² ≤ C < ∞` eventually, then `Xₙ = O_P(1)`. -/
theorem BddP.of_lintegral_sq_le (hm : ∀ n, AEMeasurable (X n) (P n)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (X n ω ^ 2) ∂P n ≤ C) : BddP P X := by
  intro ε hε
  -- `C / M² → 0` as `M → ∞`
  have h1 : Tendsto (fun M : ℝ => ENNReal.ofReal (M ^ 2)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop two_ne_zero)
  have h2 : Tendsto (fun M : ℝ => (ENNReal.ofReal (M ^ 2))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_iff.2 h1
  have h3 : Tendsto (fun M : ℝ => C * (ENNReal.ofReal (M ^ 2))⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hC)
  obtain ⟨M, hM, hMpos⟩ := ((tendsto_order.1 h3).2 ε hε |>.and (eventually_gt_atTop 0)).exists
  refine ⟨M, h.mono fun n hn => ?_⟩
  have hM2 : ENNReal.ofReal (M ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc P n {ω | M < |X n ω|} ≤ P n {ω | ENNReal.ofReal (M ^ 2) ≤ ENNReal.ofReal (X n ω ^ 2)} :=
        measure_mono fun ω hω => setOf_le_abs_subset (X n) hMpos.le (show M ≤ |X n ω| from le_of_lt hω)
    _ ≤ (∫⁻ ω, ENNReal.ofReal (X n ω ^ 2) ∂P n) / ENNReal.ofReal (M ^ 2) :=
        meas_ge_le_lintegral_div (by fun_prop) hM2 ENNReal.ofReal_ne_top
    _ ≤ C * (ENNReal.ofReal (M ^ 2))⁻¹ := by rw [div_eq_mul_inv]; gcongr
    _ ≤ ε := hM.le

/-- **Markov / Chebyshev** for tightness (Bochner form): if `Xₙ²` is integrable and `E Xₙ² ≤ C` eventually,
then `Xₙ = O_P(1)`. -/
theorem BddP.of_integral_sq_le (hm : ∀ n, AEMeasurable (X n) (P n))
    (hi : ∀ n, Integrable (fun ω => X n ω ^ 2) (P n)) (C : ℝ)
    (h : ∀ᶠ n in atTop, ∫ ω, X n ω ^ 2 ∂P n ≤ C) : BddP P X := by
  refine BddP.of_lintegral_sq_le hm ENNReal.ofReal_ne_top (C := ENNReal.ofReal C) (h.mono fun n hn => ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun ω => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hn

/-! ### Contiguity -/

/-- Contiguity is reflexive. -/
theorem Contig.refl (P : ∀ n, Measure (Ω n)) : Contig P P := fun _ h => h

/-- Contiguity is transitive: `R ◁ Q` and `Q ◁ P` give `R ◁ P`. -/
theorem Contig.trans (hPQ : Contig P Q) (hQR : Contig Q R) : Contig P R :=
  fun A h => hQR A (hPQ A h)

/-- Mutual contiguity is symmetric. -/
theorem MutContig.symm (h : MutContig P Q) : MutContig Q P := ⟨h.2, h.1⟩

/-- Mutual contiguity is reflexive. -/
theorem MutContig.refl (P : ∀ n, Measure (Ω n)) : MutContig P P := ⟨Contig.refl P, Contig.refl P⟩

/-- Mutual contiguity is transitive. -/
theorem MutContig.trans (hPQ : MutContig P Q) (hQR : MutContig Q R) : MutContig P R :=
  ⟨hPQ.1.trans hQR.1, hQR.2.trans hPQ.2⟩

/-- `o_P(1)` transfers along contiguity: if `Xₙ = o_{P}(1)` and `Qₙ ◁ Pₙ` then `Xₙ = o_{Q}(1)`. -/
theorem ConvP.of_contig (hX : ConvP P X) (hPQ : Contig P Q) : ConvP Q X :=
  fun ε hε => hPQ (fun n => {ω | ε ≤ |X n ω|}) (hX ε hε)

/-- `O_P(1)` transfers along contiguity: if `Xₙ = O_{P}(1)` and `Qₙ ◁ Pₙ` then `Xₙ = O_{Q}(1)`.
Proof by contradiction: a subsequence `φ k` with `Qφₖ(k < |Xφₖ|) > ε` yields sets `Aₙ` with `Pₙ(Aₙ) → 0`
but `Qₙ(Aₙ) ↛ 0`. -/
theorem BddP.of_contig (hX : BddP P X) (hPQ : Contig P Q) : BddP Q X := by
  by_contra hne
  simp only [BddP, not_forall, not_exists, not_eventually, not_le] at hne
  obtain ⟨ε, hε, hfreq⟩ := hne
  obtain ⟨φ, hφ, hφε⟩ := extraction_forall_of_frequently fun k : ℕ => hfreq (k : ℝ)
  set A : ∀ n, Set (Ω n) := fun n => {ω | ∃ k, φ k = n ∧ (k : ℝ) < |X n ω|} with hA
  have hP : Tendsto (fun n => P n (A n)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨M, hM⟩ := hX δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.1 hM
    refine eventually_atTop.2 ⟨φ (max N ⌈M⌉₊), fun n hn => le_trans (measure_mono ?_) (hN n ?_)⟩
    · rintro ω ⟨k, rfl, hk⟩
      have hKk : max N ⌈M⌉₊ ≤ k := hφ.le_iff_le.1 hn
      change M < |X (φ k) ω|
      refine lt_of_le_of_lt ?_ hk
      exact le_trans (Nat.le_ceil M) (by exact_mod_cast le_trans (le_max_right _ _) hKk)
    · exact le_trans (le_trans (le_max_left _ _) (hφ.id_le _)) hn
  have hQ := (hPQ A hP).comp hφ.tendsto_atTop
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hQ).2 ε hε).exists
  refine absurd hk (not_lt.2 (le_trans (hφε k).le (measure_mono ?_)))
  intro ω hω
  exact ⟨k, rfl, hω⟩

/-- `O_P(1)` is invariant under mutual contiguity. -/
theorem MutContig.bddP_iff (h : MutContig P Q) : BddP P X ↔ BddP Q X :=
  ⟨fun hX => hX.of_contig h.1, fun hX => hX.of_contig h.2⟩

/-- `o_P(1)` is invariant under mutual contiguity. -/
theorem MutContig.convP_iff (h : MutContig P Q) : ConvP P X ↔ ConvP Q X :=
  ⟨fun hX => hX.of_contig h.1, fun hX => hX.of_contig h.2⟩

/-! ### Bridge to `MeasureTheory.TendstoInMeasure` -/

/-- On a fixed space with a fixed measure, `Xₙ = o_P(1)` is Mathlib's convergence in measure to `0`
(no measurability needed). -/
theorem convP_const_iff_tendstoInMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α) (Z : ℕ → α → ℝ) :
    ConvP (Ω := fun _ => α) (fun _ => μ) Z ↔ TendstoInMeasure μ Z atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  simp only [Real.dist_eq, sub_zero]
  rfl

end AsymptoticStats
