import Mathlib

/-!
# Bathtub lemma (`gd-lem:bathtub`)

Stated for an additive Haar measure `μ` on a finite-dimensional real normed space `E` (Lebesgue measure on `ℝ^d` is the
case `E = EuclideanSpace ℝ (Fin d)`, `μ = volume`), with `ℝ≥0∞`-valued functions and lower Lebesgue integrals.
-/

set_option linter.unusedSectionVars false

namespace GaussianLean

open MeasureTheory Metric Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Continuity transfer: `|f x - f y| ≤ |g x - g y|` on `S` with `g` continuous gives `f` continuous on `S`. -/
lemma continuousOn_of_dist_le {S : Set ℝ} {f g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ dist (g x) (g y)) : ContinuousOn f S := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.mp hg x ε hε
  exact ⟨δ, hδ, fun y hy hyx => lt_of_le_of_lt (h y hy x hx) (hδ' y hyx)⟩

/-- **Sets of prescribed measure** (Lebesgue/Haar measure has no atoms): if `F ⊆ G`, `μ F ≤ V ≤ μ G`, `V < ∞`, there is a
measurable `E'` with `F ⊆ E' ⊆ G` and `μ E' = V`. Obtained by intermediate values along `F ∪ (G ∩ closedBall 0 r)`. -/
theorem exists_between_measure_eq {F G : Set E} (hF : MeasurableSet F) (hG : MeasurableSet G) (hFG : F ⊆ G)
    {V : ℝ≥0∞} (hFV : μ F ≤ V) (hVG : V ≤ μ G) (hV : V ≠ ∞) :
    ∃ E', MeasurableSet E' ∧ F ⊆ E' ∧ E' ⊆ G ∧ μ E' = V := by
  rcases hVG.eq_or_lt with h | hlt
  · exact ⟨G, hG, hFG, le_rfl, h.symm⟩
  set ψ : ℝ → Set E := fun r => F ∪ (G ∩ closedBall 0 r) with hψ
  have hψm : ∀ r, MeasurableSet (ψ r) := fun r => hF.union (hG.inter measurableSet_closedBall)
  have hψfin : ∀ r, μ (ψ r) ≠ ∞ := by
    intro r
    refine ne_of_lt (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt hFV hV.lt_top, ?_⟩))
    exact lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top
  have hψmono : Monotone ψ := by
    intro s r hsr; exact union_subset_union_right _ (inter_subset_inter_right _ (closedBall_subset_closedBall hsr))
  -- the sets exhaust `G`
  have hU : (⋃ n : ℕ, ψ n) = G := by
    apply Subset.antisymm
    · exact iUnion_subset fun n => union_subset hFG inter_subset_left
    · intro x hx
      obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      exact mem_iUnion.2 ⟨n, Or.inr ⟨hx, by simpa [mem_closedBall, dist_zero_right] using hn⟩⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) (fun m n (h : m ≤ n) => hψmono (Nat.cast_le.2 h) : Monotone fun n : ℕ => ψ n)
  rw [hU] at ht
  obtain ⟨N, hN⟩ := (ht.eventually (lt_mem_nhds hlt)).exists
  -- the real-valued function
  set f : ℝ → ℝ := fun r => (μ (ψ r)).toReal with hf
  set c : ℝ := (μ (ball (0 : E) 1)).toReal
  set d := Module.finrank ℝ E
  have hstep : ∀ s r, 0 ≤ s → s ≤ r → f s ≤ f r ∧ f r ≤ f s + c * (r ^ d - s ^ d) := by
    intro s r hs hsr
    refine ⟨ENNReal.toReal_mono (hψfin r) (measure_mono (hψmono hsr)), ?_⟩
    have hsub : ψ r ⊆ ψ s ∪ (closedBall 0 r \ closedBall 0 s) := by
      intro x hx
      rcases hx with hx | ⟨hxG, hxr⟩
      · exact Or.inl (Or.inl hx)
      · by_cases hxs : x ∈ closedBall (0 : E) s
        · exact Or.inl (Or.inr ⟨hxG, hxs⟩)
        · exact Or.inr ⟨hxr, hxs⟩
    have hdiff : μ (closedBall (0 : E) r \ closedBall 0 s) =
        μ (closedBall (0 : E) r) - μ (closedBall (0 : E) s) :=
      measure_sdiff (closedBall_subset_closedBall hsr) measurableSet_closedBall.nullMeasurableSet
        measure_closedBall_lt_top.ne
    have h1 : μ (ψ r) ≤ μ (ψ s) + (μ (closedBall (0 : E) r) - μ (closedBall (0 : E) s)) :=
      hdiff ▸ (measure_mono hsub).trans (measure_union_le _ _)
    have hB1 : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
    have hr' : μ (closedBall (0 : E) r) = ENNReal.ofReal (r ^ d * c) := by
      rw [Measure.addHaar_closedBall μ _ (hs.trans hsr), ENNReal.ofReal_mul (pow_nonneg (hs.trans hsr) _),
        ENNReal.ofReal_toReal hB1]
    have hs' : μ (closedBall (0 : E) s) = ENNReal.ofReal (s ^ d * c) := by
      rw [Measure.addHaar_closedBall μ _ hs, ENNReal.ofReal_mul (pow_nonneg hs _), ENNReal.ofReal_toReal hB1]
    rw [hr', hs', ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hs _) ENNReal.toReal_nonneg)] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hψfin s, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (hψfin s) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal] at h2
    · simp only [hf]; nlinarith
    · have : s ^ d ≤ r ^ d := pow_le_pow_left₀ hs hsr d
      have hc : 0 ≤ c := ENNReal.toReal_nonneg
      nlinarith
  have hcont : ContinuousOn f (Icc 0 N) := by
    apply continuousOn_of_dist_le (g := fun r => c * r ^ d) (by fun_prop)
    intro x hx y hy
    have hc : 0 ≤ c := ENNReal.toReal_nonneg
    rcases le_total x y with hxy | hxy
    · obtain ⟨h1, h2⟩ := hstep x y hx.1 hxy
      have : x ^ d ≤ y ^ d := pow_le_pow_left₀ hx.1 hxy d
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith), abs_of_nonpos (by nlinarith)]; nlinarith
    · obtain ⟨h1, h2⟩ := hstep y x hy.1 hxy
      have : y ^ d ≤ x ^ d := pow_le_pow_left₀ hy.1 hxy d
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith)]; nlinarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hf0 : f 0 ≤ V.toReal := by
    refine ENNReal.toReal_mono hV ?_
    calc μ (ψ 0) ≤ μ F + μ (G ∩ closedBall 0 0) := measure_union_le _ _
      _ ≤ μ F + μ {(0 : E)} := by gcongr; exact inter_subset_right.trans (by simp)
      _ = μ F := by rw [measure_singleton, add_zero]
      _ ≤ V := hFV
  have hfN : V.toReal ≤ f N := ENNReal.toReal_mono (hψfin _) hN.le
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hN0 hcont ⟨hf0, hfN⟩
  refine ⟨ψ r, hψm r, subset_union_left, union_subset hFG inter_subset_left, ?_⟩
  exact (ENNReal.toReal_eq_toReal_iff' (hψfin r) hV).1 hfr


omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
/-- The supremum appearing in the bathtub lemma: `sup {∫_{E'} a : E' ⊆ B measurable, μ E' ≤ V}`. -/
noncomputable def bathtubSup (B : Set E) (a : E → ℝ≥0∞) (V : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (E' : Set E) (_ : MeasurableSet E') (_ : E' ⊆ B) (_ : μ E' ≤ V), ∫⁻ x in E', a x ∂μ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
lemma le_bathtubSup {B E' : Set E} {a : E → ℝ≥0∞} {V : ℝ≥0∞} (hE' : MeasurableSet E') (hEB : E' ⊆ B)
    (hV : μ E' ≤ V) : ∫⁻ x in E', a x ∂μ ≤ bathtubSup μ B a V :=
  le_iSup_of_le E' (le_iSup_of_le hE' (le_iSup_of_le hEB (le_iSup_of_le hV le_rfl)))

/-- **Bathtub lemma** (`gd-lem:bathtub`, first part). Let `a ≥ 0` be measurable, `g` measurable with `0 ≤ g ≤ c₀` on
`B` and `∫_B g ≤ m` (`0 < c₀ < ∞`, `m < ∞`). Then `∫_B a g ≤ c₀ · sup {∫_{E'} a : E' ⊆ B, |E'| ≤ m/c₀}`. -/
theorem bathtub {B : Set E} (hB : MeasurableSet B) {a g : E → ℝ≥0∞} (ha : Measurable a) (hg : Measurable g)
    {c₀ m : ℝ≥0∞} (hc0 : c₀ ≠ 0) (hc0' : c₀ ≠ ∞) (hm : m ≠ ∞) (hgc : ∀ x ∈ B, g x ≤ c₀)
    (hgm : ∫⁻ x in B, g x ∂μ ≤ m) :
    ∫⁻ x in B, a x * g x ∂μ ≤ c₀ * bathtubSup μ B a (m / c₀) := by
  set V := m / c₀ with hVdef
  set J := bathtubSup μ B a V
  have hV : V ≠ ∞ := ENNReal.div_ne_top hm hc0
  have hcV : c₀ * V = m := ENNReal.mul_div_cancel hc0 hc0'
  -- the case `m = 0`
  by_cases hm0 : m = 0
  · have h0 : ∀ᵐ x ∂μ, x ∈ B → g x = 0 :=
      (setLIntegral_eq_zero_iff hB hg).1 (le_antisymm (hm0 ▸ hgm) zero_le)
    have : ∫⁻ x in B, a x * g x ∂μ = 0 := by
      refine (setLIntegral_eq_zero_iff hB (ha.mul hg)).2 ?_
      filter_upwards [h0] with x hx hxB
      simp [hx hxB]
    rw [this]; exact zero_le
  have hV0 : V ≠ 0 := by
    rw [hVdef]; exact (ENNReal.div_pos hm0 hc0').ne'
  -- level sets
  set S : ℝ≥0∞ → Set E := fun l => B ∩ {x | l < a x} with hS
  have hSm : ∀ l, MeasurableSet (S l) := fun l => hB.inter (measurableSet_lt measurable_const ha)
  have hSanti : Antitone S := fun l l' h => inter_subset_inter_right _ fun x hx => lt_of_le_of_lt h hx
  set Λ := {l : ℝ≥0∞ | μ (S l) ≤ V}
  set L := sInf Λ with hLdef
  -- (K1) `μ (S L) ≤ V`
  have hK1 : μ (S L) ≤ V := by
    by_cases hLtop : L = ∞
    · have : S L = ∅ := by
        ext x; simp only [hS, hLtop, mem_inter_iff, mem_ofPred_eq, not_top_lt, and_false, mem_empty_iff_false]
      rw [this, measure_empty]; exact zero_le
    · have hU : S L = ⋃ n : ℕ, S (L + (n : ℝ≥0∞)⁻¹) := by
        apply Subset.antisymm
        · rintro x ⟨hxB, hx⟩
          obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hx
          obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := (r : ℝ≥0∞)) (by exact_mod_cast hr0.ne')
          exact mem_iUnion.2 ⟨n, hxB, lt_of_le_of_lt (by gcongr : L + (n : ℝ≥0∞)⁻¹ ≤ L + r) hr⟩
        · exact iUnion_subset fun n => hSanti le_self_add
      have hmono : Monotone fun n : ℕ => S (L + (n : ℝ≥0∞)⁻¹) := by
        intro i j hij
        apply hSanti
        gcongr
      have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
      rw [← hU] at ht
      refine le_of_tendsto' ht fun n => ?_
      have hlt : L < L + (n : ℝ≥0∞)⁻¹ := ENNReal.lt_add_right hLtop (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
      obtain ⟨l, hl, hll⟩ := sInf_lt_iff.1 hlt
      exact (measure_mono (hSanti hll.le)).trans hl
  -- (K2) below `L` the level sets are large
  have hK2 : ∀ l, l < L → V < μ (S l) := by
    intro l hl
    by_contra h
    exact absurd (sInf_le (not_lt.1 h : μ (S l) ≤ V)) (not_le.2 hl)
  -- outside `S L`, `a ≤ L`
  have hout : ∀ E', MeasurableSet E' → E' ⊆ B → S L ⊆ E' →
      ∫⁻ x in B, a x * g x ∂μ ≤ ∫⁻ x in E', a x * g x ∂μ + L * ∫⁻ x in B \ E', g x ∂μ := by
    intro E' hE' hEB hSE
    rw [← lintegral_inter_add_sdiff _ B hE', inter_eq_self_of_subset_right hEB, ← lintegral_const_mul L hg]
    refine add_le_add le_rfl (setLIntegral_mono (hg.const_mul L) fun x hx => ?_)
    have : a x ≤ L := by
      by_contra h; exact hx.2 (hSE ⟨hx.1, not_le.1 h⟩)
    gcongr
  rcases eq_or_ne L 0 with hL0 | hL0
  · -- `L = 0`
    calc ∫⁻ x in B, a x * g x ∂μ ≤ ∫⁻ x in S L, a x * g x ∂μ + L * ∫⁻ x in B \ S L, g x ∂μ :=
          hout _ (hSm L) inter_subset_left le_rfl
      _ = ∫⁻ x in S L, a x * g x ∂μ := by rw [hL0, zero_mul, add_zero]
      _ ≤ ∫⁻ x in S L, a x * c₀ ∂μ :=
          setLIntegral_mono (ha.mul measurable_const) fun x hx => by gcongr; exact hgc x hx.1
      _ = c₀ * ∫⁻ x in S L, a x ∂μ := by rw [lintegral_mul_const _ ha, mul_comm]
      _ ≤ c₀ * J := by gcongr; exact le_bathtubSup μ (hSm L) inter_subset_left hK1
  rcases eq_or_ne L ∞ with hLtop | hLtop
  · -- `L = ∞`: the supremum is infinite
    have hJ : J = ∞ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
      set l : ℝ≥0∞ := (r : ℝ≥0∞) / V
      have hl : l < L := by rw [hLtop]; exact ENNReal.div_lt_top ENNReal.coe_ne_top hV0
      obtain ⟨E', hE', -, hEG, hEV⟩ := exists_between_measure_eq μ MeasurableSet.empty (hSm l) (empty_subset _)
        (by simp) (hK2 l hl).le hV
      calc (r : ℝ≥0∞) = l * V := (ENNReal.div_mul_cancel hV0 hV).symm
        _ = ∫⁻ _ in E', l ∂μ := by rw [setLIntegral_const, hEV]
        _ ≤ ∫⁻ x in E', a x ∂μ := setLIntegral_mono ha fun x hx => (hEG hx).2.le
        _ ≤ J := le_bathtubSup μ hE' (hEG.trans inter_subset_left) hEV.le
    rw [hJ, ENNReal.mul_top hc0]; exact le_top
  -- `0 < L < ∞`
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set δ : ℝ≥0∞ := min L ((ε : ℝ≥0∞) / m)
  have hδ0 : δ ≠ 0 := by
    exact ne_of_gt (lt_min (pos_iff_ne_zero.2 hL0) (ENNReal.div_pos (by exact_mod_cast hε.ne') hm))
  have hδL : δ ≤ L := min_le_left _ _
  set l := L - δ
  have hlL : l < L := ENNReal.sub_lt_self hLtop hL0 hδ0
  have hLl : L - l = δ := ENNReal.sub_sub_cancel hLtop hδL
  obtain ⟨E', hE', hSE, hEG, hEV⟩ := exists_between_measure_eq μ (hSm L) (hSm l) (hSanti hlL.le) hK1
    (hK2 l hlL).le hV
  have hEB : E' ⊆ B := hEG.trans inter_subset_left
  set X := ∫⁻ x in B \ E', g x ∂μ
  set Y := ∫⁻ x in E', g x ∂μ
  have hXY : Y + X = ∫⁻ x in B, g x ∂μ := by
    rw [← lintegral_inter_add_sdiff _ B hE', inter_eq_self_of_subset_right hEB]
  have hsplit : ∫⁻ x in E', (c₀ : ℝ≥0∞) ∂μ = Y + ∫⁻ x in E', (c₀ - g x) ∂μ := by
    rw [← lintegral_add_left hg]
    refine setLIntegral_congr_fun hE' fun x hx => ?_
    exact (add_tsub_cancel_of_le (hgc x (hEB hx))).symm
  have hYfin : Y ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ x in E', (c₀ : ℝ≥0∞) ∂μ) ?_ (setLIntegral_mono measurable_const
      fun x hx => hgc x (hEB hx))
    rw [setLIntegral_const, hEV]; exact ENNReal.mul_ne_top hc0' hV
  have hX : X ≤ ∫⁻ x in E', (c₀ - g x) ∂μ := by
    refine (ENNReal.add_le_add_iff_left hYfin).1 ?_
    rw [hXY, ← hsplit, setLIntegral_const, hEV, hcV]; exact hgm
  have hXm : X ≤ m := (le_add_self.trans hXY.le).trans hgm
  have hmain : ∫⁻ x in E', a x * g x ∂μ + l * ∫⁻ x in E', (c₀ - g x) ∂μ ≤ c₀ * ∫⁻ x in E', a x ∂μ := by
    have hcg : Measurable fun x => c₀ - g x := measurable_const.sub hg
    have hag : Measurable fun x => a x * g x := ha.mul hg
    rw [← lintegral_const_mul _ hcg, ← lintegral_add_left hag, ← lintegral_const_mul _ ha]
    refine setLIntegral_mono (measurable_const.mul ha) fun x hx => ?_
    have hax : l ≤ a x := (hEG hx).2.le
    calc a x * g x + l * (c₀ - g x) ≤ a x * g x + a x * (c₀ - g x) := by gcongr
      _ = a x * (g x + (c₀ - g x)) := by rw [mul_add]
      _ = c₀ * a x := by rw [add_tsub_cancel_of_le (hgc x (hEB hx)), mul_comm]
  calc ∫⁻ x in B, a x * g x ∂μ ≤ ∫⁻ x in E', a x * g x ∂μ + L * X := hout E' hE' hEB hSE
    _ = ∫⁻ x in E', a x * g x ∂μ + l * X + (L - l) * X := by
        rw [add_assoc, ← add_mul, add_tsub_cancel_of_le hlL.le]
    _ ≤ ∫⁻ x in E', a x * g x ∂μ + l * ∫⁻ x in E', (c₀ - g x) ∂μ + δ * m := by
        rw [hLl]; gcongr
    _ ≤ c₀ * J + ε := by
        gcongr
        · exact hmain.trans (by gcongr; exact le_bathtubSup μ hE' hEB hEV.le)
        · calc δ * m ≤ (ε : ℝ≥0∞) / m * m := by gcongr; exact min_le_right _ _
            _ = ε := ENNReal.div_mul_cancel hm0 hm

/-- **Bathtub lemma, radial part** (`gd-lem:bathtub`, second part): for `a = φ(‖·‖)` with `φ` nonincreasing, a set `E'`
of measure at most that of the centred ball `B(0,r)` has `∫_{E'} a ≤ ∫_{B(0,r)} a`. -/
theorem setLIntegral_radial_le_ball {φ : ℝ → ℝ≥0∞} (hφ : Antitone φ) {E' : Set E} (hE' : MeasurableSet E')
    {r : ℝ} (h : μ E' ≤ μ (ball (0 : E) r)) :
    ∫⁻ x in E', φ ‖x‖ ∂μ ≤ ∫⁻ x in ball (0 : E) r, φ ‖x‖ ∂μ := by
  have ha : Measurable fun x : E => φ ‖x‖ := hφ.measurable.comp measurable_norm
  set Bl := ball (0 : E) r
  have hBm : MeasurableSet Bl := measurableSet_ball
  have hBfin : μ Bl ≠ ∞ := measure_ball_lt_top.ne
  have hmeas : μ (E' \ Bl) ≤ μ (Bl \ E') := by
    have h1 := measure_inter_add_sdiff (μ := μ) E' hBm
    have h2 := measure_inter_add_sdiff (μ := μ) Bl hE'
    have hfin : μ (E' ∩ Bl) ≠ ∞ := ne_top_of_le_ne_top hBfin (measure_mono inter_subset_right)
    refine (ENNReal.add_le_add_iff_left hfin).1 ?_
    rw [h1, inter_comm, h2]; exact h
  calc ∫⁻ x in E', φ ‖x‖ ∂μ = ∫⁻ x in E' ∩ Bl, φ ‖x‖ ∂μ + ∫⁻ x in E' \ Bl, φ ‖x‖ ∂μ :=
        (lintegral_inter_add_sdiff _ E' hBm).symm
    _ ≤ ∫⁻ x in E' ∩ Bl, φ ‖x‖ ∂μ + ∫⁻ _ in E' \ Bl, φ r ∂μ := by
        refine add_le_add le_rfl (setLIntegral_mono measurable_const fun x hx => hφ ?_)
        simpa [Bl, mem_ball, dist_zero_right] using hx.2
    _ = ∫⁻ x in E' ∩ Bl, φ ‖x‖ ∂μ + φ r * μ (E' \ Bl) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in E' ∩ Bl, φ ‖x‖ ∂μ + φ r * μ (Bl \ E') := by gcongr
    _ = ∫⁻ x in E' ∩ Bl, φ ‖x‖ ∂μ + ∫⁻ _ in Bl \ E', φ r ∂μ := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in Bl ∩ E', φ ‖x‖ ∂μ + ∫⁻ x in Bl \ E', φ ‖x‖ ∂μ := by
        rw [inter_comm]
        refine add_le_add le_rfl (setLIntegral_mono ha fun x hx => hφ ?_)
        have := hx.1; simp only [Bl, mem_ball, dist_zero_right] at this; exact this.le
    _ = ∫⁻ x in Bl, φ ‖x‖ ∂μ := lintegral_inter_add_sdiff _ Bl hE'

/-- Centred balls of every finite volume exist. -/
theorem exists_ball_measure_eq {V : ℝ≥0∞} (hV : V ≠ ∞) : ∃ r : ℝ, 0 ≤ r ∧ μ (ball (0 : E) r) = V := by
  set c := (μ (ball (0 : E) 1)).toReal
  have hc0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hcfin : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hc : 0 < c := ENNReal.toReal_pos hc0 hcfin
  set d := Module.finrank ℝ E
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  refine ⟨(V.toReal / c) ^ ((d : ℝ)⁻¹), by positivity, ?_⟩
  rw [Measure.addHaar_ball μ _ (by positivity), Real.rpow_inv_natCast_pow (by positivity) hd,
    ← ENNReal.ofReal_toReal hcfin, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hc.ne',
    ENNReal.ofReal_toReal hV]

/-- **Bathtub lemma, radial case** (`gd-lem:bathtub`, second part, as used in `lem:gdhs`(d)): on the whole space with
`a = φ(‖·‖)`, `φ` nonincreasing, the supremum is attained at the centred ball of volume `m/c₀`:
`bathtubSup = ∫_{B(0,r)} a` and `∫ a g ≤ c₀ ∫_{B(0,r)} a`. -/
theorem bathtub_radial {φ : ℝ → ℝ≥0∞} (hφ : Antitone φ) {g : E → ℝ≥0∞} (hg : Measurable g)
    {c₀ m : ℝ≥0∞} (hc0 : c₀ ≠ 0) (hc0' : c₀ ≠ ∞) (hm : m ≠ ∞) (hgc : ∀ x, g x ≤ c₀)
    (hgm : ∫⁻ x, g x ∂μ ≤ m) {r : ℝ} (hr : μ (ball (0 : E) r) = m / c₀) :
    bathtubSup μ univ (fun x => φ ‖x‖) (m / c₀) = ∫⁻ x in ball (0 : E) r, φ ‖x‖ ∂μ ∧
    ∫⁻ x, φ ‖x‖ * g x ∂μ ≤ c₀ * ∫⁻ x in ball (0 : E) r, φ ‖x‖ ∂μ := by
  have hsup : bathtubSup μ univ (fun x => φ ‖x‖) (m / c₀) = ∫⁻ x in ball (0 : E) r, φ ‖x‖ ∂μ := by
    apply le_antisymm
    · refine iSup_le fun E' => iSup_le fun hE' => iSup_le fun _ => iSup_le fun hV => ?_
      exact setLIntegral_radial_le_ball μ hφ hE' (hV.trans hr.ge)
    · exact le_bathtubSup μ measurableSet_ball (subset_univ _) hr.le
  refine ⟨hsup, ?_⟩
  have := bathtub μ MeasurableSet.univ (a := fun x => φ ‖x‖) (hφ.measurable.comp measurable_norm) hg hc0 hc0' hm
    (fun x _ => hgc x) (by rwa [Measure.restrict_univ])
  rw [Measure.restrict_univ, hsup] at this
  exact this

end GaussianLean
