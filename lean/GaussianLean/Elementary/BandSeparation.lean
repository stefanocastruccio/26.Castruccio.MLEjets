import Mathlib

/-!
# Band separation: `inf_a ∫ min{(φ_β - a)², 1} ≥ c min{(β - β₀)², 1}`

An abstract form of Steps 3–4 of the proof of `lem:bandmatern` (MLE-jets paper, `supp/part3.tex`).
Let `μ` be a finite measure, `I` a compact set of parameters, `φ_β` a family of bounded functions,
continuous in `β`, and `ψ` a bounded function with

* `φ_β = (β - β₀) ψ + o(|β - β₀|)` uniformly (a.e.) as `β → β₀` (first-order expansion);
* `∫ min{(φ_β - a)², 1} > 0` for every `a` and every `β ≠ β₀` (`φ_β` is not a.e. constant);
* `∫ (ψ - a)² > 0` for every `a` (`ψ` is not a.e. constant).

Then `∫ min{(φ_β - a)², 1} dμ ≥ c min{(β - β₀)², 1}` for all `β ∈ I`, `a ∈ ℝ`, with one `c > 0`
(`band_separation`), and the same for the infimum over `a` (`band_separation_iInf`).

The proof: near `β₀`, the variance identity `∫(ψ - a)² = ∫(ψ - ψ̄)² + m(a - ψ̄)²` (in the algebraic form
`J(a) = J(Q/m) + m(a - Q/m)²`) and a case split on `|a|`; away from `β₀`, continuity of
`(β, a) ↦ ∫ min{(φ_β - a)², 1}` (dominated convergence) on a compact set, and `|a|` large.
-/

open MeasureTheory Filter Set Topology

namespace GaussianLean

section BandSeparation

variable {X : Type*} [MeasurableSpace X]

/-- The integrand `min{(x - a)², 1}`. -/
lemma minSq_nonneg (x : ℝ) : 0 ≤ min (x ^ 2) 1 := le_min (sq_nonneg _) zero_le_one

lemma minSq_le_one (x : ℝ) : min (x ^ 2) 1 ≤ 1 := min_le_right _ _

/-- `x² ≥ y²/2 - (x - y)²`. -/
lemma sq_ge_half_sub (x y : ℝ) : y ^ 2 / 2 - (x - y) ^ 2 ≤ x ^ 2 := by nlinarith [sq_nonneg (x + x - y)]

lemma integrable_sq_sub_of_bound {μ : Measure X} [IsFiniteMeasure μ] {ψ : X → ℝ} {C : ℝ}
    (hψm : AEStronglyMeasurable ψ μ) (hC : ∀ᵐ w ∂μ, |ψ w| ≤ C) (a : ℝ) :
    Integrable (fun w => (ψ w - a) ^ 2) μ := by
  refine Integrable.of_bound (f := fun w => (ψ w - a) ^ 2)
    ((hψm.sub aestronglyMeasurable_const).pow 2) ((|C| + |a|) ^ 2) ?_
  filter_upwards [hC] with w hw
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  calc |ψ w - a| ≤ |ψ w| + |a| := abs_sub _ _
    _ ≤ |C| + |a| := by linarith [le_abs_self C]

/-- The quadratic `J(a) = ∫(ψ - a)²` is bounded below by its value at the mean `Q/m`, which is positive. -/
lemma exists_pos_le_integral_sq_sub (μ : Measure X) [IsFiniteMeasure μ] {ψ : X → ℝ} {C : ℝ}
    (hψm : AEStronglyMeasurable ψ μ) (hC : ∀ᵐ w ∂μ, |ψ w| ≤ C)
    (hψpos : ∀ a : ℝ, 0 < ∫ w, (ψ w - a) ^ 2 ∂μ) :
    ∃ V > 0, ∀ a : ℝ, V ≤ ∫ w, (ψ w - a) ^ 2 ∂μ := by
  have hint : Integrable ψ μ := Integrable.of_bound hψm C (by filter_upwards [hC] with w hw; simpa using hw)
  have hint2 : Integrable (fun w => ψ w ^ 2) μ :=
    Integrable.of_bound (hψm.pow 2) (C ^ 2) (by
      filter_upwards [hC] with w hw
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hw 2)
  set m := μ.real univ
  set P := ∫ w, ψ w ^ 2 ∂μ
  set Q := ∫ w, ψ w ∂μ
  have hJ : ∀ a : ℝ, ∫ w, (ψ w - a) ^ 2 ∂μ = P - 2 * a * Q + a ^ 2 * m := by
    intro a
    have e : (fun w => (ψ w - a) ^ 2) = fun w => (ψ w ^ 2 - (2 * a) * ψ w) + a ^ 2 := by
      funext w; ring
    have i1 : Integrable (fun w => ψ w ^ 2 - (2 * a) * ψ w) μ := hint2.sub (hint.const_mul _)
    have e1 : ∫ w, (ψ w ^ 2 - (2 * a) * ψ w) + a ^ 2 ∂μ
        = (∫ w, (ψ w ^ 2 - (2 * a) * ψ w) ∂μ) + ∫ _w, a ^ 2 ∂μ :=
      integral_add i1 (integrable_const _)
    have e2 : ∫ w, (ψ w ^ 2 - (2 * a) * ψ w) ∂μ = P - ∫ w, (2 * a) * ψ w ∂μ :=
      integral_sub hint2 (hint.const_mul _)
    rw [e, e1, e2, integral_const_mul, integral_const, smul_eq_mul]
    ring
  have hm : 0 < m := by
    rcases (measureReal_nonneg (μ := μ) (s := univ)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 := hψpos 0
      rw [hJ] at h0
      have hμ : μ univ = 0 := by
        rw [Measure.real, eq_comm, ENNReal.toReal_eq_zero_iff] at h
        rcases h with h | h
        · exact h
        · exact absurd h (measure_ne_top μ univ)
      have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.1 hμ
      have : P = 0 := by simp [P, hμ0]
      rw [this] at h0
      simp at h0
  refine ⟨∫ w, (ψ w - Q / m) ^ 2 ∂μ, hψpos _, fun a => ?_⟩
  rw [hJ, hJ]
  have : P - 2 * a * Q + a ^ 2 * m - (P - 2 * (Q / m) * Q + (Q / m) ^ 2 * m) = m * (a - Q / m) ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg hm.le (sq_nonneg (a - Q / m))]

/-- **Band separation.** See the module docstring. -/
theorem band_separation (μ : Measure X) [IsFiniteMeasure μ]
    {I : Set ℝ} (hI : IsCompact I) {β₀ : ℝ} (φ : ℝ → X → ℝ) (ψ : X → ℝ) {M C : ℝ}
    (hmeas : ∀ β ∈ I, AEStronglyMeasurable (φ β) μ)
    (hcont : ∀ᵐ w ∂μ, ContinuousOn (fun β => φ β w) I)
    (hM : ∀ β ∈ I, ∀ᵐ w ∂μ, |φ β w| ≤ M)
    (hψm : AEStronglyMeasurable ψ μ) (hC : ∀ᵐ w ∂μ, |ψ w| ≤ C)
    (hderiv : ∀ η > 0, ∃ δ > 0, ∀ β ∈ I, |β - β₀| < δ →
      ∀ᵐ w ∂μ, |φ β w - (β - β₀) * ψ w| ≤ η * |β - β₀|)
    (hpos : ∀ β ∈ I, β ≠ β₀ → ∀ a : ℝ, 0 < ∫ w, min ((φ β w - a) ^ 2) 1 ∂μ)
    (hψpos : ∀ a : ℝ, 0 < ∫ w, (ψ w - a) ^ 2 ∂μ) :
    ∃ c > 0, ∀ β ∈ I, ∀ a : ℝ, c * min ((β - β₀) ^ 2) 1 ≤ ∫ w, min ((φ β w - a) ^ 2) 1 ∂μ := by
  -- basic facts
  set F : ℝ → ℝ → X → ℝ := fun β a w => min ((φ β w - a) ^ 2) 1 with hFdef
  have hFm : ∀ β ∈ I, ∀ a : ℝ, AEStronglyMeasurable (F β a) μ := fun β hβ a =>
    (((hmeas β hβ).sub aestronglyMeasurable_const).pow 2).inf aestronglyMeasurable_const
  have hFi : ∀ β ∈ I, ∀ a : ℝ, Integrable (F β a) μ := fun β hβ a =>
    Integrable.of_bound (hFm β hβ a) 1 (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (minSq_nonneg _)]; exact minSq_le_one _)
  have hF0 : ∀ β a, 0 ≤ ∫ w, F β a w ∂μ := fun β a => integral_nonneg fun w => minSq_nonneg _
  obtain ⟨V, hV, hVle⟩ := exists_pos_le_integral_sq_sub μ hψm hC hψpos
  set m := μ.real univ
  have hm : 0 < m := by
    have h := hψpos 0
    by_contra hm'
    have hμ : μ univ = 0 := by
      have h0 : μ.real univ = 0 := le_antisymm (not_lt.1 hm') measureReal_nonneg
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top μ univ)
    rw [Measure.measure_univ_eq_zero.1 hμ] at h
    simp at h
  -- the constant `K ≥ |ψ| + 1`
  set K := max C 0 + 1
  have hK : 0 < K := by positivity
  have hψK : ∀ᵐ w ∂μ, |ψ w| ≤ K - 1 := by
    filter_upwards [hC] with w hw; simp only [K]; linarith [le_max_left C 0]
  -- choice of `η` and `δ`
  set η := min 1 (Real.sqrt (V / (4 * m)))
  have hη : 0 < η := lt_min one_pos (Real.sqrt_pos.2 (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηm : η ^ 2 * m ≤ V / 4 := by
    have h1 : η ^ 2 ≤ V / (4 * m) := by
      have := min_le_right 1 (Real.sqrt (V / (4 * m)))
      calc η ^ 2 ≤ Real.sqrt (V / (4 * m)) ^ 2 := pow_le_pow_left₀ hη.le this 2
        _ = V / (4 * m) := Real.sq_sqrt (by positivity)
    calc η ^ 2 * m ≤ V / (4 * m) * m := mul_le_mul_of_nonneg_right h1 hm.le
      _ = V / 4 := by field_simp
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hderiv η hη
  set δ := min δ₁ (1 / (4 * K))
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  -- near region
  set cn := min (V / 4) (m * K ^ 2)
  have hcn : 0 < cn := lt_min (by positivity) (by positivity)
  have near : ∀ β ∈ I, |β - β₀| < δ → ∀ a : ℝ, cn * (β - β₀) ^ 2 ≤ ∫ w, F β a w ∂μ := by
    intro β hβ hr a
    set r := |β - β₀|
    have hr1 : r < δ₁ := lt_of_lt_of_le hr (min_le_left _ _)
    have hrK : r * K ≤ 1 / 4 := by
      have : r ≤ 1 / (4 * K) := hr.le.trans (min_le_right _ _)
      calc r * K ≤ 1 / (4 * K) * K := mul_le_mul_of_nonneg_right this hK.le
        _ = 1 / 4 := by field_simp
    have hr0 : 0 ≤ r := abs_nonneg _
    have hsq : (β - β₀) ^ 2 = r ^ 2 := (sq_abs _).symm
    have hexp := hδ₁' β hβ hr1
    -- `|φ_β| ≤ r K`
    have hφ : ∀ᵐ w ∂μ, |φ β w| ≤ r * K := by
      filter_upwards [hexp, hψK] with w h1 h2
      have : |(β - β₀) * ψ w| ≤ r * (K - 1) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 hr0
      have h3 := abs_sub_abs_le_abs_sub (φ β w) ((β - β₀) * ψ w)
      nlinarith
    by_cases ha : |a| ≤ 2 * K * r
    · -- the square regime
      by_cases hβ0 : β = β₀
      · rw [hβ0, sub_self, zero_pow two_ne_zero, mul_zero]; exact hF0 _ _
      have hrpos : 0 < r := abs_pos.2 (sub_ne_zero.2 hβ0)
      set a' := a / (β - β₀)
      have hpt : ∀ᵐ w ∂μ, r ^ 2 * ((ψ w - a') ^ 2 / 2 - η ^ 2) ≤ F β a w := by
        filter_upwards [hexp, hφ] with w h1 h2
        have hsmall : |φ β w - a| ≤ 1 := by
          have := abs_sub (φ β w) a
          nlinarith
        have hF : F β a w = (φ β w - a) ^ 2 := by
          simp only [F]; refine min_eq_left ?_
          rw [← sq_abs]; nlinarith [abs_nonneg (φ β w - a)]
        rw [hF]
        have hy : (β - β₀) * ψ w - a = (β - β₀) * (ψ w - a') := by
          simp only [a']; field_simp
        have key := sq_ge_half_sub (φ β w - a) ((β - β₀) * ψ w - a)
        have e2 : (φ β w - a - ((β - β₀) * ψ w - a)) = φ β w - (β - β₀) * ψ w := by ring
        rw [e2, hy, mul_pow, hsq] at key
        have h1' : (φ β w - (β - β₀) * ψ w) ^ 2 ≤ (η * r) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        nlinarith
      have hint_lhs : Integrable (fun w => r ^ 2 * ((ψ w - a') ^ 2 / 2 - η ^ 2)) μ := by
        refine Integrable.const_mul ?_ _
        refine Integrable.sub (Integrable.div_const ?_ _) (integrable_const _)
        exact integrable_sq_sub_of_bound hψm hC a'
      have hmono := integral_mono_ae hint_lhs (hFi β hβ a) hpt
      have hcomp : ∫ w, r ^ 2 * ((ψ w - a') ^ 2 / 2 - η ^ 2) ∂μ
          = r ^ 2 * ((∫ w, (ψ w - a') ^ 2 ∂μ) / 2 - η ^ 2 * m) := by
        have hsq' : Integrable (fun w => (ψ w - a') ^ 2) μ := by
          exact integrable_sq_sub_of_bound hψm hC a'
        rw [integral_const_mul, integral_sub (hsq'.div_const _) (integrable_const _), integral_div,
          integral_const, smul_eq_mul]
        ring
      rw [hcomp] at hmono
      have hVa := hVle a'
      rw [hsq]
      calc cn * r ^ 2 ≤ V / 4 * r ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        _ ≤ r ^ 2 * ((∫ w, (ψ w - a') ^ 2 ∂μ) / 2 - η ^ 2 * m) := by nlinarith [sq_nonneg r]
        _ ≤ _ := hmono
    · -- the constant regime
      push Not at ha
      have hpt : ∀ᵐ w ∂μ, (r * K) ^ 2 ≤ F β a w := by
        filter_upwards [hφ] with w h2
        have h3 : r * K ≤ |φ β w - a| := by
          have := abs_sub_abs_le_abs_sub a (φ β w)
          rw [abs_sub_comm] at this
          linarith
        simp only [F]
        refine le_min ?_ ?_
        · rw [← sq_abs (φ β w - a)]
          exact pow_le_pow_left₀ (by positivity) h3 2
        · have := mul_nonneg hr0 hK.le; nlinarith
      have hmono := integral_mono_ae (integrable_const _) (hFi β hβ a) hpt
      rw [integral_const, smul_eq_mul] at hmono
      rw [hsq]
      calc cn * r ^ 2 ≤ m * K ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        _ = m * (r * K) ^ 2 := by ring
        _ ≤ _ := hmono
  -- far region
  set S := {β ∈ I | δ ≤ |β - β₀|}
  set M' := max M 0 + 1
  have hSc : IsCompact S :=
    hI.inter_right (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))
  set T := S ×ˢ Icc (-M') M'
  have hTc : IsCompact T := hSc.prod isCompact_Icc
  have hHc : ContinuousOn (fun x : ℝ × ℝ => ∫ w, F x.1 x.2 w ∂μ) T := by
    refine continuousOn_of_dominated (bound := fun _ => 1) (fun x hx => hFm x.1 hx.1.1 x.2)
      (fun x _ => Eventually.of_forall fun w => ?_) (integrable_const _) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (minSq_nonneg _)]; exact minSq_le_one _
    · filter_upwards [hcont] with w hw
      have h1 : ContinuousOn (fun x : ℝ × ℝ => φ x.1 w) T :=
        hw.comp continuous_fst.continuousOn fun x hx => hx.1.1
      have h2 : ContinuousOn (fun x : ℝ × ℝ => (φ x.1 w - x.2) ^ 2) T :=
        (h1.sub continuous_snd.continuousOn).pow 2
      exact continuous_min.comp_continuousOn (h2.prodMk continuousOn_const)
  obtain ⟨cf, hcf, hcfle⟩ : ∃ cf > 0, ∀ x ∈ T, cf ≤ ∫ w, F x.1 x.2 w ∂μ := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · exact ⟨1, one_pos, fun x hx => by rw [hT] at hx; exact hx.elim⟩
    obtain ⟨x, hx, hxmin⟩ := hTc.exists_isMinOn hT hHc
    refine ⟨_, hpos x.1 hx.1.1 ?_ x.2, fun y hy => hxmin hy⟩
    intro h
    have := hx.1.2
    rw [h, sub_self, abs_zero] at this
    linarith
  have far : ∀ β ∈ S, ∀ a : ℝ, min cf m ≤ ∫ w, F β a w ∂μ := by
    intro β hβ a
    by_cases ha : |a| ≤ M'
    · exact (min_le_left _ _).trans (hcfle (β, a) ⟨hβ, abs_le.1 ha⟩)
    · push Not at ha
      have h1 : ∀ᵐ w ∂μ, F β a w = 1 := by
        filter_upwards [hM β hβ.1] with w hw
        simp only [F]
        refine min_eq_right ?_
        have h3 : 1 ≤ |φ β w - a| := by
          have := abs_sub_abs_le_abs_sub a (φ β w)
          rw [abs_sub_comm] at this
          simp only [M'] at ha
          linarith [le_max_left M 0]
        rw [← sq_abs]; nlinarith
      rw [integral_congr_ae h1, integral_const, smul_eq_mul, mul_one]
      exact min_le_right _ _
  -- combine
  refine ⟨min cn (min cf m), lt_min hcn (lt_min hcf hm), fun β hβ a => ?_⟩
  by_cases hr : |β - β₀| < δ
  · calc min cn (min cf m) * min ((β - β₀) ^ 2) 1 ≤ cn * (β - β₀) ^ 2 :=
          mul_le_mul (min_le_left _ _) (min_le_left _ _) (minSq_nonneg _) hcn.le
      _ ≤ _ := near β hβ hr a
  · push Not at hr
    calc min cn (min cf m) * min ((β - β₀) ^ 2) 1 ≤ min cf m * 1 :=
          mul_le_mul (min_le_right _ _) (minSq_le_one _) (minSq_nonneg _) (lt_min hcf hm).le
      _ = min cf m := mul_one _
      _ ≤ _ := far β ⟨hβ, hr⟩ a

/-- **Band separation**, infimum form: `inf_a ∫ min{(φ_β - a)², 1} ≥ c min{(β - β₀)², 1}`. -/
theorem band_separation_iInf (μ : Measure X) [IsFiniteMeasure μ]
    {I : Set ℝ} (hI : IsCompact I) {β₀ : ℝ} (φ : ℝ → X → ℝ) (ψ : X → ℝ) {M C : ℝ}
    (hmeas : ∀ β ∈ I, AEStronglyMeasurable (φ β) μ)
    (hcont : ∀ᵐ w ∂μ, ContinuousOn (fun β => φ β w) I)
    (hM : ∀ β ∈ I, ∀ᵐ w ∂μ, |φ β w| ≤ M)
    (hψm : AEStronglyMeasurable ψ μ) (hC : ∀ᵐ w ∂μ, |ψ w| ≤ C)
    (hderiv : ∀ η > 0, ∃ δ > 0, ∀ β ∈ I, |β - β₀| < δ →
      ∀ᵐ w ∂μ, |φ β w - (β - β₀) * ψ w| ≤ η * |β - β₀|)
    (hpos : ∀ β ∈ I, β ≠ β₀ → ∀ a : ℝ, 0 < ∫ w, min ((φ β w - a) ^ 2) 1 ∂μ)
    (hψpos : ∀ a : ℝ, 0 < ∫ w, (ψ w - a) ^ 2 ∂μ) :
    ∃ c > 0, ∀ β ∈ I, c * min ((β - β₀) ^ 2) 1 ≤ ⨅ a : ℝ, ∫ w, min ((φ β w - a) ^ 2) 1 ∂μ := by
  obtain ⟨c, hc, h⟩ := band_separation μ hI φ ψ hmeas hcont hM hψm hC hderiv hpos hψpos
  exact ⟨c, hc, fun β hβ => le_ciInf fun a => h β hβ a⟩

end BandSeparation

end GaussianLean
