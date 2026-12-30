import Mathlib
import GaussianLean.Fourier.Localization

/-!
# Zeroth-order smoothing: `∫ g(ω)|A(ω-k)|²dω = ‖A‖² g(k) + o((1+|k|)^{-s})`

A first-order form of Lemma `lem:smooth` of the companion paper (Castruccio 2026) that needs **no derivatives**:
if `|g(ω)| ≤ C(1+|ω|)^{-s}` and `g` is *relatively continuous at infinity*
(`|g(k+η) - g(k)| ≤ δ(1+|k|)^{-s}` for `|η| ≤ ε|k|`, `|k|` large), then
`v_g(k) = ∫ g(ω)|A(ω-k)|²dω = ‖A‖₂² g(k) + o((1+|k|)^{-s})` (`smoothing_zero_52s`). This is what Lemma `lem:G` (Riemann
sums), the slow variation of the regressors and (C1)–(C2) of the proof of `thm:clt` use; the `O(|k|^{-s-2})` of the
paper's lemma is only needed for rates.

* `tendsto_tail_weight_52s`: `∫_{|η| > r}(1+|η|)^p|A(η)|² → 0` as `r → ∞`;
* **`smoothing_zero_52s`**;
* `relCont_homog_52s`: a cut-off homogeneous term `e(ω/|ω|)|ω|^{-q}` (`|ω| ≥ 1`) with `e` continuous on the sphere is
  relatively continuous at infinity, and bounded by `C(1+|ω|)^{-q}` (`homogCut_bound_52s`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Metric
open scoped Topology

namespace GaussianLean.ContPathR52s

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Tails of the weighted window: `∫_{|η| > r}(1+|η|)^p|A(η)|² → 0`. -/
theorem tendsto_tail_weight_52s {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (p : ℝ) :
    Tendsto (fun r : ℝ => ∫ η, Set.indicator {η : V | r < ‖η‖}
      (fun η => (1 + ‖η‖) ^ p * ‖A η‖ ^ 2) η) atTop (𝓝 0) := by
  have hint := integrable_weight_normSq hA hAc p
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := (volume : Measure V))
    (F := fun r : ℝ => Set.indicator {η : V | r < ‖η‖} (fun η => (1 + ‖η‖) ^ p * ‖A η‖ ^ 2))
    (f := fun _ => (0 : ℝ)) (fun η => (1 + ‖η‖) ^ p * ‖A η‖ ^ 2) ?_ ?_ hint ?_
  · simpa using h
  · exact Eventually.of_forall fun r =>
      (hint.indicator (measurableSet_lt measurable_const continuous_norm.measurable)).aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun η => ?_
    rw [Real.norm_eq_abs]
    by_cases h : η ∈ {η : V | r < ‖η‖}
    · rw [Set.indicator_of_mem h, abs_of_nonneg (mul_nonneg (rpow_nonneg (by positivity) _) (sq_nonneg _))]
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact mul_nonneg (rpow_nonneg (by positivity) _) (sq_nonneg _)
  · refine Eventually.of_forall fun η => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ‖η‖] with r hr
    have : η ∉ {η : V | r < ‖η‖} := by simp only [Set.mem_ofPred_eq, not_lt]; exact hr
    rw [Set.indicator_of_notMem this]

/-- **Zeroth-order smoothing.** If `|g(ω)| ≤ C(1+|ω|)^{-s}` (`s ≥ 0`) and `g` is relatively continuous at infinity,
then for every `δ > 0`, eventually in `|k|`, `|∫ g(ω)|A(ω-k)|²dω - g(k)∫|A|²| ≤ δ(1+|k|)^{-s}`. -/
theorem smoothing_zero_52s {g : V → ℝ} {C s : ℝ} (hs : 0 ≤ s) (hgm : AEStronglyMeasurable g)
    (hgC : ∀ ω, |g ω| ≤ C * (1 + ‖ω‖) ^ (-s))
    (hrel : ∀ δ > 0, ∃ ε > 0, ∃ R : ℝ, ∀ k η : V, R ≤ ‖k‖ → ‖η‖ ≤ ε * ‖k‖ →
      |g (k + η) - g k| ≤ δ * (1 + ‖k‖) ^ (-s))
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) :
    ∀ δ > 0, ∃ R : ℝ, ∀ k : V, R ≤ ‖k‖ →
      |locVar g A k - g k * ∫ η, ‖A η‖ ^ 2| ≤ δ * (1 + ‖k‖) ^ (-s) := by
  intro δ hδ
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hgC 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  set W0 : ℝ := ∫ η, ‖A η‖ ^ 2
  have hW0 : 0 ≤ W0 := integral_nonneg fun η => sq_nonneg _
  have hint0 : Integrable fun η : V => ‖A η‖ ^ 2 := by
    simpa using integrable_weight_normSq hA hAc 0
  have hints := integrable_weight_normSq hA hAc s
  set δ' : ℝ := δ / (2 * (W0 + 1))
  have hδ' : 0 < δ' := by positivity
  obtain ⟨ε, hε, R, hR⟩ := hrel δ' hδ'
  set δ'' : ℝ := δ / (2 * (2 * C + 1))
  have hδ'' : 0 < δ'' := by positivity
  obtain ⟨r0, hr0⟩ := eventually_atTop.1 ((tendsto_tail_weight_52s hA hAc s).eventually (gt_mem_nhds hδ''))
  refine ⟨max R (r0 / ε), fun k hk => ?_⟩
  have hkR : R ≤ ‖k‖ := le_trans (le_max_left _ _) hk
  have hkr : r0 ≤ ε * ‖k‖ := by
    have := le_trans (le_max_right _ _) hk
    rw [div_le_iff₀ hε] at this; linarith
  have hks : 0 < (1 + ‖k‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
  -- shift
  have hshift : locVar g A k = ∫ η, g (η + k) * ‖A η‖ ^ 2 := by
    unfold locVar
    have := integral_add_right_eq_self (μ := (volume : Measure V)) (fun ω => g ω * ‖A (ω - k)‖ ^ 2) k
    simpa using this.symm
  have hgk : g k * W0 = ∫ η, g k * ‖A η‖ ^ 2 := (integral_const_mul _ _).symm
  set S : Set V := {η : V | ε * ‖k‖ < ‖η‖}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  set bnd : V → ℝ := fun η => δ' * (1 + ‖k‖) ^ (-s) * ‖A η‖ ^ 2 +
    2 * C * (1 + ‖k‖) ^ (-s) * S.indicator (fun η => (1 + ‖η‖) ^ s * ‖A η‖ ^ 2) η
  have hbint : Integrable bnd :=
    (hint0.const_mul _).add ((hints.indicator hSm).const_mul _)
  have hgshift : AEStronglyMeasurable fun η => g (η + k) :=
    hgm.comp_measurePreserving (measurePreserving_add_right volume k)
  have hpt : ∀ η, |(g (η + k) - g k) * ‖A η‖ ^ 2| ≤ bnd η := by
    intro η
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖A η‖)]
    by_cases hη : η ∈ S
    · simp only [bnd, Set.indicator_of_mem hη]
      have h1 : |g (η + k)| ≤ C * ((1 + ‖η‖) ^ s * (1 + ‖k‖) ^ (-s)) := by
        refine (hgC _).trans (mul_le_mul_of_nonneg_left ?_ hC)
        have := peetre_rpow_abs (η + k) k s
        simpa [abs_of_nonneg hs] using this
      have h2 : |g k| ≤ C * ((1 + ‖η‖) ^ s * (1 + ‖k‖) ^ (-s)) := by
        refine (hgC k).trans (mul_le_mul_of_nonneg_left ?_ hC)
        have : 1 ≤ (1 + ‖η‖) ^ s := one_le_rpow (by linarith [norm_nonneg η]) hs
        nlinarith
      have h3 : |g (η + k) - g k| ≤ 2 * C * (1 + ‖k‖) ^ (-s) * (1 + ‖η‖) ^ s := by
        have := abs_sub (g (η + k)) (g k); nlinarith
      have hA2 : 0 ≤ ‖A η‖ ^ 2 := sq_nonneg _
      have : 0 ≤ δ' * (1 + ‖k‖) ^ (-s) * ‖A η‖ ^ 2 := by positivity
      calc |g (η + k) - g k| * ‖A η‖ ^ 2 ≤ 2 * C * (1 + ‖k‖) ^ (-s) * (1 + ‖η‖) ^ s * ‖A η‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h3 hA2
        _ ≤ _ := by nlinarith
    · simp only [bnd, Set.indicator_of_notMem hη, mul_zero, add_zero]
      have hηk : ‖η‖ ≤ ε * ‖k‖ := by simpa [S] using hη
      have := hR k η hkR hηk
      rw [add_comm k η] at this
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  rw [hshift, hgk, ← integral_sub]
  · have e : (fun η => g (η + k) * ‖A η‖ ^ 2 - g k * ‖A η‖ ^ 2) =
        fun η => (g (η + k) - g k) * ‖A η‖ ^ 2 := by funext η; ring
    rw [e]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun η => abs_nonneg _) hbint
      (Eventually.of_forall hpt)).trans ?_
    rw [integral_add (hint0.const_mul _) ((hints.indicator hSm).const_mul _), integral_const_mul,
      integral_const_mul]
    have htail := (hr0 (ε * ‖k‖) hkr).le
    have h1 : δ' * (1 + ‖k‖) ^ (-s) * W0 ≤ δ / 2 * (1 + ‖k‖) ^ (-s) := by
      have : δ' * W0 ≤ δ / 2 := by
        simp only [δ']
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have h2 : 2 * C * (1 + ‖k‖) ^ (-s) *
        (∫ η, S.indicator (fun η => (1 + ‖η‖) ^ s * ‖A η‖ ^ 2) η) ≤ δ / 2 * (1 + ‖k‖) ^ (-s) := by
      have : 2 * C * δ'' ≤ δ / 2 := by
        simp only [δ'']
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      calc 2 * C * (1 + ‖k‖) ^ (-s) * (∫ η, S.indicator (fun η => (1 + ‖η‖) ^ s * ‖A η‖ ^ 2) η)
          ≤ 2 * C * (1 + ‖k‖) ^ (-s) * δ'' := by
            refine mul_le_mul_of_nonneg_left htail (by positivity)
        _ = (2 * C * δ'') * (1 + ‖k‖) ^ (-s) := by ring
        _ ≤ δ / 2 * (1 + ‖k‖) ^ (-s) := mul_le_mul_of_nonneg_right this hks.le
    linarith
  · have hgb : Integrable fun η => (g (η + k) - g k) * ‖A η‖ ^ 2 :=
      hbint.mono' ((hgshift.sub aestronglyMeasurable_const).mul
        ((hAc.norm.pow 2).aestronglyMeasurable)) (Eventually.of_forall fun η => by
          rw [Real.norm_eq_abs]; exact hpt η)
    have := hgb.add (hint0.const_mul (g k))
    refine this.congr (Eventually.of_forall fun η => ?_)
    simp only [Pi.add_apply]; ring
  · exact hint0.const_mul _

/-! ### Cut-off homogeneous terms -/

/-- The cut-off homogeneous term `e(ω/|ω|)|ω|^{-q}` for `|ω| ≥ 1`, `0` otherwise. -/
noncomputable def homogCut_52s (e : V → ℝ) (q : ℝ) (ω : V) : ℝ :=
  if 1 ≤ ‖ω‖ then e (‖ω‖⁻¹ • ω) * ‖ω‖ ^ (-q) else 0

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma norm_rpow_neg_le_bracket_52s {q : ℝ} (hq : 0 ≤ q) {ω : V} (h : 1 ≤ ‖ω‖) :
    ‖ω‖ ^ (-q) ≤ 2 ^ q * (1 + ‖ω‖) ^ (-q) := by
  have h0 : 0 < ‖ω‖ := by linarith
  have h1 : (2 * ‖ω‖) ^ (-q) ≤ (1 + ‖ω‖) ^ (-q) :=
    rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [mul_rpow (by norm_num) h0.le, rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h1
  have h2 : (0 : ℝ) < 2 ^ q := by positivity
  calc ‖ω‖ ^ (-q) = 2 ^ q * ((2 ^ q)⁻¹ * ‖ω‖ ^ (-q)) := by field_simp
    _ ≤ 2 ^ q * (1 + ‖ω‖) ^ (-q) := mul_le_mul_of_nonneg_left h1 h2.le

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `|e(ω̂)|ω|^{-q}| ≤ M 2^q (1+|ω|)^{-q}` for `|e| ≤ M` on the sphere. -/
theorem homogCut_bound_52s {e : V → ℝ} {q M : ℝ} (hq : 0 ≤ q) (hM : ∀ y ∈ sphere (0 : V) 1, |e y| ≤ M)
    (hM0 : 0 ≤ M) (ω : V) : |homogCut_52s e q ω| ≤ M * 2 ^ q * (1 + ‖ω‖) ^ (-q) := by
  unfold homogCut_52s
  split_ifs with h
  · have h0 : 0 < ‖ω‖ := by linarith
    have hy : ‖ω‖⁻¹ • ω ∈ sphere (0 : V) 1 := by
      simp [norm_smul, h0.ne']
    rw [abs_mul, abs_of_nonneg (rpow_nonneg (norm_nonneg _) _), mul_assoc]
    exact mul_le_mul (hM _ hy) (norm_rpow_neg_le_bracket_52s hq h) (rpow_nonneg (norm_nonneg _) _) hM0
  · rw [abs_zero]; positivity

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `‖v/|v| - u/|u|‖ ≤ 2|v - u|/|u|`. -/
lemma norm_normalize_sub_le_52s {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v - ‖u‖⁻¹ • u‖ ≤ 2 * ‖v - u‖ / ‖u‖ := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have e : ‖v‖⁻¹ • v - ‖u‖⁻¹ • u = ‖u‖⁻¹ • (v - u) + (‖v‖⁻¹ - ‖u‖⁻¹) • v := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu0)]
  have h2 : |‖v‖⁻¹ - ‖u‖⁻¹| * ‖v‖ = |‖u‖ - ‖v‖| / ‖u‖ := by
    rw [inv_sub_inv hv0.ne' hu0.ne', abs_div, abs_of_pos (mul_pos hv0 hu0)]
    field_simp
  rw [h2]
  have h3 : |‖u‖ - ‖v‖| ≤ ‖v - u‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le v u
  rw [show 2 * ‖v - u‖ / ‖u‖ = ‖u‖⁻¹ * ‖v - u‖ + ‖v - u‖ / ‖u‖ by ring]
  gcongr

/-- **Relative continuity at infinity** of a cut-off homogeneous term with `e` continuous on the sphere. -/
theorem relCont_homog_52s {e : V → ℝ} (he : ContinuousOn e (sphere (0 : V) 1)) {q : ℝ} (hq : 0 ≤ q) :
    ∀ δ > 0, ∃ ε > 0, ∃ R : ℝ, ∀ k η : V, R ≤ ‖k‖ → ‖η‖ ≤ ε * ‖k‖ →
      |homogCut_52s e q (k + η) - homogCut_52s e q k| ≤ δ * (1 + ‖k‖) ^ (-q) := by
  intro δ hδ
  have hcomp : IsCompact (sphere (0 : V) 1) := isCompact_sphere 0 1
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn he
  set M' := max M 0
  have hM' : ∀ y ∈ sphere (0 : V) 1, |e y| ≤ M' := fun y hy => by
    have := hM y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have hM'0 : 0 ≤ M' := le_max_right _ _
  -- the two smallness parameters
  set δ1 : ℝ := δ / (2 * 4 ^ q)
  have hδ1 : 0 < δ1 := by positivity
  set δ2 : ℝ := δ / (2 * (M' + 1) * 2 ^ q)
  have hδ2 : 0 < δ2 := by positivity
  obtain ⟨ε1, hε1, hunif⟩ := Metric.uniformContinuousOn_iff.1 (hcomp.uniformContinuousOn_of_continuous he)
    δ1 hδ1
  have hcont : ContinuousAt (fun t : ℝ => t ^ (-q)) 1 := continuousAt_rpow_const 1 (-q) (Or.inl one_ne_zero)
  obtain ⟨ε2, hε2, hrp⟩ := Metric.continuousAt_iff.1 hcont δ2 hδ2
  refine ⟨min (1 / 2) (min (ε1 / 4) (ε2 / 2)), by positivity, 2, fun k η hk hη => ?_⟩
  have hε12 : min (1 / 2) (min (ε1 / 4) (ε2 / 2)) ≤ 1 / 2 := min_le_left _ _
  have hεe1 : min (1 / 2) (min (ε1 / 4) (ε2 / 2)) ≤ ε1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεe2 : min (1 / 2) (min (ε1 / 4) (ε2 / 2)) ≤ ε2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set ε := min (1 / 2) (min (ε1 / 4) (ε2 / 2))
  have hk0 : 0 < ‖k‖ := by linarith
  have hηk : ‖η‖ ≤ ‖k‖ / 2 := by nlinarith
  have hv : ‖k‖ / 2 ≤ ‖k + η‖ := by
    have := norm_sub_norm_le k (-η); rw [sub_neg_eq_add, norm_neg] at this; linarith
  have hv1 : 1 ≤ ‖k + η‖ := by linarith
  have hk1 : 1 ≤ ‖k‖ := by linarith
  have hv0 : 0 < ‖k + η‖ := by linarith
  have hku : k ≠ 0 := norm_pos_iff.1 hk0
  have hvu : k + η ≠ 0 := norm_pos_iff.1 hv0
  unfold homogCut_52s
  rw [ite_eq_left hv1, ite_eq_left hk1]
  have hyk : ‖k‖⁻¹ • k ∈ sphere (0 : V) 1 := by simp [norm_smul, hk0.ne']
  have hyv : ‖k + η‖⁻¹ • (k + η) ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv0),
      inv_mul_cancel₀ hv0.ne']
  -- directions are close
  have hdir : dist (‖k + η‖⁻¹ • (k + η)) (‖k‖⁻¹ • k) < ε1 := by
    rw [dist_eq_norm]
    refine (norm_normalize_sub_le_52s hku hvu).trans_lt ?_
    rw [add_sub_cancel_left, div_lt_iff₀ hk0]
    nlinarith
  have he1 : |e (‖k + η‖⁻¹ • (k + η)) - e (‖k‖⁻¹ • k)| < δ1 := by
    have := hunif _ hyv _ hyk hdir; rwa [Real.dist_eq] at this
  -- ratio of norms is close to 1
  set t := ‖k + η‖ / ‖k‖
  have ht : dist t 1 < ε2 := by
    rw [Real.dist_eq, show t - 1 = (‖k + η‖ - ‖k‖) / ‖k‖ by simp only [t]; field_simp, abs_div,
      abs_of_pos hk0, div_lt_iff₀ hk0]
    have := abs_norm_sub_norm_le (k + η) k
    rw [add_sub_cancel_left] at this
    nlinarith
  have he2 : |t ^ (-q) - 1| < δ2 := by
    have := hrp ht; rwa [Real.dist_eq, Real.one_rpow] at this
  have hvt : ‖k + η‖ ^ (-q) = t ^ (-q) * ‖k‖ ^ (-q) := by
    rw [← mul_rpow (by positivity) hk0.le]
    congr 1; simp only [t]; field_simp
  have hkq : ‖k‖ ^ (-q) ≤ 2 ^ q * (1 + ‖k‖) ^ (-q) := norm_rpow_neg_le_bracket_52s hq hk1
  have hvq : ‖k + η‖ ^ (-q) ≤ 2 ^ q * ‖k‖ ^ (-q) := by
    have h1 : (‖k‖ / 2) ^ (-q) = 2 ^ q * ‖k‖ ^ (-q) := by
      rw [div_rpow hk0.le (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    rw [← h1]
    exact rpow_le_rpow_of_nonpos (by positivity) hv (by linarith)
  have hkq0 : 0 ≤ ‖k‖ ^ (-q) := rpow_nonneg hk0.le _
  have hb0 : 0 ≤ (1 + ‖k‖) ^ (-q) := rpow_nonneg (by positivity) _
  have hsplit : e (‖k + η‖⁻¹ • (k + η)) * ‖k + η‖ ^ (-q) - e (‖k‖⁻¹ • k) * ‖k‖ ^ (-q) =
      (e (‖k + η‖⁻¹ • (k + η)) - e (‖k‖⁻¹ • k)) * ‖k + η‖ ^ (-q) +
        e (‖k‖⁻¹ • k) * ((t ^ (-q) - 1) * ‖k‖ ^ (-q)) := by rw [hvt]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hA : |(e (‖k + η‖⁻¹ • (k + η)) - e (‖k‖⁻¹ • k)) * ‖k + η‖ ^ (-q)| ≤ δ / 2 * (1 + ‖k‖) ^ (-q) := by
    rw [abs_mul, abs_of_nonneg (rpow_nonneg hv0.le _)]
    have h4 : (4 : ℝ) ^ q = 2 ^ q * 2 ^ q := by
      rw [← mul_rpow (by norm_num) (by norm_num)]; norm_num
    calc _ ≤ δ1 * (2 ^ q * (2 ^ q * (1 + ‖k‖) ^ (-q))) :=
          mul_le_mul he1.le (hvq.trans (mul_le_mul_of_nonneg_left hkq (by positivity)))
            (rpow_nonneg hv0.le _) hδ1.le
      _ = δ / 2 * (1 + ‖k‖) ^ (-q) := by simp only [δ1]; rw [h4]; field_simp
  have hB : |e (‖k‖⁻¹ • k) * ((t ^ (-q) - 1) * ‖k‖ ^ (-q))| ≤ δ / 2 * (1 + ‖k‖) ^ (-q) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hkq0]
    calc _ ≤ M' * (δ2 * (2 ^ q * (1 + ‖k‖) ^ (-q))) :=
          mul_le_mul (hM' _ hyk) (mul_le_mul he2.le hkq hkq0 hδ2.le) (by positivity) hM'0
      _ ≤ δ / 2 * (1 + ‖k‖) ^ (-q) := by
          have : M' * δ2 * 2 ^ q ≤ δ / 2 := by
            simp only [δ2]
            rw [show M' * (δ / (2 * (M' + 1) * 2 ^ q)) * 2 ^ q = δ / 2 * (M' / (M' + 1)) by
              field_simp]
            have : M' / (M' + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            nlinarith
          nlinarith
  linarith

end GaussianLean.ContPathR52s
