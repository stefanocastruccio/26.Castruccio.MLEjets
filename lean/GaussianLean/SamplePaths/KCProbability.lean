import Mathlib
import GaussianLean.SamplePaths.KCDyadic
/-!
# Kolmogorov–Chentsov, part 2: the probabilistic estimates on `Fin d → ℝ`

For a real process `X` on `Fin d → ℝ` (sup norm) with measurable coordinates and
`E[d(X s, X t)^p] ≤ M ‖s - t‖^q`, `q > d`:

* `measure_lt_abs_sub_le` (Markov): `P(ε < |X x - X y|) ≤ M δ^q / ε^p` when `‖x - y‖ ≤ δ`;
* `measure_not_dyGood_le` (union bound over the `(2N 2^n + 1)^d · 7^d` neighbouring pairs of the grid);
* `ae_eventually_dyGood` (Borel–Cantelli): a.s. all levels `n ≥ n₀(ω)` are good;
* `ae_tendsto_dyFloor`: `X (dyFloor n t) → X t` a.s. (summable moments);
* `exists_continuous_modification_pi`: **Kolmogorov–Chentsov on `Fin d → ℝ`**.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : (Fin d → ℝ) → Ω → ℝ}
  {p q : ℝ} {M : ℝ≥0}

/-- Markov's inequality for an increment. -/
lemma measure_lt_abs_sub_le (hmeas : ∀ t, Measurable (X t))
    (hkol : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ M * edist s t ^ q) (hp : 0 < p) (hq : 0 < q)
    (x y : Fin d → ℝ) {ε δ : ℝ} (hε : 0 < ε) (hxy : dist x y ≤ δ) :
    P {ω | ε < |X x ω - X y ω|} ≤ ENNReal.ofReal (M * δ ^ q / ε ^ p) := by
  have hδ : 0 ≤ δ := dist_nonneg.trans hxy
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  have hsub : {ω | ε < |X x ω - X y ω|} ⊆
      {ω | ENNReal.ofReal (ε ^ p) ≤ edist (X x ω) (X y ω) ^ p} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hε.le hω.le hp.le)
  have hm : AEMeasurable (fun ω => edist (X x ω) (X y ω) ^ p) P :=
    (((hmeas x).edist (hmeas y)).pow_const p).aemeasurable
  have h1 := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (ε ^ p))
  have h2 : ∫⁻ ω, edist (X x ω) (X y ω) ^ p ∂P ≤ ENNReal.ofReal (M * δ ^ q) := by
    refine (hkol x y).trans ?_
    rw [ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_nonneg hδ hq.le]
    gcongr
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hxy
  calc P {ω | ε < |X x ω - X y ω|}
      ≤ P {ω | ENNReal.ofReal (ε ^ p) ≤ edist (X x ω) (X y ω) ^ p} := measure_mono hsub
    _ ≤ ENNReal.ofReal (M * δ ^ q) / ENNReal.ofReal (ε ^ p) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hεp)) (Or.inl ENNReal.ofReal_ne_top),
        mul_comm]
      exact h1.trans h2
    _ = _ := (ENNReal.ofReal_div_of_pos hεp).symm

/-- Grid point `k / 2^n`. -/
noncomputable def dyPt (n : ℕ) (k : Fin d → ℤ) : Fin d → ℝ := fun i => (k i : ℝ) / 2 ^ n

/-- Integer coordinates of the grid points of `[-N, N]^d` at level `n`. -/
def dyBox (N n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-((N * 2 ^ n : ℕ) : ℤ)) ((N * 2 ^ n : ℕ) : ℤ)

/-- Integer offsets of neighbours. -/
def dyNbhd : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-3) 3

lemma int_mem_Icc_of_abs_le {a : ℤ} {c : ℕ} (h : |(a : ℝ)| ≤ c) : a ∈ Finset.Icc (-(c : ℤ)) c := by
  rw [abs_le] at h
  rw [Finset.mem_Icc]
  constructor
  · have : ((-(c : ℤ) : ℤ) : ℝ) ≤ a := by push_cast; linarith
    exact_mod_cast this
  · have : (a : ℝ) ≤ ((c : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

lemma not_dyGood_subset (ρ : ℝ) (N n : ℕ) :
    {ω | ¬ DyGood (fun t => X t ω) ρ N n} ⊆
      ⋃ k ∈ (dyBox N n : Finset (Fin d → ℤ)), ⋃ e ∈ (dyNbhd : Finset (Fin d → ℤ)),
        {ω | ρ ^ n < |X (dyPt n k) ω - X (dyPt n (k + e)) ω|} := by
  intro ω hω
  simp only [DyGood, Set.mem_ofPred_eq] at hω
  push Not at hω
  obtain ⟨x, y, ⟨k, rfl⟩, ⟨l, rfl⟩, hx, hy, hxy, hlt⟩ := hω
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨k, ?_, l - k, ?_, ?_⟩
  · rw [dyBox, Fintype.mem_piFinset]
    intro i
    apply int_mem_Icc_of_abs_le
    have := hx i
    simp only at this
    rw [abs_div, abs_of_pos h2, div_le_iff₀ h2] at this
    push_cast
    exact this
  · rw [dyNbhd, Fintype.mem_piFinset]
    intro i
    have := (dist_pi_le_iff (by positivity)).1 hxy i
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos h2, div_le_div_iff_of_pos_right h2,
      abs_sub_comm] at this
    have h' : |(((l - k) i : ℤ) : ℝ)| ≤ ((3 : ℕ) : ℝ) := by
      rw [Pi.sub_apply, Int.cast_sub, Nat.cast_ofNat]; exact this
    exact int_mem_Icc_of_abs_le h'
  · show ρ ^ n < |X (dyPt n k) ω - X (dyPt n (k + (l - k))) ω|
    rw [add_sub_cancel]
    exact hlt

lemma card_dyBox (N n : ℕ) : ((dyBox N n : Finset (Fin d → ℤ)).card : ℝ) ≤ (2 * N + 1) ^ d * (2 ^ d) ^ n := by
  rw [dyBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  have : ((N * 2 ^ n : ℕ) : ℤ) + 1 - -((N * 2 ^ n : ℕ) : ℤ) = ((2 * (N * 2 ^ n) + 1 : ℕ) : ℤ) := by
    push_cast; ring
  rw [this, Int.toNat_natCast, ← pow_mul, mul_comm d n, pow_mul, ← mul_pow]
  push_cast
  gcongr
  have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  nlinarith [(by positivity : (0 : ℝ) ≤ N)]

lemma card_dyNbhd : ((dyNbhd : Finset (Fin d → ℤ)).card : ℝ) = 7 ^ d := by
  rw [dyNbhd, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  norm_num

lemma measure_not_dyGood_le (hmeas : ∀ t, Measurable (X t))
    (hkol : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ M * edist s t ^ q) (hp : 0 < p) (hq : 0 < q)
    {ρ : ℝ} (hρ : 0 < ρ) (N n : ℕ) :
    P {ω | ¬ DyGood (fun t => X t ω) ρ N n} ≤
      ENNReal.ofReal (((2 * N + 1) ^ d * 7 ^ d * M * 3 ^ q) * (2 ^ d / (2 ^ q * ρ ^ p)) ^ n) := by
  set c : ℝ := M * (3 / 2 ^ n) ^ q / (ρ ^ n) ^ p
  have hc : 0 ≤ c := by positivity
  have hpair : ∀ k e, e ∈ (dyNbhd : Finset (Fin d → ℤ)) →
      P {ω | ρ ^ n < |X (dyPt n k) ω - X (dyPt n (k + e)) ω|} ≤ ENNReal.ofReal c := by
    intro k e he
    refine measure_lt_abs_sub_le hmeas hkol hp hq _ _ (pow_pos hρ n) ?_
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [dyNbhd, Fintype.mem_piFinset] at he
    have hi := Finset.mem_Icc.1 (he i)
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    simp only [dyPt, Pi.add_apply, Real.dist_eq]
    rw [← sub_div, abs_div, abs_of_pos h2, div_le_div_iff_of_pos_right h2]
    push_cast
    rw [show (k i : ℝ) - (k i + e i) = -(e i) by ring, abs_neg, abs_le]
    constructor
    · have : ((-3 : ℤ) : ℝ) ≤ e i := by exact_mod_cast hi.1
      push_cast at this; linarith
    · exact_mod_cast hi.2
  calc P {ω | ¬ DyGood (fun t => X t ω) ρ N n}
      ≤ P (⋃ k ∈ (dyBox N n : Finset (Fin d → ℤ)), ⋃ e ∈ (dyNbhd : Finset (Fin d → ℤ)),
        {ω | ρ ^ n < |X (dyPt n k) ω - X (dyPt n (k + e)) ω|}) := measure_mono (not_dyGood_subset ρ N n)
    _ ≤ ∑ k ∈ (dyBox N n : Finset (Fin d → ℤ)), ∑ e ∈ (dyNbhd : Finset (Fin d → ℤ)),
        P {ω | ρ ^ n < |X (dyPt n k) ω - X (dyPt n (k + e)) ω|} := by
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      exact measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ (dyBox N n : Finset (Fin d → ℤ)), ∑ _e ∈ (dyNbhd : Finset (Fin d → ℤ)),
        ENNReal.ofReal c :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun e he => hpair k e he
    _ = ENNReal.ofReal (((dyBox N n : Finset (Fin d → ℤ)).card : ℝ) *
        ((dyNbhd : Finset (Fin d → ℤ)).card : ℝ) * c) := by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ENNReal.ofReal_mul
        (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, mul_assoc]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [card_dyNbhd]
      have hcb := card_dyBox (d := d) N n
      have heq : ((2 * N + 1) ^ d * (2 ^ d) ^ n) * 7 ^ d * c =
          ((2 * N + 1) ^ d * 7 ^ d * M * 3 ^ q) * (2 ^ d / (2 ^ q * ρ ^ p)) ^ n := by
        simp only [c]
        rw [Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_pow_comm (by norm_num),
          ← Real.rpow_pow_comm hρ.le, div_pow, mul_pow]
        have : (0 : ℝ) < (2 ^ q) ^ n := by positivity
        have : (0 : ℝ) < (ρ ^ p) ^ n := by positivity
        field_simp
      rw [← heq]
      gcongr

/-- Summable bad-event probabilities. -/
lemma tsum_measure_not_dyGood_ne_top (hmeas : ∀ t, Measurable (X t))
    (hkol : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ M * edist s t ^ q) (hp : 0 < p) (hq : 0 < q)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : 2 ^ d / (2 ^ q * ρ ^ p) < 1) (N : ℕ) :
    ∑' n, P {ω | ¬ DyGood (fun t => X t ω) ρ N n} ≠ ∞ := by
  set A : ℝ := (2 * N + 1) ^ d * 7 ^ d * M * 3 ^ q
  set r : ℝ := 2 ^ d / (2 ^ q * ρ ^ p)
  have hr0 : 0 ≤ r := by positivity
  have hA : 0 ≤ A := by positivity
  have hterm : ∀ n : ℕ, ENNReal.ofReal (A * r ^ n) = ENNReal.ofReal A * ENNReal.ofReal r ^ n :=
    fun n => by rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_pow hr0]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n =>
    (measure_not_dyGood_le hmeas hkol hp hq hρ N n).trans (hterm n).le)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 ?_)
  exact (tsub_pos_of_lt (ENNReal.ofReal_lt_one.2 hr)).ne'

/-- **Borel–Cantelli**: almost surely, all sufficiently fine levels are good. -/
lemma ae_eventually_dyGood (hmeas : ∀ t, Measurable (X t))
    (hkol : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ M * edist s t ^ q) (hp : 0 < p) (hq : 0 < q)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : 2 ^ d / (2 ^ q * ρ ^ p) < 1) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, DyGood (fun t => X t ω) ρ N n := by
  filter_upwards [ae_eventually_notMem (tsum_measure_not_dyGood_ne_top hmeas hkol hp hq hρ hr N)]
    with ω hω
  filter_upwards [hω] with n hn
  simpa using hn

/-- `X (dyFloor n t) → X t` almost surely. -/
lemma ae_tendsto_dyFloor (hmeas : ∀ t, Measurable (X t))
    (hkol : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ M * edist s t ^ q) (hp : 0 < p) (hq : 0 < q)
    (t : Fin d → ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X (dyFloor n t) ω) atTop (𝓝 (X t ω)) := by
  set g : ℕ → Ω → ℝ≥0∞ := fun n ω => edist (X (dyFloor n t) ω) (X t ω) ^ p
  have hg : ∀ n, AEMeasurable (g n) P := fun n =>
    (((hmeas _).edist (hmeas t)).pow_const p).aemeasurable
  set a : ℝ := (1 / 2) ^ q
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hq
  have hbound : ∀ n, ∫⁻ ω, g n ω ∂P ≤ M * ENNReal.ofReal a ^ n := by
    intro n
    refine (hkol _ _).trans ?_
    rw [← ENNReal.ofReal_pow ha0]
    gcongr
    calc edist (dyFloor n t) t ^ q ≤ ENNReal.ofReal (1 / 2 ^ n) ^ q := by
          refine ENNReal.rpow_le_rpow ?_ hq.le
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (dist_dyFloor_le n t)
      _ = ENNReal.ofReal (a ^ n) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ← one_div_pow,
            ← Real.rpow_pow_comm (by norm_num)]
  have hint : ∫⁻ ω, ∑' n, g n ω ∂P ≠ ∞ := by
    rw [lintegral_tsum hg]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.2 ?_)
    exact (tsub_pos_of_lt (ENNReal.ofReal_lt_one.2 ha1)).ne'
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hg) hint] with ω hω
  have h1 : Tendsto (fun n => g n ω) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h2 : Tendsto (fun n => g n ω ^ p⁻¹) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0
    rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hp)] at this
    exact this.comp h1
  simp only [g, ENNReal.rpow_rpow_inv hp.ne'] at h2
  exact tendsto_iff_edist_tendsto_0.2 h2

/-- **Kolmogorov–Chentsov theorem on `Fin d → ℝ`.** -/
theorem exists_continuous_modification_pi (hmeas : ∀ t, Measurable (X t))
    (hkol : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ M * edist s t ^ q) (hp : 0 < p)
    (hdq : (d : ℝ) < q) :
    ∃ X' : (Fin d → ℝ) → Ω → ℝ, (∀ ω, Continuous fun t => X' t ω) ∧ (∀ t, Measurable (X' t)) ∧
      ∀ t, X' t =ᵐ[P] X t := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.cast_nonneg d) hdq
  set ρ : ℝ := (2 : ℝ) ^ ((d - q) / (2 * p))
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have hr : 2 ^ d / (2 ^ q * ρ ^ p) < 1 := by
    rw [div_lt_one (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_natCast]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    field_simp
    linarith
  have hgood : ∀ᵐ ω ∂P, ∀ N, DyUC (fun t => X t ω) N := by
    rw [ae_all_iff]
    intro N
    filter_upwards [ae_eventually_dyGood hmeas hkol hp hq hρ0 hr N] with ω hω
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hω
    exact dyUC_of_good hρ0.le hρ1 hn₀
  set S : Set Ω := {ω | ∀ N, DyUC (fun t => X t ω) N}
  set T : Set Ω := (toMeasurable P Sᶜ)ᶜ
  have hT : MeasurableSet T := (measurableSet_toMeasurable _ _).compl
  have hTS : T ⊆ S := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  have hTae : ∀ᵐ ω ∂P, ω ∈ T := by
    rw [ae_iff]
    have : {ω | ¬ ω ∈ T} = toMeasurable P Sᶜ := by ext ω; simp [T]
    rw [this, measure_toMeasurable]
    exact ae_iff.1 hgood
  classical
  refine ⟨fun t ω => if ω ∈ T then dyExt (fun s => X s ω) t else 0, fun ω => ?_, fun t => ?_,
    fun t => ?_⟩
  · by_cases h : ω ∈ T
    · simp only [h, ite_true]; exact continuous_dyExt (hTS h)
    · simp only [h, ite_false]; exact continuous_const
  · refine measurable_of_tendsto_metrizable
      (f := fun n ω => if ω ∈ T then X (dyFloor n t) ω else 0)
      (fun n => Measurable.ite hT (hmeas _) measurable_const) ?_
    rw [tendsto_pi_nhds]
    intro ω
    by_cases h : ω ∈ T
    · simp only [h, ite_true]; exact tendsto_dyExt (hTS h) t
    · simp only [h, ite_false]; exact tendsto_const_nhds
  · filter_upwards [hTae, ae_tendsto_dyFloor hmeas hkol hp hq t] with ω h1 h2
    simp only [h1, ite_true]
    exact tendsto_nhds_unique (tendsto_dyExt (hTS h1) t) h2

end GaussianLean
