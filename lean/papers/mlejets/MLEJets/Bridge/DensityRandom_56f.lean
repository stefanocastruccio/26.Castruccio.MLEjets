import MLEJets.Bridge.DensityEqui_56f
import AsymptoticStats.Concentration

/-!
# `prop:density`(d), independent points satisfy `ass:nlequi` almost surely

Paper: `supp/part2.tex`, `prop:density`(d): "almost surely, for `n` independent points with a continuous density `ρ ≥ c_ρ > 0` on
`D̄`, with `r_n = (log²n/n)^{1/d}`".

* `chernoff_two_56f`: `P(|∑X_i - E∑X_i| ≥ εμ) ≤ 2exp(-ε²μ/4)`, `X_i ∈ [0,1]` independent, `E∑X_i ≤ μ`, `0 < ε ≤ 1`.
* `cell_conc_56f`: cell counts at side `er_n` are within `en s^d` of their means, for all cells, all large `n`, almost surely
  (Borel–Cantelli).
* **`random_nlequi_56f`**.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Topology Matrix Set Metric Module GaussianLean ProbabilityTheory
open scoped ENNReal

namespace MLEJets.DensityR56f

open MLEJets.DensCounterR56f AsymptoticStats AsymptoticStats.RandomDesign

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Two-sided multiplicative Chernoff bound.** -/
theorem chernoff_two_56f {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι)
    {X : ι → Ω → ℝ} (hind : iIndepFun X P) (hm : ∀ i, Measurable (X i)) (h01 : ∀ i ω, X i ω ∈ Icc (0 : ℝ) 1) {μ ε : ℝ}
    (hμ : ∑ i ∈ s, P[X i] ≤ μ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    P.real {ω | ε * μ ≤ |∑ i ∈ s, X i ω - ∑ i ∈ s, P[X i]|} ≤ 2 * Real.exp (-(ε ^ 2 * μ / 4)) := by
  set M := ∑ i ∈ s, P[X i] with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => integral_nonneg fun ω => (h01 i ω).1
  have hμ0 : 0 ≤ μ := hM0.trans hμ
  have hmS : Measurable (∑ i ∈ s, X i) := by fun_prop
  have hbd : ∀ ω, |(∑ i ∈ s, X i) ω| ≤ s.card := by
    intro ω
    rw [Finset.sum_apply, abs_of_nonneg (Finset.sum_nonneg fun i _ => (h01 i ω).1)]
    calc ∑ i ∈ s, X i ω ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ => (h01 i ω).2
      _ = s.card := by simp
  have hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * (∑ i ∈ s, X i) ω)) P := fun t =>
    integrable_exp_mul_of_bdd hmS hbd t
  have hexp : ∀ t : ℝ, |t| ≤ 1 → Real.exp t - 1 ≤ t + t ^ 2 := fun t ht => by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le ht)).2; linarith
  have hup : P.real {ω | M + ε * μ ≤ (∑ i ∈ s, X i) ω} ≤ Real.exp (-(ε ^ 2 * μ / 4)) := by
    refine (measure_ge_le_exp_mul_mgf (M + ε * μ) (by positivity : 0 ≤ ε / 2) (hint _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mgf_sum_le s hind hm h01 _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := hexp (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 : (Real.exp (ε / 2) - 1) * M ≤ (ε / 2 + (ε / 2) ^ 2) * M := mul_le_mul_of_nonneg_right h1 hM0
    have h3 : (ε / 2) ^ 2 * M ≤ (ε / 2) ^ 2 * μ := mul_le_mul_of_nonneg_left hμ (sq_nonneg _)
    rw [← hM]; nlinarith
  have hlo : P.real {ω | (∑ i ∈ s, X i) ω ≤ M - ε * μ} ≤ Real.exp (-(ε ^ 2 * μ / 4)) := by
    refine (measure_le_le_exp_mul_mgf (M - ε * μ) (by linarith : -(ε / 2) ≤ 0) (hint _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mgf_sum_le s hind hm h01 _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := hexp (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    have h2 : (Real.exp (-(ε / 2)) - 1) * M ≤ (-(ε / 2) + (-(ε / 2)) ^ 2) * M := mul_le_mul_of_nonneg_right h1 hM0
    have h3 : (ε / 2) ^ 2 * M ≤ (ε / 2) ^ 2 * μ := mul_le_mul_of_nonneg_left hμ (sq_nonneg _)
    rw [← hM]; nlinarith
  have hsub : {ω | ε * μ ≤ |∑ i ∈ s, X i ω - M|} ⊆
      {ω | M + ε * μ ≤ (∑ i ∈ s, X i) ω} ∪ {ω | (∑ i ∈ s, X i) ω ≤ M - ε * μ} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, le_abs] at hω
    rcases hω with h | h
    · left; rw [Set.mem_ofPred_eq, Finset.sum_apply]; linarith
    · right; rw [Set.mem_ofPred_eq, Finset.sum_apply]; linarith
  calc _ ≤ P.real ({ω | M + ε * μ ≤ (∑ i ∈ s, X i) ω} ∪ {ω | (∑ i ∈ s, X i) ω ≤ M - ε * μ}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- `r_n = (log²n/n)^{1/d}`. -/
def rrand_56f (d n : ℕ) : ℝ := (Real.log n ^ 2 / n) ^ (1 / (d : ℝ))

lemma rrand_pos_56f {n : ℕ} (hn : 2 ≤ n) : 0 < rrand_56f d n := by
  have h1 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have h2 : (0 : ℝ) < n := by positivity
  unfold rrand_56f; positivity

lemma rrand_pow_56f (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * rrand_56f d n ^ d = Real.log n ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold rrand_56f
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hd0, Real.rpow_one]
  field_simp

lemma rrand_rate_56f (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, rrand_56f d n ≤ (n : ℝ) ^ (-(1 / (d : ℝ)) + δ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := ((isLittleO_log_rpow_atTop (by positivity : 0 < δ * d / 2)).bound one_pos)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg (Real.rpow_nonneg hn0.le _), one_mul] at hn
  have h2 : Real.log n ^ 2 / n ≤ (n : ℝ) ^ (δ * d - 1) := by
    rw [Real.rpow_sub_one hn0.ne', div_le_div_iff_of_pos_right hn0]
    refine (pow_le_pow_left₀ hlog hn 2).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
  unfold rrand_56f
  refine (Real.rpow_le_rpow (by positivity) h2 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_mul hn0.le]; congr 1; field_simp; ring

lemma rrand_lim_56f (hd : 1 ≤ d) : Tendsto (rrand_56f d) atTop (𝓝 0) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / (d : ℝ)) + 1 / (2 * d))) atTop (𝓝 0) := by
    have : -(1 / (d : ℝ)) + 1 / (2 * d) = -(1 / (2 * d)) := by field_simp; ring
    rw [this]
    exact (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' ((eventually_ge_atTop 2).mono fun n hn => (rrand_pos_56f hn).le)
    (rrand_rate_56f hd (by positivity)) h1

/-- The number of cells of side `s` meeting a ball is polynomial in `1/s`. -/
lemma cells_card_56f {R s : ℝ} (hR : 0 ≤ R) (hs : 0 < s) :
    ∃ T : Finset (Fin d → ℤ), (∀ y : E, ‖y‖ ≤ R → (fun i => ⌊y i / s⌋) ∈ T) ∧ (T.card : ℝ) ≤ (2 * R / s + 5) ^ d := by
  classical
  set B : ℤ := ⌈R / s⌉ + 1 with hB
  have hRs : 0 ≤ R / s := by positivity
  have hB0 : 0 ≤ ⌈R / s⌉ := Int.ceil_nonneg hRs
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-B) B, fun y hy => ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    have h1 : |y i| ≤ R := by
      have := PiLp.norm_apply_le y i; rw [Real.norm_eq_abs] at this; exact this.trans hy
    have h2 : |y i / s| ≤ R / s := by rw [abs_div, abs_of_pos hs]; exact div_le_div_of_nonneg_right h1 hs.le
    have h3 := abs_le.1 h2
    have h4 := Int.le_ceil (R / s)
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast [hB]; linarith
    · have : ⌊y i / s⌋ ≤ ⌊R / s⌋ := Int.floor_le_floor h3.2
      have := Int.floor_le_ceil (R / s)
      omega
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    push_cast
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
    have h5 : ((B + 1 - -B).toNat : ℝ) = 2 * (B : ℝ) + 1 := by
      have : 0 ≤ B + 1 - -B := by omega
      have h6 : (((B + 1 - -B).toNat : ℤ) : ℝ) = ((B + 1 - -B : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg this]
      rw [Int.cast_natCast] at h6
      rw [h6]; push_cast; ring
    rw [h5]
    have := Int.ceil_lt_add_one (R / s)
    have h7 : (B : ℝ) = (⌈R / s⌉ : ℝ) + 1 := by rw [hB]; push_cast; ring
    rw [h7, show 2 * R / s = 2 * (R / s) by ring]
    linarith

/-- `(Cn)^d exp(-c log²n)` is eventually `≤ 1/n²`. -/
lemma poly_logsq_56f (C : ℝ) (hC : 1 ≤ C) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (C * n) ^ d * (2 * Real.exp (-(c * Real.log n ^ 2))) ≤ 1 / (n : ℝ) ^ 2 := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop ((d + 3) / c), hlog.eventually_ge_atTop (Real.log (2 * C ^ d)), eventually_ge_atTop 1,
    hlog.eventually_ge_atTop 0] with n h1 h2 h3 h4
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  have hC0 : 0 < C := by linarith
  have h5 : (d + 3 : ℝ) * Real.log n ≤ c * Real.log n ^ 2 := by
    rw [div_le_iff₀ hc] at h1
    nlinarith
  have h6 : Real.exp (-(c * Real.log n ^ 2)) ≤ ((n : ℝ) ^ (d + 3))⁻¹ := by
    rw [← Real.exp_log (pow_pos hn (d + 3)), ← Real.exp_neg, Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    push_cast; linarith
  have h7 : 2 * C ^ d ≤ n := by
    have := Real.exp_le_exp.2 h2
    rwa [Real.exp_log (by positivity), Real.exp_log hn] at this
  rw [le_div_iff₀ (by positivity)]
  calc (C * n) ^ d * (2 * Real.exp (-(c * Real.log n ^ 2))) * (n : ℝ) ^ 2 ≤
        (C * n) ^ d * (2 * ((n : ℝ) ^ (d + 3))⁻¹) * (n : ℝ) ^ 2 := by gcongr
    _ = 2 * C ^ d / n := by rw [mul_pow, pow_add]; field_simp
    _ ≤ 1 := by rw [div_le_one hn]; exact h7

section Random

/-- **Cell counts of independent points**: for `0 < e ≤ 1` and `s_n = er_n`, almost surely, for all large `n`, for every cell,
`|#(cell of y) - nν(cell of y)| ≤ e'ns_n^d`. -/
theorem cell_conc_56f {Ω : Type*} [MeasurableSpace Ω] {ℙr : Measure Ω} [IsProbabilityMeasure ℙr] (hd : 1 ≤ d)
    {X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : ∀ n, iIndepFun (X n) ℙr) (hm : ∀ n i, Measurable (X n i))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hlaw : ∀ n i, ℙr.map (X n i) = ν) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ y ∂ν, ‖y‖ ≤ R) {ρm : ℝ} (hρm : 1 ≤ ρm) (hup : ν ≤ ENNReal.ofReal ρm • volume) {e e' : ℝ} (he : 0 < e)
    (he' : 0 < e') (he1 : e' ≤ 1) :
    ∀ᵐ ω ∂ℙr, ∀ᶠ n : ℕ in atTop, ∀ y : EuclideanSpace ℝ (Fin d),
      |(cellCnt_56f (fun j : Fin n => X n j ω) (e * rrand_56f d n) y : ℝ) -
        n * ν.real {z | cellPt_56f (e * rrand_56f d n) z = cellPt_56f (e * rrand_56f d n) y}| ≤
          e' * (n * (e * rrand_56f d n) ^ d) := by
  classical
  set sn : ℕ → ℝ := fun n => e * rrand_56f d n with hsn
  -- the cell sets and the counts as sums
  set Cl : ℕ → (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) := fun n k => cellPt_56f (sn n) ⁻¹' {latPt_56f (sn n) k} with hCl
  have hClm : ∀ n k, MeasurableSet (Cl n k) := fun n k => measurable_cellPt_56f _ (measurableSet_singleton _)
  set Y : ℕ → (Fin d → ℤ) → ℕ → Ω → ℝ := fun n k i ω => (Cl n k).indicator 1 (X n i ω) with hY
  have hYm : ∀ n k i, Measurable (Y n k i) := fun n k i => (measurable_one.indicator (hClm n k)).comp (hm n i)
  have hYind : ∀ n k, iIndepFun (Y n k) ℙr := fun n k =>
    (hind n).comp (fun _ => (Cl n k).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) fun _ => measurable_one.indicator (hClm n k)
  have hY01 : ∀ n k i ω, Y n k i ω ∈ Icc (0 : ℝ) 1 := fun n k i ω => by
    simp only [hY, Set.indicator]; split_ifs <;> simp
  have hYE : ∀ n k i, ℙr[Y n k i] = ν.real (Cl n k) := fun n k i => by
    have h1 : ∫ ω, Y n k i ω ∂ℙr = ∫ y, (Cl n k).indicator 1 y ∂(ℙr.map (X n i)) :=
      (integral_map (hm n i).aemeasurable (measurable_one.indicator (hClm n k)).aestronglyMeasurable).symm
    rw [h1, hlaw, integral_indicator_one (hClm n k)]
  have hp : ∀ n k, 0 < sn n → ν.real (Cl n k) ≤ ρm * sn n ^ d := fun n k hs => by
    have h1 : ν (Cl n k) ≤ ENNReal.ofReal (ρm * sn n ^ d) := by
      refine (hup (Cl n k)).trans (le_of_eq ?_)
      have h2 : volume (Cl n k) = ENNReal.ofReal (sn n ^ d) := by
        rw [← MLEJets.StratInfoR53i.volume_cube_53i hs k]
        congr 1; ext y; simpa [Cl] using cellPt_eq_iff_56f hs y k
      rw [Measure.smul_apply, h2, smul_eq_mul, ← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  -- the finite set of relevant cells
  have hT : ∀ n, ∃ T : Finset (Fin d → ℤ), 0 < sn n → (∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ R → (fun i => ⌊y i / sn n⌋) ∈ T) ∧
      (T.card : ℝ) ≤ (2 * R / sn n + 5) ^ d := fun n => by
    by_cases h : 0 < sn n
    · obtain ⟨T, h1, h2⟩ := cells_card_56f (d := d) hR h; exact ⟨T, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose T hTp using hT
  set Bad : ℕ → Set Ω := fun n => ⋃ k ∈ T n, {ω | e' / ρm * (ρm * (n * sn n ^ d)) ≤
    |∑ i ∈ Finset.range n, Y n k i ω - ∑ i ∈ Finset.range n, ℙr[Y n k i]|} with hBad
  -- the probability of a failure
  have hspos : ∀ n : ℕ, 2 ≤ n → 0 < sn n := fun n hn => mul_pos he (rrand_pos_56f hn)
  set c := (e' / ρm) ^ 2 * (ρm * e ^ d) / 4 with hc
  have hc0 : 0 < c := by positivity
  set C := 2 * R / e + 5 with hC
  have hC1 : 1 ≤ C := by have : 0 ≤ 2 * R / e := by positivity
                         linarith
  have hlogt : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hprob : ∀ᶠ n : ℕ in atTop, ℙr (Bad n) ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    filter_upwards [poly_logsq_56f (d := d) C hC1 hc0, eventually_ge_atTop 2, hlogt.eventually_ge_atTop 1] with n h1 h2 h3
    have hs := hspos n h2
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hnsd : (n : ℝ) * sn n ^ d = e ^ d * Real.log n ^ 2 := by
      rw [hsn]; simp only; rw [mul_pow, ← rrand_pow_56f hd (by omega : 1 ≤ n)]; ring
    have hr1 : 1 / (n : ℝ) ≤ rrand_56f d n := by
      have h4 : 1 / (n : ℝ) ≤ Real.log n ^ 2 / n := div_le_div_of_nonneg_right (one_le_pow₀ h3) (by linarith)
      have h5 : (1 / (n : ℝ)) ^ (1 / (d : ℝ)) ≤ rrand_56f d n := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      refine le_trans ?_ h5
      have h6 : 1 / (d : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hd)]; exact_mod_cast hd
      calc 1 / (n : ℝ) = (1 / (n : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one (by linarith)).2 hn) h6
    have hcardT : ((T n).card : ℝ) ≤ (C * n) ^ d := by
      refine (hTp n hs).2.trans (pow_le_pow_left₀ (by positivity) ?_ d)
      have h7 : 2 * R / sn n ≤ 2 * R / e * n := by
        rw [div_le_iff₀ hs]
        have h8 : 1 ≤ n * rrand_56f d n := by
          rw [div_le_iff₀ (by linarith)] at hr1; linarith
        calc 2 * R = 2 * R * 1 := by ring
          _ ≤ 2 * R * (n * rrand_56f d n) := by gcongr
          _ = _ := by simp only [hsn]; field_simp
      calc 2 * R / sn n + 5 ≤ 2 * R / e * n + 5 * n := by linarith
        _ = C * n := by rw [hC]; ring
    have hone : ∀ k ∈ T n, ℙr {ω | e' / ρm * (ρm * (n * sn n ^ d)) ≤
        |∑ i ∈ Finset.range n, Y n k i ω - ∑ i ∈ Finset.range n, ℙr[Y n k i]|} ≤
        ENNReal.ofReal (2 * Real.exp (-(c * Real.log n ^ 2))) := by
      intro k _
      have h9 := chernoff_two_56f (P := ℙr) (Finset.range n) (hYind n k) (hYm n k) (hY01 n k)
        (μ := ρm * (n * sn n ^ d)) (ε := e' / ρm) (by
          simp only [hYE, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          calc (n : ℝ) * ν.real (Cl n k) ≤ n * (ρm * sn n ^ d) := by gcongr; exact hp n k hs
            _ = _ := by ring) (by positivity) ((div_le_one (by linarith)).2 (he1.trans hρm))
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal (h9.trans (le_of_eq ?_))
      rw [hnsd, hc]; congr 3; ring
    calc ℙr (Bad n) ≤ ∑ k ∈ T n, ENNReal.ofReal (2 * Real.exp (-(c * Real.log n ^ 2))) :=
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hone)
      _ = ENNReal.ofReal ((T n).card * (2 * Real.exp (-(c * Real.log n ^ 2)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) :=
          ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcardT (by positivity)).trans h1)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hprob
  have hsum : ∑' n, ℙr (if n₀ ≤ n then Bad n else ∅) ≠ ∞ := by
    have h1 : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 := Real.summable_one_div_nat_pow.2 one_lt_two
    refine ne_top_of_le_ne_top h1.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    split_ifs with h
    · exact hn₀ n h
    · simp
  have hBC := ae_eventually_notMem hsum
  have hin : ∀ᵐ ω ∂ℙr, ∀ n i, ‖X n i ω‖ ≤ R := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    have h1 := hsupp
    rw [← hlaw n i] at h1
    exact ae_of_ae_map (hm n i).aemeasurable h1
  filter_upwards [hBC, hin] with ω h1 h2
  filter_upwards [h1, eventually_ge_atTop n₀, eventually_ge_atTop 2] with n h3 h4 h5 y
  have hs := hspos n h5
  rw [ite_eq_left h4] at h3
  set k : Fin d → ℤ := fun i => ⌊y i / sn n⌋ with hk
  have hset : {z : EuclideanSpace ℝ (Fin d) | cellPt_56f (e * rrand_56f d n) z = cellPt_56f (e * rrand_56f d n) y} = Cl n k := rfl
  have hcnt : (cellCnt_56f (fun j : Fin n => X n j ω) (e * rrand_56f d n) y : ℝ) = ∑ i ∈ Finset.range n, Y n k i ω := by
    unfold cellCnt_56f
    rw [Finset.card_filter, Finset.sum_range fun i => Y n k i ω]; push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : cellPt_56f (e * rrand_56f d n) (X n j ω) = cellPt_56f (e * rrand_56f d n) y ↔ X n j ω ∈ Cl n k := Iff.rfl
    simp only [hY]
    by_cases hj : X n j ω ∈ Cl n k
    · rw [Set.indicator_of_mem hj, ite_eq_left (hiff.2 hj)]; rfl
    · rw [Set.indicator_of_notMem hj, ite_eq_right fun h => hj (hiff.1 h)]
  rw [hset, hcnt]
  have hE : ∑ i ∈ Finset.range n, ℙr[Y n k i] = n * ν.real (Cl n k) := by
    simp only [hYE, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsd : 0 ≤ e' * ((n : ℝ) * sn n ^ d) := by positivity
  by_cases hkT : k ∈ T n
  · have h6 : ω ∉ {ω | e' / ρm * (ρm * (n * sn n ^ d)) ≤
        |∑ i ∈ Finset.range n, Y n k i ω - ∑ i ∈ Finset.range n, ℙr[Y n k i]|} := fun h7 =>
      h3 (mem_iUnion₂.2 ⟨k, hkT, h7⟩)
    rw [Set.mem_ofPred_eq, not_le, hE] at h6
    refine h6.le.trans (le_of_eq ?_)
    have : ρm ≠ 0 := by linarith
    simp only [hsn]; field_simp
  · -- no point and no mass in the cell
    have hnot : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ R → z ∉ Cl n k := fun z hz hzk => by
      have h7 : cellPt_56f (sn n) z = latPt_56f (sn n) k := hzk
      have h8 := latPt_injective_56f hs h7
      exact hkT (h8 ▸ (hTp n hs).1 z hz)
    have h9 : ν.real (Cl n k) = 0 := by
      rw [Measure.real, measure_eq_zero_iff_ae_notMem.2 (hsupp.mono hnot), ENNReal.toReal_zero]
    have h10 : ∑ i ∈ Finset.range n, Y n k i ω = 0 := Finset.sum_eq_zero fun i _ =>
      Set.indicator_of_notMem (hnot _ (h2 n i)) _
    rw [h9, h10, mul_zero, sub_zero, abs_zero]
    exact hsd

/-- **`prop:density`(d), independent points**: `D` bounded measurable, `ρ` continuous on `D̄`, `ρ ≥ c_ρ > 0`, `∫_Dρ = 1`; for each `n`
the design consists of `n` independent points with density `ρ` on `D` (`X n i = Y i` gives the first `n` points of one sequence).
Almost surely `ass:nlequi` holds with `r_n = (log²n/n)^{1/d}`, for every degree `m` admissible in `ass:nlregular`. -/
theorem random_nlequi_56f {Ω : Type*} [MeasurableSpace Ω] {ℙr : Measure Ω} [IsProbabilityMeasure ℙr] (hd : 1 ≤ d) {s : ℝ} {m : ℕ}
    (hm1 : max d 1 ≤ m) (hm2 : s < 2 * (m : ℝ) + 2 + d) (hm3 : 2 * (d : ℝ) / ((m : ℝ) + 1 + d) < 1 - d / s)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D) (hDb : Bornology.IsBounded D)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρc : ContinuousOn ρ (closure D)) {cρ : ℝ} (hcρ : 0 < cρ)
    (hρ : ∀ y ∈ closure D, cρ ≤ ρ y) (hρ1 : ∫ y in D, ρ y = 1)
    {X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : ∀ n, iIndepFun (X n) ℙr) (hm : ∀ n i, Measurable (X n i))
    (hlaw : ∀ n i, ℙr.map (X n i) = (volume.restrict D).withDensity fun y => ENNReal.ofReal (ρ y)) :
    ∀ᵐ ω ∂ℙr, AssNlequi_56f s D ρ m (rrand_56f d) (Kn := fun n => n) (fun n (j : Fin n) => X n j ω) := by
  classical
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume.restrict D).withDensity fun y => ENNReal.ofReal (ρ y) with hν
  have hνp : IsProbabilityMeasure ν := by
    rw [← hlaw 0 0]; exact (Measure.isProbabilityMeasure_map_iff (hm 0 0).aemeasurable).2 inferInstance
  have hDc : IsCompact (closure D) := hDb.isCompact_closure
  set ρp := sSup (ρ '' closure D) with hρp
  have hbdd : BddAbove (ρ '' closure D) := (hDc.image_of_continuousOn hρc).bddAbove
  have hρle : ∀ y ∈ closure D, ρ y ≤ ρp := fun y hy => le_csSup hbdd ⟨y, hy, rfl⟩
  have hDne : (closure D).Nonempty := by
    by_contra hemp
    have hemp' : D = ∅ := Set.subset_eq_empty subset_closure (Set.not_nonempty_iff_eq_empty.1 hemp)
    rw [hemp'] at hρ1; simp at hρ1
  obtain ⟨y0, hy0⟩ := hDne
  have hρp0 : 0 < ρp := hcρ.trans_le ((hρ y0 hy0).trans (hρle y0 hy0))
  set ρm := max ρp 1 with hρm
  have hup : ν ≤ ENNReal.ofReal ρm • volume := by
    calc ν ≤ ENNReal.ofReal ρm • volume.restrict D := by
          rw [← withDensity_const]
          refine withDensity_mono ?_
          filter_upwards [ae_restrict_mem hDm] with y hy
          exact ENNReal.ofReal_le_ofReal ((hρle y (subset_closure hy)).trans (le_max_left _ _))
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  have hinD : ∀ᵐ y ∂ν, y ∈ D := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hDm)
  obtain ⟨R, hR⟩ := hDb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hsupp : ∀ᵐ y ∂ν, ‖y‖ ≤ max R 0 := hinD.mono fun y hy =>
    (mem_closedBall_zero_iff.1 (hR hy)).trans (le_max_left _ _)
  have hin : ∀ᵐ ω ∂ℙr, ∀ n i, X n i ω ∈ D := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    have h1 := hinD
    rw [← hlaw n i] at h1
    exact ae_of_ae_map (hm n i).aemeasurable h1
  have hconc := ae_all_iff.2 fun k : ℕ => cell_conc_56f hd hind hm hlaw (le_max_right R 0) hsupp (le_max_right ρp 1) hup
    (e := 1 / ((k : ℝ) + 1)) (e' := 1 / ((k : ℝ) + 1)) (by positivity) (by positivity)
    ((div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  have hrpos : ∀ᶠ n in atTop, 0 < rrand_56f d n := (eventually_ge_atTop 2).mono fun n hn => rrand_pos_56f hn
  have hK : Tendsto (fun n : ℕ => n) atTop atTop := tendsto_id
  -- the mass of a cell
  have hνset : ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → ν A = ∫⁻ y in A ∩ D, ENNReal.ofReal (ρ y) := fun A hA => by
    rw [hν, withDensity_apply _ hA, Measure.restrict_restrict hA]
  filter_upwards [hconc, hin] with ω h1 h2
  have hcell : CellEqui_56f D ρ ρp (rrand_56f d) (Kn := fun n => n) (fun n (j : Fin n) => X n j ω) := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
    set e := 1 / ((k : ℝ) + 1) with he
    have he0 : 0 < e := by positivity
    refine ⟨fun n => e * rrand_56f d n, ?_, fun K hKc hKD => ?_⟩
    · filter_upwards [h1 k, hrpos] with n hn hrn
      have hs : 0 < e * rrand_56f d n := mul_pos he0 hrn
      refine ⟨hs, mul_le_mul_of_nonneg_right (by linarith) hrn.le, fun y => ?_⟩
      have h3 := (abs_le.1 (hn y)).2
      set A := {z : EuclideanSpace ℝ (Fin d) | cellPt_56f (e * rrand_56f d n) z = cellPt_56f (e * rrand_56f d n) y} with hA
      have hAv : volume A = ENNReal.ofReal ((e * rrand_56f d n) ^ d) := by
        rw [← cell_vol_56f hs y]; congr 1; ext z; exact eq_comm
      have hAm : MeasurableSet A := measurable_cellPt_56f _ (measurableSet_singleton _)
      have h4 : ν.real A ≤ ρp * (e * rrand_56f d n) ^ d := by
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        rw [hνset A hAm]
        calc ∫⁻ y in A ∩ D, ENNReal.ofReal (ρ y) ≤ ∫⁻ y in A ∩ D, ENNReal.ofReal ρp :=
              setLIntegral_mono' (hAm.inter hDm) fun y hy => ENNReal.ofReal_le_ofReal (hρle y (subset_closure hy.2))
          _ = ENNReal.ofReal ρp * volume (A ∩ D) := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal ρp * volume A := by gcongr; exact inter_subset_left
          _ = _ := by rw [hAv, ← ENNReal.ofReal_mul hρp0.le]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h5 : (n : ℝ) * ν.real A ≤ n * (ρp * (e * rrand_56f d n) ^ d) := mul_le_mul_of_nonneg_left h4 hn0
      have h6 : 0 ≤ (n : ℝ) * (e * rrand_56f d n) ^ d := by positivity
      have h7 : e * (n * (e * rrand_56f d n) ^ d) ≤ ε * (n * (e * rrand_56f d n) ^ d) :=
        mul_le_mul_of_nonneg_right (by linarith) h6
      show (cellCnt_56f _ _ y : ℝ) ≤ (ρp + ε) * (n * (e * rrand_56f d n) ^ d)
      linarith
    · have huc := hDc.uniformContinuousOn_of_continuous hρc
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ₁, hδ₁, hδ₁u⟩ := huc (ε / 2) (by positivity)
      obtain ⟨δ₂, hδ₂, hδ₂K⟩ := hKc.exists_cthickening_subset_open isOpen_interior hKD
      have hlim : Tendsto (fun n => rrand_56f d n + 2 * Real.sqrt d * (e * rrand_56f d n)) atTop (𝓝 0) := by
        have := (rrand_lim_56f hd).add (((rrand_lim_56f hd).const_mul e).const_mul (2 * Real.sqrt d))
        simpa using this
      filter_upwards [h1 k, hrpos, hlim.eventually_lt_const (lt_min hδ₁ hδ₂)] with n hn hrn hsm z hz y hyz
      have hs : 0 < e * rrand_56f d n := mul_pos he0 hrn
      set A := {w : EuclideanSpace ℝ (Fin d) | cellPt_56f (e * rrand_56f d n) w = cellPt_56f (e * rrand_56f d n) y} with hA
      have hAv : volume A = ENNReal.ofReal ((e * rrand_56f d n) ^ d) := by
        rw [← cell_vol_56f hs y]; congr 1; ext z; exact eq_comm
      have hAm : MeasurableSet A := measurable_cellPt_56f _ (measurableSet_singleton _)
      have hAd : ∀ w ∈ A, dist w z < min δ₁ δ₂ := fun w hw => by
        have h3 := cell_dist_56f hs (show cellPt_56f (e * rrand_56f d n) w = cellPt_56f (e * rrand_56f d n) y from hw)
        calc dist w z ≤ dist w y + dist y z := dist_triangle _ _ _
          _ ≤ rrand_56f d n + 2 * Real.sqrt d * (e * rrand_56f d n) := by linarith
          _ < _ := hsm
      have hAD : A ⊆ D := fun w hw => interior_subset (hδ₂K (mem_cthickening_of_dist_le w z _ _ hz
        ((hAd w hw).le.trans (min_le_right _ _))))
      have hzD : z ∈ closure D := subset_closure (interior_subset (hKD hz))
      have hρA : ∀ w ∈ A, |ρ w - ρ z| ≤ ε / 2 := fun w hw => by
        have := hδ₁u w (subset_closure (hAD hw)) z hzD ((hAd w hw).trans_le (min_le_left _ _))
        rw [Real.dist_eq] at this; exact this.le
      have hAfin : volume A ≠ ⊤ := by rw [hAv]; exact ENNReal.ofReal_ne_top
      have hνA : ν.real A = ∫ w in A, ρ w := by
        rw [Measure.real, hνset A hAm, Set.inter_eq_left.2 hAD, integral_eq_lintegral_of_nonneg_ae]
        · filter_upwards [ae_restrict_mem hAm] with w hw
          exact hcρ.le.trans (hρ w (subset_closure (hAD hw)))
        · exact (hρc.mono (hAD.trans subset_closure)).aestronglyMeasurable hAm
      have hρi : IntegrableOn ρ A := (hρc.integrableOn_compact hDc).mono_set (hAD.trans subset_closure)
      have hvA : volume.real A = (e * rrand_56f d n) ^ d := by
        rw [Measure.real, hAv, ENNReal.toReal_ofReal (by positivity)]
      have h4 : |ν.real A - ρ z * (e * rrand_56f d n) ^ d| ≤ ε / 2 * (e * rrand_56f d n) ^ d := by
        have h5 : ν.real A - ρ z * (e * rrand_56f d n) ^ d = ∫ w in A, (ρ w - ρ z) := by
          rw [integral_sub hρi (integrableOn_const hAfin), setIntegral_const, hvA, hνA, smul_eq_mul]; ring
        rw [h5, ← hvA, ← Real.norm_eq_abs]
        exact norm_setIntegral_le_of_norm_le_const hAfin.lt_top fun w hw => by rw [Real.norm_eq_abs]; exact hρA w hw
      have h6 := hn y
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h7 : |(n : ℝ) * ν.real A - n * ρ z * (e * rrand_56f d n) ^ d| ≤ ε / 2 * (n * (e * rrand_56f d n) ^ d) := by
        rw [show (n : ℝ) * ν.real A - n * ρ z * (e * rrand_56f d n) ^ d =
          n * (ν.real A - ρ z * (e * rrand_56f d n) ^ d) by ring, abs_mul, abs_of_nonneg hn0]
        calc _ ≤ (n : ℝ) * (ε / 2 * (e * rrand_56f d n) ^ d) := mul_le_mul_of_nonneg_left h4 hn0
          _ = _ := by ring
      have h8 : 0 ≤ (n : ℝ) * (e * rrand_56f d n) ^ d := by positivity
      have h9 : e * (n * (e * rrand_56f d n) ^ d) ≤ ε / 2 * (n * (e * rrand_56f d n) ^ d) :=
        mul_le_mul_of_nonneg_right hk.le h8
      show |(cellCnt_56f _ _ y : ℝ) - n * ρ z * (e * rrand_56f d n) ^ d| ≤ ε * (n * (e * rrand_56f d n) ^ d)
      have h10 := abs_sub_le (cellCnt_56f (fun j : Fin n => X n j ω) (e * rrand_56f d n) y : ℝ) (n * ν.real A)
        (n * ρ z * (e * rrand_56f d n) ^ d)
      linarith
  exact
    { mem := fun n j => h2 n j
      deg1 := hm1
      deg2 := hm2
      deg3 := hm3
      rho_cont := hρc
      rho_pos := ⟨cρ, hcρ, hρ⟩
      rho_int := hρ1
      r_pos := hrpos
      r_lim := rrand_lim_56f hd
      r_many := by
        have hlogt : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        refine ((tendsto_pow_atTop (α := ℝ) (n := 2) two_ne_zero).comp hlogt).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact (rrand_pow_56f hd hn).symm
      r_rate := fun δ hδ => rrand_rate_56f hd hδ
      E1a := fun K hKc hKD ε hε => equi_E1a_56f hcell hK hrpos hcρ hρ hKc hKD hε
      E1b := fun K hKc hKD ε hε => equi_E1b_56f hcell hK hrpos hcρ hρ m hKc hKD hε
      E2 := equi_E2_56f hcell hrpos hρp0.le }

end Random

end MLEJets.DensityR56f
