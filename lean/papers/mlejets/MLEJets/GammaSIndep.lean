import MLEJets.GammaSDom

/-!
# `thm:gammaS`(b): linear independence of `1, σ, Λ₀`

Paper: `supp/part3.tex`, proof of Theorem `thm:gammaS`(b), step *Nondegeneracy*: near `w = 0`,
`σ(w) ≈ |w|^{-2}` and `Λ₀(w) ≈ -2log|w|`, the terms `q ≠ 0` being bounded; if `c₁ + c₂σ + c₃Λ₀ = 0` a.e., letting
`w → 0` gives successively `c₂ = 0`, `c₃ = 0`, `c₁ = 0`.

* `gLim_tail_bounds`: uniform bounds on the `q ≠ 0` tails of `∑ρ_q^{-β₀}` and `∑ρ_q^{-β₀}(-log ρ_q)`;
* `gLim_near_zero`: for `ρ_0(w) ≤ e^{-1}` and `ρ_0(w)^{-β₀} ≥ B`: `2ρ_0 gLim_1 ≤ -β₀` (i.e. `σ ≥ 1/(2ρ_0)`) and
  `(L-1)/2 ≤ Λ₀ ≤ L`, `L = -log ρ_0`;
* `exists_good_near_zero`: an a.e. property on the cell holds at points `w ≠ 0` arbitrarily close to `0`;
* `gLim_indep`: **`1, gLim_1 = -β₀σ, gLim_2 = Λ₀` are linearly independent a.e. on `[-π,π]^d`** (any `d ≥ 1`,
  `2β₀ > d`): the input `indep` of `GammaSInputs`, for every `S`.
-/

namespace MLEJets.Partials19b

open Real Filter Topology MeasureTheory Matrix Metric
open GaussianLean GaussianLean.Skeleton

variable {d : ℕ}

/-- **Uniform tail bounds**: `∑_q ρ_q^{-β₀} ≤ ρ_0^{-β₀} + B` and `∑_q ρ_q^{-β₀}(-log ρ_q) ≥ ρ_0^{-β₀}(-log ρ_0) - B`
on `[-π,π]^d∖{0}`, `B` depending on `d, β₀` only. -/
lemma gLim_tail_bounds {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) :
    ∃ B, 0 ≤ B ∧ ∀ w : Fin d → ℝ, ‖w‖ ≤ π → w ≠ 0 →
      ∑' q, rhoE w q ^ (-β₀) ≤ rhoE w 0 ^ (-β₀) + B ∧
      rhoE w 0 ^ (-β₀) * (-Real.log (rhoE w 0)) - B ≤ ∑' q, rhoE w q ^ (-β₀) * (-Real.log (rhoE w q)) := by
  have hβ0 : 0 < β₀ := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  set ε := (2 * β₀ - d) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set s := 2 * (β₀ - ε) with hs_def
  have hs : (d : ℝ) < s := by simp only [s, ε]; linarith
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hS := summable_norm_intVec_rpow (d := d) hs
  set T := ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s)
  have hT : 0 ≤ T := tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _
  set C := π ^ (-s) * (1 + 1 / ε)
  have hC : 0 ≤ C := by have := pi_pos; positivity
  have hz : ‖intVec (0 : Fin d → ℤ)‖ ^ (-s) = 0 := by
    rw [intVec_zero, norm_zero, zero_rpow (by linarith : -s ≠ 0)]
  have hq : ∀ w : Fin d → ℝ, ‖w‖ ≤ π → ∀ q : Fin d → ℤ, q ≠ 0 →
      rhoE w q ^ (-β₀) ≤ C * ‖intVec q‖ ^ (-s) ∧
      rhoE w q ^ (-β₀) * Real.log (rhoE w q) ≤ C * ‖intVec q‖ ^ (-s) := by
    intro w hw q hq
    have h1 := rhoE_ge hw hq
    have hq1 := one_le_norm_intVec hq
    have hp1 : 1 ≤ (π * ‖intVec q‖) ^ 2 := one_le_pow₀ (by nlinarith [pi_gt_three])
    have hpq : 0 < (π * ‖intVec q‖) ^ 2 := by linarith
    set r := rhoE w q
    have hr1 : 1 ≤ r := le_trans hp1 h1
    have hr0 : 0 < r := by linarith
    have e2 : r ^ (-(β₀ - ε)) ≤ π ^ (-s) * ‖intVec q‖ ^ (-s) := by
      calc r ^ (-(β₀ - ε)) ≤ ((π * ‖intVec q‖) ^ 2) ^ (-(β₀ - ε)) :=
            rpow_le_rpow_of_nonpos hpq h1 (by linarith)
        _ = π ^ (-s) * ‖intVec q‖ ^ (-s) := by
            rw [← rpow_natCast, ← rpow_mul (by have := pi_pos; positivity),
              mul_rpow pi_pos.le (norm_nonneg _)]
            simp only [s]; push_cast; ring_nf
    have hA : r ^ (-β₀) ≤ r ^ (-(β₀ - ε)) := rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have hlog : Real.log r ≤ r ^ ε / ε := Real.log_le_rpow_div hr0.le hε0
    have hu0 : 0 ≤ r ^ (-β₀) := rpow_nonneg hr0.le _
    have e1 : r ^ (-β₀) * (r ^ ε / ε) = r ^ (-(β₀ - ε)) / ε := by
      rw [mul_div_assoc', ← rpow_add hr0]; ring_nf
    have hB : r ^ (-β₀) * Real.log r ≤ r ^ (-(β₀ - ε)) / ε := by
      rw [← e1]; exact mul_le_mul_of_nonneg_left hlog hu0
    have hP : 0 ≤ π ^ (-s) * ‖intVec q‖ ^ (-s) := by have := pi_pos; positivity
    have eC : C * ‖intVec q‖ ^ (-s) = π ^ (-s) * ‖intVec q‖ ^ (-s) + π ^ (-s) * ‖intVec q‖ ^ (-s) / ε := by
      simp only [C]; ring
    have hPe : 0 ≤ π ^ (-s) * ‖intVec q‖ ^ (-s) / ε := div_nonneg hP hε0.le
    refine ⟨by rw [eC]; linarith, ?_⟩
    have := div_le_div_of_nonneg_right e2 hε0.le
    rw [eC]; linarith
  refine ⟨C * T, mul_nonneg hC hT, fun w hw hw0 => ?_⟩
  obtain ⟨s1, s2, -⟩ := matern_summable hβ hw hw0
  have hpos := rhoE_pos hw hw0
  have hsl : Summable fun q => rhoE w q ^ (-β₀) * (-Real.log (rhoE w q)) := by
    refine s2.of_norm_bounded fun q => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (rpow_nonneg (hpos q).le _)]
    have := Real.log_nonneg (by linarith [hpos q] : (1:ℝ) ≤ 1 + rhoE w q)
    have := rpow_nonneg (hpos q).le (-β₀)
    nlinarith [abs_nonneg (Real.log (rhoE w q))]
  have hsing : ∀ a : ℝ, Summable fun q : Fin d → ℤ => if q = 0 then a else 0 := fun a =>
    summable_of_ne_finset_zero (s := {0}) fun q hq => by simp at hq; simp [hq]
  have hsum1 : ∀ a : ℝ, ∑' q : Fin d → ℤ, (if q = 0 then a else 0) = a := fun a =>
    (tsum_eq_single 0 fun b hb => ite_eq_right_iff.2 fun h => absurd h hb).trans (ite_eq_left_iff.2 fun h => absurd rfl h)
  constructor
  · have hb1 : ∀ q, rhoE w q ^ (-β₀) ≤ C * ‖intVec q‖ ^ (-s) + if q = 0 then rhoE w 0 ^ (-β₀) else 0 := by
      intro q; by_cases h : q = 0
      · subst h; rw [hz]; simp
      · simp only [h, ite_false, add_zero]; exact (hq w hw q h).1
    have := s1.tsum_le_tsum hb1 ((hS.mul_left C).add (hsing _))
    rw [Summable.tsum_add (hS.mul_left C) (hsing _), tsum_mul_left, hsum1] at this
    linarith
  · have hb2 : ∀ q, -C * ‖intVec q‖ ^ (-s) + (if q = 0 then rhoE w 0 ^ (-β₀) * (-Real.log (rhoE w 0)) else 0)
        ≤ rhoE w q ^ (-β₀) * (-Real.log (rhoE w q)) := by
      intro q; by_cases h : q = 0
      · subst h; rw [hz]; simp
      · simp only [h, ite_false, add_zero]
        have := (hq w hw q h).2
        rw [mul_neg]; linarith
    have := ((hS.mul_left (-C)).add (hsing _)).tsum_le_tsum hb2 hsl
    rw [Summable.tsum_add (hS.mul_left (-C)) (hsing _), tsum_mul_left, hsum1] at this
    linarith

lemma gLim_one_eq (β₀ : ℝ) (w : Fin d → ℝ) :
    gLim β₀ w 1 = -β₀ * (∑' q, rhoE w q ^ (-β₀ - 1)) / ∑' q, rhoE w q ^ (-β₀) := by
  simp [gLim]

lemma gLim_two_eq (β₀ : ℝ) (w : Fin d → ℝ) :
    gLim β₀ w 2 = (∑' q, rhoE w q ^ (-β₀) * (-Real.log (rhoE w q))) / ∑' q, rhoE w q ^ (-β₀) := by
  simp [gLim]

/-- **Behaviour near `w = 0`**: once `ρ_0 ≤ e^{-1}` and `ρ_0^{-β₀} ≥ B`, `2ρ_0 gLim_1 ≤ -β₀` (`σ ≥ 1/(2ρ_0)`) and
`(L-1)/2 ≤ Λ₀ ≤ L` with `L = -log ρ_0 ≥ 1`. -/
lemma gLim_near_zero {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) :
    ∃ B, 0 ≤ B ∧ ∀ w : Fin d → ℝ, ‖w‖ ≤ π → w ≠ 0 → rhoE w 0 ≤ Real.exp (-1) → B ≤ rhoE w 0 ^ (-β₀) →
      2 * rhoE w 0 * gLim β₀ w 1 ≤ -β₀ ∧
      (-Real.log (rhoE w 0) - 1) / 2 ≤ gLim β₀ w 2 ∧ gLim β₀ w 2 ≤ -Real.log (rhoE w 0) := by
  have hβ0 : 0 < β₀ := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  obtain ⟨B, hB, hT⟩ := gLim_tail_bounds hβ
  refine ⟨B, hB, fun w hw hw0 hρe hBρ => ?_⟩
  obtain ⟨hS1, hN1⟩ := hT w hw hw0
  obtain ⟨s1, s2, s3⟩ := matern_summable hβ hw hw0
  have hpos := rhoE_pos hw hw0
  set ρ := rhoE w 0 with hρdef
  have hρ := hpos 0
  set u := ρ ^ (-β₀) with hu
  have hu0 : 0 < u := rpow_pos_of_pos hρ _
  set S := ∑' q, rhoE w q ^ (-β₀) with hSdef
  have hSu : u ≤ S := s1.le_tsum 0 fun q _ => rpow_nonneg (hpos q).le _
  have hS2 : S ≤ 2 * u := by linarith
  have hS0 : 0 < S := by linarith
  set L := -Real.log ρ with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_le_log hρ hρe
    rw [Real.log_exp] at this; simp only [L]; linarith
  have hsl : Summable fun q => rhoE w q ^ (-β₀) * (-Real.log (rhoE w q)) := by
    refine s2.of_norm_bounded fun q => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (rpow_nonneg (hpos q).le _)]
    have := Real.log_nonneg (by linarith [hpos q] : (1:ℝ) ≤ 1 + rhoE w q)
    have := rpow_nonneg (hpos q).le (-β₀)
    nlinarith [abs_nonneg (Real.log (rhoE w q))]
  refine ⟨?_, ?_, ?_⟩
  · -- `σ ≥ 1/(2ρ)`
    set X := ∑' q, rhoE w q ^ (-β₀ - 1)
    have hX : ρ ^ (-β₀ - 1) ≤ X := s3.le_tsum 0 fun q _ => rpow_nonneg (hpos q).le _
    have e : ρ ^ (-β₀ - 1) = u / ρ := rpow_sub_one hρ.ne' _
    rw [gLim_one_eq, ← hSdef]
    have hXu : u ≤ ρ * X := by
      have := mul_le_mul_of_nonneg_left hX hρ.le
      rwa [e, mul_div_cancel₀ _ hρ.ne'] at this
    rw [mul_div_assoc', div_le_iff₀ hS0]
    nlinarith
  · rw [gLim_two_eq, ← hSdef, le_div_iff₀ hS0]
    have : u * L - B ≥ u * (L - 1) := by nlinarith
    nlinarith
  · rw [gLim_two_eq, ← hSdef]
    refine tsum_avg_le (fun q => rpow_nonneg (hpos q).le _) s1 hsl hS0 fun q => ?_
    exact neg_le_neg (Real.log_le_log hρ (rhoE_zero_le hw q))

lemma ball_subset_cell {r : ℝ} (hr : r ≤ π) : ball (0 : Fin d → ℝ) r ⊆ cell d := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  refine ⟨fun i => ?_, fun i => ?_⟩ <;>
  · have h1 := (norm_le_pi_norm w i).trans hw.le
    rw [Real.norm_eq_abs] at h1
    have := abs_le.1 (h1.trans hr)
    simp only; linarith [this.1, this.2]

/-- An a.e. property on the cell holds at points `w ≠ 0` of the cell arbitrarily close to `0`. -/
lemma exists_good_near_zero (hd : 0 < d) {P : (Fin d → ℝ) → Prop} (h : ∀ᵐ w ∂μc d, P w) {r : ℝ} (hr : 0 < r) :
    ∃ w, P w ∧ ‖w‖ ≤ π ∧ w ≠ 0 ∧ ‖w‖ < r := by
  have hall : ∀ᵐ w ∂μc d, P w ∧ ‖w‖ ≤ π ∧ w ≠ 0 := by
    filter_upwards [h, ae_cell_ne_zero hd] with w h1 h2 using ⟨h1, h2.2⟩
  by_contra hne
  push Not at hne
  set r' := min r π
  have hr' : 0 < r' := lt_min hr pi_pos
  have hsub : ball (0 : Fin d → ℝ) r' ⊆ {w | ¬ (P w ∧ ‖w‖ ≤ π ∧ w ≠ 0)} := by
    intro w hw ⟨h1, h2, h3⟩
    rw [mem_ball_zero_iff] at hw
    exact absurd (lt_of_lt_of_le hw (min_le_left _ _)) (not_lt.2 (hne w h1 h2 h3))
  have h0 : μc d (ball 0 r') = 0 := measure_mono_null hsub (ae_iff.1 hall)
  rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.2 (ball_subset_cell (min_le_right _ _))] at h0
  exact (measure_ball_pos volume (0 : Fin d → ℝ) hr').ne' h0

lemma rhoE_zero_le_norm_sq (w : Fin d → ℝ) : rhoE w 0 ≤ d * ‖w‖ ^ 2 := by
  rw [rhoE_zero_eq]
  calc ∑ i, w i ^ 2 ≤ ∑ _i : Fin d, ‖w‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm w i) 2
    _ = d * ‖w‖ ^ 2 := by simp

/-- **Nondegeneracy in `thm:gammaS`(b)**: `1, -β₀σ, Λ₀` are linearly independent a.e. on `[-π,π]^d`
(`d ≥ 1`, `2β₀ > d`). -/
theorem gLim_indep (hd : 0 < d) {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (c : Fin 3 → ℝ)
    (h : ∀ᵐ w ∂μc d, ∑ i, c i * gLim β₀ w i = 0) : c = 0 := by
  have hβ0 : 0 < β₀ := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have hex : ∀ n : ℕ, ∃ w, (∑ i, c i * gLim β₀ w i = 0) ∧ ‖w‖ ≤ π ∧ w ≠ 0 ∧ ‖w‖ < 1 / ((n : ℝ) + 1) :=
    fun n => exists_good_near_zero hd h (by positivity)
  choose w hwP hwπ hw0 hwn using hex
  set ρ := fun n => rhoE (w n) 0 with hρdef
  have hρpos : ∀ n, 0 < ρ n := fun n => rhoE_pos (hwπ n) (hw0 n) 0
  have hρ0 : Tendsto ρ atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ => (d : ℝ) * (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (d : ℝ)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => (hρpos n).le) fun n => ?_
    refine (rhoE_zero_le_norm_sq (w n)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hwn n).le 2) (Nat.cast_nonneg _)
  have hρw : Tendsto ρ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hρ0, Eventually.of_forall hρpos⟩
  obtain ⟨B, -, hNZ⟩ := gLim_near_zero hβ (d := d)
  have ev1 : ∀ᶠ n in atTop, ρ n < Real.exp (-1) := (tendsto_order.1 hρ0).2 _ (exp_pos _)
  have ev2 : ∀ᶠ n in atTop, B ≤ ρ n ^ (-β₀) :=
    ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hβ0)).comp hρw).eventually_ge_atTop B
  have hreg : ∀ᶠ n in atTop, 2 * ρ n * gLim β₀ (w n) 1 ≤ -β₀ ∧
      (-Real.log (ρ n) - 1) / 2 ≤ gLim β₀ (w n) 2 ∧ gLim β₀ (w n) 2 ≤ -Real.log (ρ n) ∧
      1 ≤ -Real.log (ρ n) := by
    filter_upwards [ev1, ev2] with n h1 h2
    refine ⟨(hNZ (w n) (hwπ n) (hw0 n) h1.le h2).1, (hNZ (w n) (hwπ n) (hw0 n) h1.le h2).2.1,
      (hNZ (w n) (hwπ n) (hw0 n) h1.le h2).2.2, ?_⟩
    have := Real.log_le_log (hρpos n) h1.le; rw [Real.log_exp] at this; linarith
  have heq : ∀ n, c 0 + c 1 * gLim β₀ (w n) 1 + c 2 * gLim β₀ (w n) 2 = 0 := fun n => by
    have := hwP n
    rw [Fin.sum_univ_three] at this
    simpa [gLim] using this
  -- `c 1 = 0`
  have hc1 : c 1 = 0 := by
    have hbd : ∀ᶠ n in atTop, |c 1| * β₀ ≤ 2 * ρ n * |c 0| + 2 * |c 2| * (-(ρ n * Real.log (ρ n))) := by
      filter_upwards [hreg] with n ⟨h1, h2, h3, hL1⟩
      have hg2 : 0 ≤ gLim β₀ (w n) 2 := by linarith
      have hρn := hρpos n
      -- `|c₁| β₀ ≤ |c₁| (-2ρ g₁) = 2ρ |c₁ g₁| = 2ρ |c₀ + c₂ g₂|`
      have e1 : |c 1| * β₀ ≤ 2 * ρ n * |c 1 * gLim β₀ (w n) 1| := by
        rw [abs_mul]
        have : β₀ ≤ 2 * ρ n * |gLim β₀ (w n) 1| := by
          have := neg_le_abs (gLim β₀ (w n) 1); nlinarith
        nlinarith [abs_nonneg (c 1)]
      have e2 : |c 1 * gLim β₀ (w n) 1| ≤ |c 0| + |c 2| * (-Real.log (ρ n)) := by
        rw [show c 1 * gLim β₀ (w n) 1 = -(c 0 + c 2 * gLim β₀ (w n) 2) by linarith [heq n], abs_neg]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_nonneg hg2]
        exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left e2 (by linarith : 0 ≤ 2 * ρ n)
      nlinarith
    have hlim : Tendsto (fun n => 2 * ρ n * |c 0| + 2 * |c 2| * (-(ρ n * Real.log (ρ n)))) atTop (𝓝 0) := by
      have hml : Tendsto (fun n => ρ n * Real.log (ρ n)) atTop (𝓝 0) := by
        have := (Real.continuous_mul_log.tendsto 0).comp hρ0
        rw [zero_mul] at this; exact this
      have := ((hρ0.const_mul 2).mul_const |c 0|).add ((hml.neg).const_mul (2 * |c 2|))
      simpa using this
    have := ge_of_tendsto hlim hbd
    have : |c 1| = 0 := by nlinarith [abs_nonneg (c 1)]
    exact abs_eq_zero.1 this
  -- `c 2 = 0`
  have hL : Tendsto (fun n => -Real.log (ρ n)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hρw)
  have hc2 : c 2 = 0 := by
    by_contra hne
    have hc2p : 0 < |c 2| := abs_pos.2 hne
    have hT : Tendsto (fun n => |c 2| * ((-Real.log (ρ n) - 1) / 2)) atTop atTop := by
      refine Tendsto.const_mul_atTop hc2p ?_
      exact (tendsto_atTop_add_const_right _ (-1) hL).atTop_div_const (by norm_num)
    obtain ⟨n, hn1, hn2⟩ := ((hT.eventually_gt_atTop |c 0|).and hreg).exists
    obtain ⟨-, h2, -, hL1⟩ := hn2
    have e : c 2 * gLim β₀ (w n) 2 = -c 0 := by have := heq n; rw [hc1] at this; linarith
    have hg : 0 ≤ gLim β₀ (w n) 2 := le_trans (by linarith) h2
    have : |c 2| * gLim β₀ (w n) 2 = |c 0| := by
      rw [← abs_of_nonneg hg, ← abs_mul, e, abs_neg]
    have : |c 2| * ((-Real.log (ρ n) - 1) / 2) ≤ |c 2| * gLim β₀ (w n) 2 :=
      mul_le_mul_of_nonneg_left h2 hc2p.le
    linarith
  have hc0 : c 0 = 0 := by have := heq 0; rw [hc1, hc2] at this; linarith
  ext i
  fin_cases i <;> simp [hc0, hc1, hc2]

end MLEJets.Partials19b
