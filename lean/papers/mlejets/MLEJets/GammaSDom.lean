import MLEJets.Partials19b
import GaussianLean.Elementary.TsumAverage

/-!
# `thm:gammaS`(b): measurability and domination of the rescaled symbols

Paper: `supp/part3.tex`, proof of Theorem `thm:gammaS`(b), step *Domination*:
`|s_β(w/h)| ≤ C(1+|log|w||)` and `h^{-2}|s_a(w/h)| ≤ C|w|^{-2}` on `[-π,π]^d`.

* `rhoE_zero_le`: on the cell, `ρ_0(w) = |w|² ≤ ρ_q(w)` for every `q`;
* `gSymb_summable`: the three series of `gSymb` converge for `w ∈ [-π,π]^d∖{0}` (any `h`, `a₀ ≥ 0`);
* `abs_gSymb_one_le`: `h^{-2}|s_a(w/h)| ≤ β₀/ρ_0(w) ≤ β₀‖w‖^{-2}` (all `h`);
* `abs_gSymb_two_le`: `|s_β(w/h)| ≤ K + |log ρ_0(w)|` for `0 < h ≤ 1`, `K` depending on `d, a₀, β₀` only;
* `gSymb_aestronglyMeasurable`: measurability (library `aestronglyMeasurable_tsum`);
* `gammaSInputs_of_scale_indep`: the fields `meas` and `dom` of `GammaSInputs` are discharged; only the change of
  variables `scale` (the definition of `J_h` as a rescaled integral) and the nondegeneracy `indep` remain, for
  `S = univ` when `d ≥ 5` and for `S ⊆ {τᶜ, β}` when `d ≥ 2`;
* `gammaS_b_d5_of_scale_indep`, `gammaS_b_d4_of_scale_indep`: `thm:gammaS`(b) with these inputs only.
-/

namespace MLEJets.Partials19b

open Real Filter Topology MeasureTheory Matrix Metric
open GaussianLean GaussianLean.Skeleton

variable {d : ℕ}

lemma measurable_rhoE (q : Fin d → ℤ) : Measurable fun w : Fin d → ℝ => rhoE w q := by
  unfold rhoE; fun_prop

lemma rhoE_zero_eq (w : Fin d → ℝ) : rhoE w 0 = ∑ i, w i ^ 2 := by simp [rhoE]

lemma norm_sq_le_rhoE_zero (w : Fin d → ℝ) : ‖w‖ ^ 2 ≤ rhoE w 0 := by
  rw [rhoE_zero_eq]; exact sup_sq_le_sum_sq w

lemma rhoE_zero_le_const {w : Fin d → ℝ} (hw : ‖w‖ ≤ π) : rhoE w 0 ≤ d * π ^ 2 := by
  rw [rhoE_zero_eq]
  calc ∑ i, w i ^ 2 ≤ ∑ _i : Fin d, π ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : |w i| ≤ π := (norm_le_pi_norm w i).trans hw
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = d * π ^ 2 := by simp

/-- On the cell, the `q = 0` alias is the closest: `ρ_0 ≤ ρ_q`. -/
lemma rhoE_zero_le {w : Fin d → ℝ} (hw : ‖w‖ ≤ π) (q : Fin d → ℤ) : rhoE w 0 ≤ rhoE w q := by
  rw [rhoE_zero_eq]; unfold rhoE
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : |w i| ≤ π := (norm_le_pi_norm w i).trans hw
  rw [sq_le_sq]
  by_cases hq : q i = 0
  · simp [hq]
  have hq1 : (1 : ℝ) ≤ |(q i : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have h2 : |2 * π * (q i : ℝ)| = 2 * π * |(q i : ℝ)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
  have h3 := abs_add_le (w i + 2 * π * q i) (-w i)
  rw [abs_neg, show w i + 2 * π * q i + -w i = 2 * π * q i by ring, h2] at h3
  have := pi_pos
  nlinarith

/-- Summability facts for the series of `gSymb` at `w ∈ [-π,π]^d∖{0}`, any `h`. -/
lemma gSymb_summable {β₀ a₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) (h : ℝ) {w : Fin d → ℝ} (hw : ‖w‖ ≤ π)
    (hw0 : w ≠ 0) :
    (∀ q, 0 < a₀ * h ^ 2 + rhoE w q) ∧
    (Summable fun q => (a₀ * h ^ 2 + rhoE w q) ^ (-β₀)) ∧
    (Summable fun q => (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) * (a₀ * h ^ 2 + rhoE w q)⁻¹) ∧
    (Summable fun q => (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) * (-Real.log (a₀ * h ^ 2 + rhoE w q))) ∧
    0 < ∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) := by
  have hβ0 : 0 < β₀ := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  obtain ⟨s1, s2, s3⟩ := matern_summable hβ hw hw0
  have hρ := rhoE_pos hw hw0
  have ha2 : 0 ≤ a₀ * h ^ 2 := by positivity
  have hx : ∀ q, 0 < a₀ * h ^ 2 + rhoE w q := fun q => by linarith [hρ q]
  have hb : ∀ q, rhoE w q ≤ a₀ * h ^ 2 + rhoE w q := fun q => by linarith
  have hu : ∀ q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) ≤ rhoE w q ^ (-β₀) := fun q =>
    rpow_le_rpow_of_nonpos (hρ q) (hb q) (by linarith)
  have su : Summable fun q => (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) :=
    s1.of_nonneg_of_le (fun q => rpow_nonneg (hx q).le _) hu
  refine ⟨hx, su, ?_, ?_, ?_⟩
  · refine s3.of_nonneg_of_le (fun q => mul_nonneg (rpow_nonneg (hx q).le _) (inv_nonneg.2 (hx q).le))
      fun q => ?_
    rw [← rpow_neg_one, ← rpow_add (hx q), show -β₀ + -1 = -β₀ - 1 by ring]
    exact rpow_le_rpow_of_nonpos (hρ q) (hb q) (by linarith)
  · refine (s2.mul_left (2 + Real.log (1 + a₀ * h ^ 2))).of_norm_bounded fun q => ?_
    have hla := Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + a₀ * h ^ 2)
    have hlr := Real.log_nonneg (by linarith [hρ q] : (1:ℝ) ≤ 1 + rhoE w q)
    have hlog := abs_log_le_of_between (hρ q) ha2 (hb q) le_rfl
    have h0' : 0 ≤ rhoE w q ^ (-β₀) := rpow_nonneg (hρ q).le _
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (rpow_nonneg (hx q).le _)]
    calc (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) * |Real.log (a₀ * h ^ 2 + rhoE w q)|
        ≤ rhoE w q ^ (-β₀) * (|Real.log (rhoE w q)| + Real.log (1 + a₀ * h ^ 2) + Real.log (1 + rhoE w q)) :=
          mul_le_mul (hu q) hlog (abs_nonneg _) h0'
      _ ≤ (2 + Real.log (1 + a₀ * h ^ 2)) *
            ((|Real.log (rhoE w q)| + Real.log (1 + rhoE w q) + 1) * rhoE w q ^ (-β₀)) := by
          have := abs_nonneg (Real.log (rhoE w q))
          nlinarith [mul_nonneg h0' this, mul_nonneg h0' hlr, mul_nonneg h0' hla]
  · exact su.tsum_pos (fun q => rpow_nonneg (hx q).le _) 0 (rpow_pos_of_pos (hx 0) _)

/-- **`h^{-2}|s_a(w/h)| ≤ β₀/ρ_0(w)`** on `[-π,π]^d∖{0}`, every `h`. -/
lemma abs_gSymb_one_le {β₀ a₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) (h : ℝ) {w : Fin d → ℝ}
    (hw : ‖w‖ ≤ π) (hw0 : w ≠ 0) : |gSymb a₀ β₀ h w 1| ≤ β₀ * (rhoE w 0)⁻¹ := by
  have hβ0 : 0 < β₀ := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  obtain ⟨hx, su, sa, -, hpos⟩ := gSymb_summable hβ ha h hw hw0
  have hρ0 := rhoE_pos hw hw0 0
  have hup := tsum_avg_le (fun q => rpow_nonneg (hx q).le _) su sa hpos (B := (rhoE w 0)⁻¹) fun q =>
    inv_anti₀ hρ0 (by linarith [rhoE_zero_le hw q, (show 0 ≤ a₀ * h ^ 2 by positivity)])
  have hlo := le_tsum_avg (fun q => rpow_nonneg (hx q).le _) su sa hpos (A := 0) fun q => (inv_pos.2 (hx q)).le
  simp only [gSymb, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [mul_div_assoc, abs_mul, abs_neg, abs_of_pos hβ0, abs_of_nonneg hlo]
  exact mul_le_mul_of_nonneg_left hup hβ0.le

/-- **`|s_β(w/h)| ≤ K + |log ρ_0(w)|`** on `[-π,π]^d∖{0}` for `0 < h ≤ 1`, with `K` depending only on
`d, a₀, β₀`. -/
lemma abs_gSymb_two_le {β₀ a₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) :
    ∃ K, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ w : Fin d → ℝ, ‖w‖ ≤ π → w ≠ 0 →
      |gSymb a₀ β₀ h w 2| ≤ K + |Real.log (rhoE w 0)| := by
  have hβ0 : 0 < β₀ := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  set ε := (2 * β₀ - d) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set s := 2 * (β₀ - ε) with hs_def
  have hs : (d : ℝ) < s := by simp only [s, ε]; linarith
  have hS := summable_norm_intVec_rpow (d := d) hs
  set T := ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s)
  have hT : 0 ≤ T := tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _
  set A := a₀ + d * π ^ 2 + 1 with hA
  have hA0 : 0 < A := by have := pi_pos; positivity
  set c₀ := Real.log (A + 1)
  have hc₀ : 0 ≤ c₀ := Real.log_nonneg (by linarith)
  set K' := π ^ (-s) / ε
  have hK' : 0 ≤ K' := by have := pi_pos; positivity
  set m := A ^ (-β₀)
  have hm : 0 < m := rpow_pos_of_pos hA0 _
  have hKT : 0 ≤ K' * T / m := div_nonneg (mul_nonneg hK' hT) hm.le
  refine ⟨c₀ + K' * T / m, add_nonneg hc₀ hKT, fun h h0 h1 w hw hw0 => ?_⟩
  obtain ⟨hx, su, -, sl, hpos⟩ := gSymb_summable hβ ha h hw hw0
  have hρ := rhoE_pos hw hw0
  have hρ0 := hρ 0
  set x := fun q => a₀ * h ^ 2 + rhoE w q with hxdef
  have hah : a₀ * h ^ 2 ≤ a₀ := by
    have : h ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hx0A : x 0 ≤ A := by
    simp only [x, hA]; linarith [rhoE_zero_le_const hw]
  -- upper bound
  have hup := tsum_avg_le (fun q => rpow_nonneg (hx q).le _) su sl hpos (B := -Real.log (rhoE w 0)) fun q =>
    neg_le_neg (Real.log_le_log hρ0 (by linarith [rhoE_zero_le hw q, (show 0 ≤ a₀ * h ^ 2 by positivity)]))
  -- lower bound: pointwise `u_q(-log x_q) ≥ -c₀u_q - K'‖q‖^{-s}`
  have hpt : ∀ q, -c₀ * x q ^ (-β₀) - K' * ‖intVec q‖ ^ (-s) ≤ x q ^ (-β₀) * -Real.log (x q) := by
    intro q
    have hu0 : 0 ≤ x q ^ (-β₀) := rpow_nonneg (hx q).le _
    by_cases hq : q = 0
    · subst hq
      have hl : Real.log (x 0) ≤ c₀ := Real.log_le_log (hx 0) (by linarith)
      have : 0 ≤ K' * ‖intVec (0 : Fin d → ℤ)‖ ^ (-s) := by positivity
      nlinarith
    · have hρq := rhoE_ge hw hq
      have hq1 := one_le_norm_intVec hq
      have hp1 : 1 ≤ (π * ‖intVec q‖) ^ 2 := one_le_pow₀ (by nlinarith [pi_gt_three])
      have hxq : (π * ‖intVec q‖) ^ 2 ≤ x q := by
        simp only [x]; linarith [(show 0 ≤ a₀ * h ^ 2 by positivity)]
      have hxpos : 0 < x q := hx q
      have hlog : Real.log (x q) ≤ x q ^ ε / ε := Real.log_le_rpow_div hxpos.le hε0
      have hl0 : 0 ≤ Real.log (x q) := Real.log_nonneg (by linarith)
      have e1 : x q ^ (-β₀) * (x q ^ ε / ε) = x q ^ (-(β₀ - ε)) / ε := by
        rw [mul_div_assoc', ← rpow_add hxpos]; ring_nf
      have hpq : 0 < (π * ‖intVec q‖) ^ 2 := by linarith
      have e2 : x q ^ (-(β₀ - ε)) ≤ π ^ (-s) * ‖intVec q‖ ^ (-s) := by
        calc x q ^ (-(β₀ - ε)) ≤ ((π * ‖intVec q‖) ^ 2) ^ (-(β₀ - ε)) :=
              rpow_le_rpow_of_nonpos hpq hxq (by linarith)
          _ = π ^ (-s) * ‖intVec q‖ ^ (-s) := by
              rw [← rpow_natCast, ← rpow_mul (by have := pi_pos; positivity),
                mul_rpow pi_pos.le (norm_nonneg _)]
              simp only [s]; push_cast; ring_nf
      have : x q ^ (-β₀) * Real.log (x q) ≤ K' * ‖intVec q‖ ^ (-s) := by
        calc x q ^ (-β₀) * Real.log (x q) ≤ x q ^ (-β₀) * (x q ^ ε / ε) := mul_le_mul_of_nonneg_left hlog hu0
          _ = x q ^ (-(β₀ - ε)) / ε := e1
          _ ≤ π ^ (-s) * ‖intVec q‖ ^ (-s) / ε := div_le_div_of_nonneg_right e2 hε0.le
          _ = K' * ‖intVec q‖ ^ (-s) := by simp only [K']; ring
      nlinarith [mul_nonneg hc₀ hu0]
  have hsum : -c₀ * (∑' q, x q ^ (-β₀)) - K' * T ≤ ∑' q, x q ^ (-β₀) * -Real.log (x q) := by
    have := ((su.mul_left (-c₀)).sub (hS.mul_left K')).tsum_le_tsum hpt sl
    rwa [Summable.tsum_sub (su.mul_left (-c₀)) (hS.mul_left K'), tsum_mul_left, tsum_mul_left] at this
  have hu0 : m ≤ ∑' q, x q ^ (-β₀) :=
    le_trans (rpow_le_rpow_of_nonpos (hx 0) hx0A (by linarith))
      (su.le_tsum 0 fun q _ => rpow_nonneg (hx q).le _)
  have hlo : -(c₀ + K' * T / m) ≤ (∑' q, x q ^ (-β₀) * -Real.log (x q)) / ∑' q, x q ^ (-β₀) := by
    rw [le_div_iff₀ hpos]
    have h2 : K' * T / m * ∑' q, x q ^ (-β₀) ≥ K' * T := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left hu0 (mul_nonneg hK' hT)
    nlinarith
  simp only [gSymb, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  change |(∑' q, x q ^ (-β₀) * -Real.log (x q)) / ∑' q, x q ^ (-β₀)| ≤ _
  rw [abs_le]
  constructor
  · have := abs_nonneg (Real.log (rhoE w 0)); linarith
  · have := neg_le_abs (Real.log (rhoE w 0)); linarith [hup, hc₀, hKT]


/-- `|log ρ_0(w)| ≤ log(dπ²+1) + 4‖w‖^{-1/2}` on `[-π,π]^d∖{0}`. -/
lemma abs_log_rhoE_zero_le {w : Fin d → ℝ} (hw : ‖w‖ ≤ π) (hw0 : w ≠ 0) :
    |Real.log (rhoE w 0)| ≤ Real.log (d * π ^ 2 + 1) + 4 * ‖w‖ ^ (-(1 / 2 : ℝ)) := by
  have hρ0 := rhoE_pos hw hw0 0
  have hup := rhoE_zero_le_const hw
  have hlo := norm_sq_le_rhoE_zero w
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hL : 0 ≤ Real.log (d * π ^ 2 + 1) := Real.log_nonneg (by have := pi_pos; nlinarith [sq_nonneg π])
  have hr : 0 ≤ 4 * ‖w‖ ^ (-(1 / 2 : ℝ)) := by positivity
  by_cases h1 : 1 ≤ rhoE w 0
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have := Real.log_le_log hρ0 (by linarith : rhoE w 0 ≤ d * π ^ 2 + 1)
    linarith
  · push Not at h1
    rw [abs_of_neg (Real.log_neg hρ0 h1), ← Real.log_inv]
    have h4 := Real.log_le_rpow_div (inv_pos.2 hρ0).le (by norm_num : (0:ℝ) < 1 / 4)
    have e : (rhoE w 0)⁻¹ ^ (1 / 4 : ℝ) = rhoE w 0 ^ (-(1 / 4 : ℝ)) := by
      rw [Real.inv_rpow hρ0.le, Real.rpow_neg hρ0.le]
    have h5 : rhoE w 0 ^ (-(1 / 4 : ℝ)) ≤ ‖w‖ ^ (-(1 / 2 : ℝ)) := by
      calc rhoE w 0 ^ (-(1 / 4 : ℝ)) ≤ (‖w‖ ^ 2) ^ (-(1 / 4 : ℝ)) :=
            rpow_le_rpow_of_nonpos (by positivity) hlo (by norm_num)
        _ = ‖w‖ ^ (-(1 / 2 : ℝ)) := by
            rw [← rpow_natCast, ← rpow_mul hn.le]; norm_num
    rw [e] at h4
    have : (rhoE w 0 ^ (-(1 / 4 : ℝ))) / (1 / 4) = 4 * rhoE w 0 ^ (-(1 / 4 : ℝ)) := by ring
    linarith

/-- `β₀/ρ_0(w) ≤ β₀‖w‖^{-2}`. -/
lemma inv_rhoE_zero_le {β₀ : ℝ} (hβ0 : 0 ≤ β₀) {w : Fin d → ℝ} (hw0 : w ≠ 0) :
    β₀ * (rhoE w 0)⁻¹ ≤ β₀ * ‖w‖ ^ (-(2 : ℝ)) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  refine mul_le_mul_of_nonneg_left ?_ hβ0
  rw [Real.rpow_neg hn.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  exact inv_anti₀ (by positivity) (norm_sq_le_rhoE_zero w)

lemma cell_subset_ball (d : ℕ) : cell d ⊆ ball (0 : Fin d → ℝ) (π + 1) := fun w hw => by
  rw [mem_ball_zero_iff]; linarith [norm_le_pi_of_mem_cell hw]

lemma ae_cell_ne_zero (hd : 0 < d) : ∀ᵐ w ∂μc d, w ∈ cell d ∧ ‖w‖ ≤ π ∧ w ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h0 : ∀ᵐ w ∂μc d, w ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]; simp
  filter_upwards [h0, ae_restrict_mem (measurableSet_Icc : MeasurableSet (cell d))] with w hw0 hw
  exact ⟨hw, norm_le_pi_of_mem_cell hw, hw0⟩

instance (d : ℕ) : IsFiniteMeasure (μc d) := by
  refine isFiniteMeasure_restrict.2 ?_
  exact (isCompact_Icc.measure_lt_top).ne

/-- `‖w‖^{-s}` is integrable on the cell for `s < d`. -/
lemma integrable_norm_rpow_cell (hd : 0 < d) {s : ℝ} (hs : s < d) :
    Integrable (fun w : Fin d → ℝ => ‖w‖ ^ (-s)) (μc d) := by
  have hfr : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  have h := integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure (Fin d → ℝ)))
    (f := fun w : Fin d → ℝ => ‖w‖ ^ (-s)) (C := 1) (α := s) (r := π + 1) (by rw [hfr]; exact hd)
    (by rw [hfr]; exact hs)
    (Eventually.of_forall fun x => by
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  exact h.mono_set (cell_subset_ball d)

/-- **Measurability of the rescaled symbols** (`GammaSInputs.meas`). -/
lemma gSymb_aestronglyMeasurable (hd : 0 < d) {β₀ a₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) (h : ℝ)
    (i : Fin 3) : AEStronglyMeasurable (fun w => gSymb a₀ β₀ h w i) (μc d) := by
  have hae := ae_cell_ne_zero hd
  have hm : ∀ q : Fin d → ℤ, Measurable fun w : Fin d → ℝ => a₀ * h ^ 2 + rhoE w q := fun q =>
    measurable_const.add (measurable_rhoE q)
  have T1 : AEStronglyMeasurable (fun w => ∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀)) (μc d) :=
    aestronglyMeasurable_tsum (fun q => ((hm q).pow_const _).aestronglyMeasurable)
      (hae.mono fun w hw => (gSymb_summable hβ ha h hw.2.1 hw.2.2).2.1)
  have T2 : AEStronglyMeasurable
      (fun w => ∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) * (a₀ * h ^ 2 + rhoE w q)⁻¹) (μc d) :=
    aestronglyMeasurable_tsum (fun q => (((hm q).pow_const _).mul (measurable_inv.comp (hm q))).aestronglyMeasurable)
      (hae.mono fun w hw => (gSymb_summable hβ ha h hw.2.1 hw.2.2).2.2.1)
  have T3 : AEStronglyMeasurable
      (fun w => ∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) * (-Real.log (a₀ * h ^ 2 + rhoE w q))) (μc d) :=
    aestronglyMeasurable_tsum (fun q => (((hm q).pow_const _).mul (hm q).log.fun_neg).aestronglyMeasurable)
      (hae.mono fun w hw => (gSymb_summable hβ ha h hw.2.1 hw.2.2).2.2.2.1)
  fin_cases i
  · simp only [gSymb]; exact aestronglyMeasurable_const
  · simp only [gSymb, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((T2.aemeasurable.const_mul (-β₀)).div T1.aemeasurable).aestronglyMeasurable
  · simp only [gSymb, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact (T3.aemeasurable.div T1.aemeasurable).aestronglyMeasurable

/-- `(a + b + c)² ≤ 3(a² + b² + c²)`. -/
lemma sq_add3_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

lemma rpow_neg_half_sq (x : ℝ) (hx : 0 ≤ x) : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x ^ (-(1 : ℝ)) := by
  rw [← rpow_natCast, ← rpow_mul hx]; norm_num

lemma rpow_neg_two_sq (x : ℝ) (hx : 0 ≤ x) : (x ^ (-(2 : ℝ))) ^ 2 = x ^ (-(4 : ℝ)) := by
  rw [← rpow_natCast, ← rpow_mul hx]; norm_num

/-- The dominating function `D_t(w) = a + 4‖w‖^{-1/2} + t‖w‖^{-2}` has integrable square on the cell when
`t = 0` and `d ≥ 2`, or when `d ≥ 5`. -/
lemma integrable_domFun_sq {a t : ℝ} (hd : 2 ≤ d) (ht : t = 0 ∨ 5 ≤ d) :
    Integrable (fun w : Fin d → ℝ => (a + 4 * ‖w‖ ^ (-(1 / 2 : ℝ)) + t * ‖w‖ ^ (-(2 : ℝ))) ^ 2) (μc d) := by
  have hd0 : 0 < d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have i1 := integrable_norm_rpow_cell hd0 (s := 1) (by linarith)
  have i4 : Integrable (fun w : Fin d → ℝ => t ^ 2 * ‖w‖ ^ (-(4 : ℝ))) (μc d) := by
    rcases ht with rfl | h5
    · simp
    · exact (integrable_norm_rpow_cell hd0 (s := 4) (by exact_mod_cast (show 4 < d by omega))).const_mul _
  have hmeas : Measurable fun w : Fin d → ℝ => (a + 4 * ‖w‖ ^ (-(1 / 2 : ℝ)) + t * ‖w‖ ^ (-(2 : ℝ))) ^ 2 := by
    fun_prop
  refine Integrable.mono' (((integrable_const (a ^ 2)).add ((i1.const_mul 16).add i4)).const_mul 3)
    hmeas.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have := sq_add3_le a (4 * ‖w‖ ^ (-(1 / 2 : ℝ))) (t * ‖w‖ ^ (-(2 : ℝ)))
  rw [mul_pow, mul_pow, rpow_neg_half_sq _ (norm_nonneg _), rpow_neg_two_sq _ (norm_nonneg _)] at this
  simp only [Pi.add_apply]
  linarith

/-- **`GammaSInputs` from the change of variables and the nondegeneracy alone**: the measurability and the
domination (`|s_β(w/h)| ≤ C(1+|log|w||)`, `h^{-2}|s_a(w/h)| ≤ C|w|^{-2}`) are proved, for `S = univ` when `d ≥ 5`
and for `S ⊆ {τᶜ, β}` when `d ≥ 2`. -/
theorem gammaSInputs_of_scale_indep {a₀ β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) {hs : ℕ → ℝ}
    (hh : Tendsto hs atTop (𝓝[>] 0)) {J : ℕ → Matrix (Fin 3) (Fin 3) ℝ} {S : Set (Fin 3)}
    (hS : 5 ≤ d ∨ (2 ≤ d ∧ S ⊆ {0, 2}))
    (scale : ∃ k : ℕ → Fin 3 → ℝ, (∀ n a, 0 < k n a) ∧
      ∀ n a b, J n a b = k n a * k n b * ∫ w, gSymb a₀ β₀ (hs n) w a * gSymb a₀ β₀ (hs n) w b ∂μc d)
    (indep : ∀ c : Fin 3 → ℝ, (∀ i, i ∉ S → c i = 0) → (∀ᵐ w ∂μc d, ∑ i, c i * gLim β₀ w i = 0) → c = 0) :
    GammaSInputs d a₀ β₀ hs J S := by
  have hd2 : 2 ≤ d := by rcases hS with h | h <;> omega
  have hd0 : 0 < d := by omega
  have hβ0 : 0 < β₀ := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  obtain ⟨K, hK, hK2⟩ := abs_gSymb_two_le hβ ha (d := d)
  set t : ℝ := if 5 ≤ d then β₀ else 0
  have ht0 : 0 ≤ t := by simp only [t]; split_ifs <;> linarith
  have ht : t = 0 ∨ 5 ≤ d := by
    by_cases h5 : 5 ≤ d
    · exact Or.inr h5
    · exact Or.inl (by simp [t, h5])
  set L := Real.log (d * π ^ 2 + 1)
  have hL : 0 ≤ L := Real.log_nonneg (by have := pi_pos; nlinarith [sq_nonneg π])
  set a := 1 + K + L
  have hev : ∀ᶠ n in atTop, 0 < hs n ∧ hs n ≤ 1 := by
    have h1 : ∀ᶠ n in atTop, 0 < hs n := hh.eventually self_mem_nhdsWithin
    have h2 : ∀ᶠ n in atTop, hs n < 1 :=
      (tendsto_nhdsWithin_iff.1 hh).1.eventually (gt_mem_nhds one_pos)
    filter_upwards [h1, h2] with n a b using ⟨a, b.le⟩
  refine ⟨scale, fun i _ => Eventually.of_forall fun n => gSymb_aestronglyMeasurable hd0 hβ ha _ i,
    ⟨fun w => a + 4 * ‖w‖ ^ (-(1 / 2 : ℝ)) + t * ‖w‖ ^ (-(2 : ℝ)), integrable_domFun_sq hd2 ht, ?_⟩, indep⟩
  intro i hi
  filter_upwards [hev] with n hn
  obtain ⟨hn0, hn1⟩ := hn
  filter_upwards [ae_cell_ne_zero hd0] with w hw'
  obtain ⟨-, hw, hw0⟩ := hw'
  have p1 : 0 ≤ 4 * ‖w‖ ^ (-(1 / 2 : ℝ)) := by positivity
  have p2 : 0 ≤ t * ‖w‖ ^ (-(2 : ℝ)) := by positivity
  have hlog := abs_log_rhoE_zero_le hw hw0
  fin_cases i
  · simp only [gSymb, Fin.zero_eta, Matrix.cons_val_zero, abs_one]
    simp only [a]; linarith
  · have h5 : 5 ≤ d := by
      rcases hS with h | ⟨-, hsub⟩
      · exact h
      · exact absurd (hsub hi) (by simp)
    have htβ : t = β₀ := by simp [t, h5]
    have := (abs_gSymb_one_le hβ ha (hs n) hw hw0).trans (inv_rhoE_zero_le hβ0.le hw0)
    simp only [Fin.mk_one]
    rw [htβ] at p2 ⊢
    have p0 : 0 ≤ a := by simp only [a]; linarith
    linarith
  · have := hK2 (hs n) hn0 hn1 w hw hw0
    simp only [Fin.reduceFinMk]
    simp only [a]; linarith

/-- **`thm:gammaS`(b), `d ≥ 5`**, from the change of variables `scale` and the nondegeneracy `indep` only
(measurability and domination proved here). -/
theorem gammaS_b_d5_of_scale_indep {a₀ β₀ : ℝ} (hd : 5 ≤ d) (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀)
    {hs : ℕ → ℝ} (hh : Tendsto hs atTop (𝓝[>] 0)) {J : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (scale : ∃ k : ℕ → Fin 3 → ℝ, (∀ n a, 0 < k n a) ∧
      ∀ n a b, J n a b = k n a * k n b * ∫ w, gSymb a₀ β₀ (hs n) w a * gSymb a₀ β₀ (hs n) w b ∂μc d)
    (indep : ∀ c : Fin 3 → ℝ, (∀ᵐ w ∂μc d, ∑ i, c i * gLim β₀ w i = 0) → c = 0) :
    (∀ a b, Tendsto (fun n => normd (J n) a b) atTop (𝓝 (gramLim d β₀ a b))) ∧ (gramLim d β₀).PosDef :=
  gammaS_b_d5 (by omega) hβ ha hh
    (gammaSInputs_of_scale_indep hβ ha hh (Or.inl hd) scale fun c _ h => indep c h)

/-- **`thm:gammaS`(b), `d = 4`**, with `GammaSInputs` reduced to the change of variables `scale` and the
nondegeneracy of `(1, Λ₀)`; the other inputs (`GammaSDecouple`, `∫_{C_h}s_a² ∼ 2π²β₀²log(1/h)`) as in `gammaS_b_d4`. -/
theorem gammaS_b_d4_of_scale_indep {a₀ β₀ : ℝ} (hβ : (4 : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) {hs : ℕ → ℝ}
    (hh : Tendsto hs atTop (𝓝[>] 0)) {J : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (scale : ∃ k : ℕ → Fin 3 → ℝ, (∀ n a, 0 < k n a) ∧
      ∀ n a b, J n a b = k n a * k n b * ∫ w, gSymb a₀ β₀ (hs n) w a * gSymb a₀ β₀ (hs n) w b ∂μc 4)
    (indep : ∀ c : Fin 3 → ℝ, c 1 = 0 → (∀ᵐ w ∂μc 4, ∑ i, c i * gLim β₀ w i = 0) → c = 0)
    (Hdec : GammaSDecouple 4 hs J)
    {Dv : ℝ} (hDv : 0 < Dv) {Ia : ℕ → ℝ} (hJa : ∀ n, J n 1 1 = Dv / (2 * (2 * π) ^ 4) * Ia n)
    (hIa : Tendsto (fun n => Ia n / (2 * π ^ 2 * β₀ ^ 2 * Real.log (1 / hs n))) atTop (𝓝 1)) :
    (∀ a b, Tendsto (fun n => normd (J n) a b) atTop (𝓝 (gamma4 (rho0 4 β₀) a b))) ∧
    (gamma4 (rho0 4 β₀)).PosDef ∧ |rho0 4 β₀| < 1 ∧
    Tendsto (fun n => J n 1 1 / (Dv * β₀ ^ 2 * Real.log (1 / hs n) / (16 * π ^ 2))) atTop (𝓝 1) :=
  gammaS_b_d4 hβ ha hh
    (gammaSInputs_of_scale_indep (by exact_mod_cast hβ) ha hh (Or.inr ⟨le_refl _ |>.trans (by norm_num), le_rfl⟩)
      scale fun c hc h => indep c (hc 1 (by simp)) h) Hdec hDv hJa hIa

end MLEJets.Partials19b
