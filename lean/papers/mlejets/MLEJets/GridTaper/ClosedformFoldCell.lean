import MLEJets.GridTaper.ClosedformA2Whittle
import GaussianLean.Poisson.Euclidean

/-!
# Folding over aliases on the cell `C_h = [-π/h, π/h]^d`

For `ω ∈ C_h` and `q ∈ ℤ^d`, the alias `ω_q = ω + (2π/h)q` satisfies `|ω| ≤ |ω_q|` and `(π/h)|q|_∞ ≤ |ω_q|`
(coordinatewise). Hence, for `|g(x)| ≤ G(1+|x|)^{-s}`, `s > d`:

* **`fold_sub_le`**: the alias series converges and `|g_h(ω) − g(ω)| ≤ G (2h/π)^s Z_s`,
  `Z_s = ∑_q (1+|q|_∞)^{-s}`;
* **`fold_ge`**: `g ≥ 0` ⟹ `g_h(ω) ≥ g(ω)`;
* `h_pow_le_cell`: on `C_h`, `h ≤ 1`: `h^s ≤ (2√dπ)^s(1+|ω|)^{-s}` (hence `G (2h/π)^s Z_s = O((1+|ω|)^{-s})`).

General. No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean Metric Set GaussianLean.Poisson

namespace MLEJets.ClosedformA2W

variable {d : ℕ}

lemma alias_ofLp (ω : Freq d) (h : ℝ) (q : Fin d → ℤ) :
    WithLp.ofLp (ω + (2 * π / h) • zE q) = WithLp.ofLp ω + (2 * π / h) • zvec q := by
  simp [zE]

lemma coord_le_of_cell {h : ℝ} {ω : Freq d} (hω : ω ∈ whCell h) (i : Fin d) :
    |WithLp.ofLp ω i| ≤ π / h := by
  have := norm_le_pi_norm (WithLp.ofLp ω) i
  rw [Real.norm_eq_abs] at this
  exact this.trans hω

/-- Coordinatewise: `|ω_i| ≤ π/h` ⟹ `|ω_i| ≤ |ω_i + (2π/h)q_i|` and `(π/h)|q_i| ≤ |ω_i + (2π/h)q_i|`. -/
lemma coord_alias {h x : ℝ} (hh : 0 < h) (hx : |x| ≤ π / h) (k : ℤ) :
    |x| ≤ |x + 2 * π / h * k| ∧ π / h * |(k : ℝ)| ≤ |x + 2 * π / h * k| := by
  have hc : 0 < π / h := div_pos pi_pos hh
  have h2 : 2 * π / h = 2 * (π / h) := by ring
  rw [h2]
  set c := π / h
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have hm : 2 * c * k ≤ -2 * c := by nlinarith
    rw [abs_of_neg (by linarith [abs_le.1 hx] : x + 2 * c * k < 0), abs_of_neg (by linarith : (k : ℝ) < 0)]
    constructor
    · rw [abs_le] at hx; rw [abs_le]; constructor <;> nlinarith
    · nlinarith [abs_le.1 hx]
  · subst hk; simp
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_pos (by nlinarith [abs_le.1 hx] : 0 < x + 2 * c * k), abs_of_pos (by linarith : (0 : ℝ) < k)]
    constructor
    · rw [abs_le] at hx; rw [abs_le]; constructor <;> nlinarith
    · nlinarith [abs_le.1 hx]

/-- `|ω| ≤ |ω_q|` on the cell. -/
lemma norm_le_norm_alias {h : ℝ} (hh : 0 < h) {ω : Freq d} (hω : ω ∈ whCell h) (q : Fin d → ℤ) :
    ‖ω‖ ≤ ‖ω + (2 * π / h) • zE q‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have := (coord_alias hh (coord_le_of_cell hω i) (q i)).1
  have e : (ω + (2 * π / h) • zE q) i = ω i + 2 * π / h * (q i : ℝ) := by simp [zE, zvec]
  rw [e, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  exact sq_le_sq.2 this

/-- `(π/h)|q|_∞ ≤ |ω_q|` on the cell. -/
lemma norm_zvec_le_norm_alias {h : ℝ} (hh : 0 < h) {ω : Freq d} (hω : ω ∈ whCell h) (q : Fin d → ℤ) :
    π / h * ‖zvec q‖ ≤ ‖ω + (2 * π / h) • zE q‖ := by
  have hc : 0 < π / h := div_pos pi_pos hh
  refine le_trans ?_ (norm_le_norm_toLp (WithLp.ofLp (ω + (2 * π / h) • zE q)))
  rw [← le_div_iff₀' hc]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hc.le)).2 fun i => ?_
  rw [le_div_iff₀' hc]
  have := (coord_alias hh (coord_le_of_cell hω i) (q i)).2
  have hY : |(WithLp.ofLp (ω + (2 * π / h) • zE q)) i| ≤ ‖WithLp.ofLp (ω + (2 * π / h) • zE q)‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp (ω + (2 * π / h) • zE q)) i
  have e : (WithLp.ofLp (ω + (2 * π / h) • zE q)) i = WithLp.ofLp ω i + 2 * π / h * (q i : ℝ) := by
    simp [zE, zvec]
  rw [e] at hY
  simpa [zvec, Real.norm_eq_abs] using this.trans hY

/-- `Z_s = ∑_q (1+|q|_∞)^{-s}`. -/
noncomputable def zSum (s : ℝ) : ℝ := ∑' q : Fin d → ℤ, (1 + ‖zvec q‖) ^ (-s)

lemma summable_zvec {s : ℝ} (hs : (d : ℝ) < s) : Summable fun q : Fin d → ℤ => (1 + ‖zvec q‖) ^ (-s) :=
  summable_one_add_norm_zvec (ι := Fin d) (by simpa using hs)

/-- Tail term bound: `q ≠ 0` ⟹ `(1+|ω_q|)^{-s} ≤ (2h/π)^s (1+|q|)^{-s}`. -/
lemma tail_term_le {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s) {ω : Freq d} (hω : ω ∈ whCell h) {q : Fin d → ℤ}
    (hq : q ≠ 0) : (1 + ‖ω + (2 * π / h) • zE q‖) ^ (-s) ≤ (2 * h / π) ^ s * (1 + ‖zvec q‖) ^ (-s) := by
  have hc : 0 < π / h := div_pos pi_pos hh
  have hq1 : 1 ≤ ‖zvec q‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
    have : (1 : ℝ) ≤ |(q i : ℝ)| := by
      have : (1 : ℤ) ≤ |q i| := Int.one_le_abs hi
      exact_mod_cast this
    exact this.trans (by simpa [zvec, Real.norm_eq_abs] using norm_le_pi_norm (zvec q) i)
  have hlow : π / (2 * h) * (1 + ‖zvec q‖) ≤ 1 + ‖ω + (2 * π / h) • zE q‖ := by
    have := norm_zvec_le_norm_alias hh hω q
    have e : π / (2 * h) * (1 + ‖zvec q‖) ≤ π / h * ‖zvec q‖ := by
      rw [show π / (2 * h) = (π / h) / 2 by ring]; nlinarith
    linarith
  have hpos : 0 < π / (2 * h) * (1 + ‖zvec q‖) := by positivity
  calc (1 + ‖ω + (2 * π / h) • zE q‖) ^ (-s) ≤ (π / (2 * h) * (1 + ‖zvec q‖)) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hpos hlow (by linarith)
    _ = (2 * h / π) ^ s * (1 + ‖zvec q‖) ^ (-s) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ π / (2 * h)),
          ← Real.inv_rpow (by positivity), inv_div]

/-- **Folding on the cell**: summability and `|g_h(ω) − g(ω)| ≤ G(2h/π)^s Z_s`. -/
theorem fold_sub_le {h s G : ℝ} (hh : 0 < h) (hs : (d : ℝ) < s) {g : Freq d → ℝ}
    (hg : ∀ x, |g x| ≤ G * (1 + ‖x‖) ^ (-s)) {ω : Freq d} (hω : ω ∈ whCell h) :
    Summable (fun q : Fin d → ℤ => g (ω + (2 * π / h) • zE q)) ∧
      |foldE h g ω - g ω| ≤ G * (2 * h / π) ^ s * zSum (d := d) s := by
  have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg _) hs.le
  have hG : 0 ≤ G := by
    have := (abs_nonneg _).trans (hg 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by simp) _)
  set F : (Fin d → ℤ) → ℝ := fun q => g (ω + (2 * π / h) • zE q)
  set F' : (Fin d → ℤ) → ℝ := fun q => if q = 0 then 0 else F q
  have hZ := summable_zvec (d := d) hs
  have hbd : ∀ q, ‖F' q‖ ≤ G * (2 * h / π) ^ s * (1 + ‖zvec q‖) ^ (-s) := by
    intro q
    by_cases hq : q = 0
    · simp only [F', hq, ite_true, norm_zero]; positivity
    · simp only [F', hq, ite_false, Real.norm_eq_abs]
      calc |F q| ≤ G * (1 + ‖ω + (2 * π / h) • zE q‖) ^ (-s) := hg _
        _ ≤ G * ((2 * h / π) ^ s * (1 + ‖zvec q‖) ^ (-s)) :=
            mul_le_mul_of_nonneg_left (tail_term_le hh hs0 hω hq) hG
        _ = _ := by ring
  have hF' : Summable F' := Summable.of_norm_bounded (hZ.mul_left (G * (2 * h / π) ^ s)) hbd
  have hsplit : F = fun q => F' q + if q = 0 then F 0 else 0 := by
    funext q; by_cases hq : q = 0
    · subst hq; simp [F']
    · simp [F', hq]
  have hsing : Summable fun q : Fin d → ℤ => if q = 0 then F 0 else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun q hq => by simp at hq; simp [hq]
  have hFs : Summable F := by rw [hsplit]; exact hF'.add hsing
  refine ⟨hFs, ?_⟩
  have htsum : foldE h g ω = (∑' q, F' q) + F 0 := by
    have e : foldE h g ω = ∑' q, (F' q + if q = 0 then F 0 else 0) := by
      show ∑' q, F q = _
      exact tsum_congr fun q => congrFun hsplit q
    rw [e, Summable.tsum_add hF' hsing, tsum_ite_eq]
  have hz : zvec (0 : Fin d → ℤ) = 0 := by funext i; simp [zvec]
  have hF0 : F 0 = g ω := by simp [F, zE, hz]
  rw [htsum, hF0, add_sub_cancel_right, ← Real.norm_eq_abs]
  have := tsum_of_norm_bounded ((hZ.mul_left (G * (2 * h / π) ^ s)).hasSum) hbd
  rwa [tsum_mul_left] at this

/-- **Lower bound by the central term** for `g ≥ 0`. -/
theorem fold_ge {h s G : ℝ} (hh : 0 < h) (hs : (d : ℝ) < s) {g : Freq d → ℝ}
    (hg : ∀ x, |g x| ≤ G * (1 + ‖x‖) ^ (-s)) (hg0 : ∀ x, 0 ≤ g x) {ω : Freq d} (hω : ω ∈ whCell h) :
    g ω ≤ foldE h g ω := by
  have hS := (fold_sub_le hh hs hg hω).1
  have := hS.le_tsum 0 (fun q _ => hg0 _)
  have hz : zvec (0 : Fin d → ℤ) = 0 := by funext i; simp [zvec]
  simpa [foldE, zE, hz] using this

/-- On the cell, with `h ≤ 1`: `h^s ≤ (2√dπ)^s (1+|ω|)^{-s}` (`s ≥ 0`, `d ≥ 1`). -/
lemma h_pow_le_cell {h s : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hs : 0 ≤ s) (hd : 1 ≤ d) {ω : Freq d}
    (hω : ω ∈ whCell h) : h ^ s ≤ (2 * √d * π) ^ s * (1 + ‖ω‖) ^ (-s) := by
  have hn := whCell_subset_closedBall hω
  rw [mem_closedBall_zero_iff] at hn
  have hsd : 1 ≤ √(d : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hd
  have hK : 0 < 2 * √d * π := by positivity
  -- `h (1 + |ω|) ≤ h + √dπ ≤ 2√dπ`
  have hb : h * (1 + ‖ω‖) ≤ 2 * √d * π := by
    have : h * ‖ω‖ ≤ √d * π := by
      rw [le_div_iff₀ hh] at hn; linarith [mul_comm h ‖ω‖]
    nlinarith [pi_gt_three]
  have hpos : 0 < 1 + ‖ω‖ := by positivity
  rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hpos _),
    ← Real.mul_rpow hh.le hpos.le]
  exact Real.rpow_le_rpow (by positivity) hb hs

end MLEJets.ClosedformA2W
