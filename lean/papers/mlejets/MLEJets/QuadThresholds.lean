import Mathlib

/-!
# Thresholds of `prop:quad` and the Matérn `d = 4` numerics (class 1)

Paper: `part1.tex`, Section `sec:quad` (definitions before Lemma `lem:quadleak`; Matérn paragraph after
Proposition `prop:quad`), and `main_part1.tex`, Corollary `cor:quad`.

* `sQ β d = min(2β - d, 2)`, `aIid β d = d/(2β + d/2)`,
  `aStrat β d = min{(d+2)/(2β+2+d/2), (d+s)/(2β+d/2)}`;
* `aIid_pos`, `aIid_lt_one`, `aStrat_pos`, `aStrat_lt_one`: both thresholds lie in `(0,1)` when `2β > d > 0`;
* the positivity of the exponents used in the proof of (a) (`iid_exponent_pos`, `strat_exponent₁_pos`, …) and their
  negativity above the thresholds, used in (d);
* Matérn in `d = 4` with `β = ν + d/2 = ν + 2`: `1/a_iid = (ν+3)/2` (`matern_inv_aIid`), `1/a_strat = (ν+4)/3` when
  `ν² + 3ν ≥ 1` and `(ν+3)/(ν+2)` otherwise (`matern_inv_aStrat`, `matern_inv_aStrat_small`), and the listed values for
  `ν = 1/2, 1, 3/2, 5/2` (`matern_values`).
-/

namespace MLEJets.Quad

/-- `s = min(2β - d, 2)`. -/
noncomputable def sQ (β d : ℝ) : ℝ := min (2 * β - d) 2

/-- `a_iid = d/(2β + d/2)`. -/
noncomputable def aIid (β d : ℝ) : ℝ := d / (2 * β + d / 2)

/-- `a_strat = min{(d+2)/(2β+2+d/2), (d+s)/(2β+d/2)}`. -/
noncomputable def aStrat (β d : ℝ) : ℝ :=
  min ((d + 2) / (2 * β + 2 + d / 2)) ((d + sQ β d) / (2 * β + d / 2))

variable {β d : ℝ}

lemma sQ_pos (hβ : d < 2 * β) : 0 < sQ β d := lt_min (by linarith) two_pos

lemma sQ_le_two : sQ β d ≤ 2 := min_le_right _ _

lemma sQ_le (β d : ℝ) : sQ β d ≤ 2 * β - d := min_le_left _ _

theorem aIid_pos (hd : 0 < d) (hβ : d < 2 * β) : 0 < aIid β d := by
  unfold aIid; apply div_pos hd; linarith

theorem aIid_lt_one (hd : 0 < d) (hβ : d < 2 * β) : aIid β d < 1 := by
  unfold aIid; rw [div_lt_one (by linarith)]; linarith

theorem aStrat_pos (hd : 0 < d) (hβ : d < 2 * β) : 0 < aStrat β d := by
  unfold aStrat
  have := sQ_pos hβ
  exact lt_min (div_pos (by linarith) (by linarith)) (div_pos (by linarith) (by linarith))

theorem aStrat_lt_one (hd : 0 < d) (hβ : d < 2 * β) : aStrat β d < 1 := by
  unfold aStrat
  refine lt_of_le_of_lt (min_le_right _ _) ?_
  rw [div_lt_one (by linarith)]
  linarith [sQ_le β d]

/-! ### Exponents of the proof of (a) -/

/-- Design (I): `d - a(2β + d/2) > 0` for `0 < a < a_iid`. -/
theorem iid_exponent_pos (hd : 0 < d) (hβ : d < 2 * β) {a : ℝ} (ha : a < aIid β d) :
    0 < d - a * (2 * β + d / 2) := by
  unfold aIid at ha
  rw [lt_div_iff₀ (by linarith)] at ha
  linarith

/-- Design (I), condition (ii): `d - 2aβ > 0`. -/
theorem iid_exponent_pos' (hd : 0 < d) (hβ : d < 2 * β) {a : ℝ} (ha0 : 0 < a) (ha : a < aIid β d) :
    0 < d - a * (2 * β) := by
  have := iid_exponent_pos hd hβ ha
  nlinarith

/-- Design (II): `d + 2 - a(2β + 2 + d/2) > 0` for `a < a_strat`. -/
theorem strat_exponent₁_pos (hd : 0 < d) (hβ : d < 2 * β) {a : ℝ} (ha : a < aStrat β d) :
    0 < d + 2 - a * (2 * β + 2 + d / 2) := by
  have h := lt_of_lt_of_le ha (min_le_left _ _)
  rw [lt_div_iff₀ (by linarith)] at h
  linarith

/-- Design (II): `d + s - a(2β + d/2) > 0` for `a < a_strat`. -/
theorem strat_exponent₂_pos (hd : 0 < d) (hβ : d < 2 * β) {a : ℝ} (ha : a < aStrat β d) :
    0 < d + sQ β d - a * (2 * β + d / 2) := by
  have h := lt_of_lt_of_le ha (min_le_right _ _)
  rw [lt_div_iff₀ (by linarith)] at h
  linarith

/-- Design (II), condition (ii): `d + 2 - a(2β + 2) > 0`. -/
theorem strat_exponent₁_pos' (hd : 0 < d) (hβ : d < 2 * β) {a : ℝ} (ha0 : 0 < a) (ha : a < aStrat β d) :
    0 < d + 2 - a * (2 * β + 2) := by
  have := strat_exponent₁_pos hd hβ ha
  nlinarith

/-- Design (II), condition (ii): `d + s - 2aβ > 0`. -/
theorem strat_exponent₂_pos' (hd : 0 < d) (hβ : d < 2 * β) {a : ℝ} (ha0 : 0 < a) (ha : a < aStrat β d) :
    0 < d + sQ β d - a * (2 * β) := by
  have := strat_exponent₂_pos hd hβ ha
  nlinarith

/-- (d), design (I): above the threshold, `a(2β + d/2) - d > 0`. -/
theorem iid_exponent_neg (hd : 0 < d) (hβ : d < 2 * β) {a : ℝ} (ha : aIid β d < a) :
    0 < a * (2 * β + d / 2) - d := by
  unfold aIid at ha
  rw [div_lt_iff₀ (by linarith)] at ha
  linarith

/-- (d), design (II), case `2β - d < 2`: then `d + s = 2β`, `a_strat = 2β/(2β+d/2)` or the first term, and above
`a_strat` one of the two exponents `a(2β+2+d/2) - (d+2)`, `a(2β+d/2) - 2β` is positive. -/
theorem strat_exponent_neg (hd : 0 < d) (hβ : d < 2 * β) {a : ℝ} (ha : aStrat β d < a) :
    0 < a * (2 * β + 2 + d / 2) - (d + 2) ∨ 0 < a * (2 * β + d / 2) - (d + sQ β d) := by
  unfold aStrat at ha
  rcases min_lt_iff.mp ha with h | h
  · left; rw [div_lt_iff₀ (by linarith)] at h; linarith
  · right; rw [div_lt_iff₀ (by linarith)] at h; linarith

/-- If `2β - d < 2` then `d + s = 2β`. -/
lemma d_add_sQ_of_lt (h : 2 * β - d < 2) : d + sQ β d = 2 * β := by
  unfold sQ; rw [min_eq_left h.le]; ring

/-- If `2β - d ≥ 2` then `a_strat = (d+2)/(2β+2+d/2)`. -/
lemma aStrat_of_ge (hd : 0 < d) (h : 2 ≤ 2 * β - d) :
    aStrat β d = (d + 2) / (2 * β + 2 + d / 2) := by
  unfold aStrat sQ
  rw [min_eq_right h, min_eq_left]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ### Matérn, `d = 4`, `β = ν + d/2` -/

/-- `1/a_iid = (ν+3)/2` for Matérn in `d = 4` (`β = ν + 2`). -/
theorem matern_inv_aIid (ν : ℝ) (hν : 0 < ν) : 1 / aIid (ν + 2) 4 = (ν + 3) / 2 := by
  unfold aIid; field_simp; ring

/-- `1/a_strat = (ν+4)/3` for Matérn in `d = 4` when `ν² + 3ν ≥ 1` (`ν ≥ (√13 - 3)/2 ≈ 0.303`). -/
theorem matern_inv_aStrat (ν : ℝ) (hν : 0 < ν) (h : 1 ≤ ν ^ 2 + 3 * ν) :
    1 / aStrat (ν + 2) 4 = (ν + 4) / 3 := by
  have hmin : aStrat (ν + 2) 4 = 6 / (2 * ν + 8) := by
    unfold aStrat sQ
    rw [min_eq_left]
    · ring_nf
    · rcases le_total (2 * (ν + 2) - 4) 2 with h2 | h2
      · rw [min_eq_left h2, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      · rw [min_eq_right h2, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  rw [hmin]; field_simp; ring

/-- `1/a_strat = (ν+3)/(ν+2)` for Matérn in `d = 4` when `ν² + 3ν < 1`. -/
theorem matern_inv_aStrat_small (ν : ℝ) (hν : 0 < ν) (h : ν ^ 2 + 3 * ν < 1) :
    1 / aStrat (ν + 2) 4 = (ν + 3) / (ν + 2) := by
  have hν1 : ν < 1 := by nlinarith
  have hmin : aStrat (ν + 2) 4 = (ν + 2) / (ν + 3) := by
    unfold aStrat sQ
    rw [min_eq_left (by linarith : 2 * (ν + 2) - 4 ≤ 2), min_eq_right]
    · field_simp; ring
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  rw [hmin]; field_simp

/-- `ν² + 3ν ≥ 1 ⟺ ν ≥ (√13 - 3)/2` for `ν ≥ 0`. -/
theorem matern_cutoff (ν : ℝ) (hν : 0 ≤ ν) : 1 ≤ ν ^ 2 + 3 * ν ↔ (Real.sqrt 13 - 3) / 2 ≤ ν := by
  have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- The listed values: for `ν = 1/2, 1, 3/2, 5/2`, `1/a_iid = 1.75, 2, 2.25, 2.75` and
`1/a_strat = 3/2, 5/3, 11/6, 13/6` (`= 1.5, 1.67, 1.83, 2.17`). -/
theorem matern_values :
    (1 / aIid (1 / 2 + 2) 4 = 7 / 4 ∧ 1 / aIid (1 + 2) 4 = 2 ∧ 1 / aIid (3 / 2 + 2) 4 = 9 / 4 ∧
      1 / aIid (5 / 2 + 2) 4 = 11 / 4) ∧
    (1 / aStrat (1 / 2 + 2) 4 = 3 / 2 ∧ 1 / aStrat (1 + 2) 4 = 5 / 3 ∧ 1 / aStrat (3 / 2 + 2) 4 = 11 / 6 ∧
      1 / aStrat (5 / 2 + 2) 4 = 13 / 6) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | (rw [matern_inv_aIid _ (by norm_num)]; norm_num)
    | (rw [matern_inv_aStrat _ (by norm_num) (by norm_num)]; norm_num)

/-- The boundary information constant in `d = 4`: with `|S³| = 2π²`, `κ₁ = |D| |S³|/(2·4·(2π)⁴) = |D|/(64π²)`, so the
maximum-likelihood variance of `α² = α_b² - θ₁/β` is `64π²/(|D| β² log n)`. -/
theorem matern_kappa1 (D : ℝ) :
    D * (2 * Real.pi ^ 2) / (2 * 4 * (2 * Real.pi) ^ 4) = D / (64 * Real.pi ^ 2) := by
  have := Real.pi_pos
  field_simp; ring

end MLEJets.Quad
