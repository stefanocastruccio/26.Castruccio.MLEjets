import GaussianLean.Elementary.LogCosh

/-!
# Bounds on `ζ(x) = log cosh(x/2)` and on `φ(x) = min{ζ(log x), 1}`

Moved from `MLEJets.AffinityEigen` and `MLEJets.FarContrast` (general part):
* `cosh_half_ge`, `zeta_ge` (`ζ(x) ≥ x²/(8+x²)`), `min_zeta_ge_sq` (`min{ζ(x),1} ≥ (1/9) min{x²,1}`), `zeta_half_le_one`,
  `zeta_half_le`, `zeta_mono_abs` (`ζ` is monotone in `|x|`);
* `phiZeta x = min{ζ(log x), 1}`: nonnegative, at most `1`, antitone on `(0,1]` and monotone on `[1,∞)` (the hypotheses of
  the sub-pencil lemma `Eigenvalues/SubPencilSum.lean`).
-/

namespace GaussianLean

open Real

/-! ### Scalar facts about `ζ` -/

/-- `cosh(x/2) ≥ 1 + x²/8`. -/
lemma cosh_half_ge (x : ℝ) : 1 + x ^ 2 / 8 ≤ Real.cosh (x / 2) := by
  have h1 : Real.cosh (x / 2) = Real.cosh (2 * (|x| / 4)) := by
    rw [← Real.cosh_abs (x / 2), abs_div, abs_two]; ring_nf
  have h2 : |x| / 4 ≤ Real.sinh (|x| / 4) := Real.self_le_sinh_iff.mpr (by positivity)
  have h3 := Real.cosh_sq (|x| / 4)
  rw [h1, Real.cosh_two_mul, h3]
  have h4 : (|x| / 4) ^ 2 ≤ Real.sinh (|x| / 4) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h5 : (|x| / 4) ^ 2 = x ^ 2 / 16 := by rw [div_pow, sq_abs]; norm_num
  nlinarith

/-- `ζ(x) ≥ x²/(8 + x²)`. -/
lemma zeta_ge (x : ℝ) : x ^ 2 / (8 + x ^ 2) ≤ zeta x := by
  have hpos : 0 < 1 + x ^ 2 / 8 := by positivity
  have h1 : Real.log (1 + x ^ 2 / 8) ≤ zeta x := Real.log_le_log hpos (cosh_half_ge x)
  have h2 := Real.one_sub_inv_le_log_of_pos hpos
  have e : 1 - (1 + x ^ 2 / 8)⁻¹ = x ^ 2 / (8 + x ^ 2) := by field_simp; ring
  linarith

/-- `min{ζ(x), 1} ≥ c_ζ min{x², 1}` with `c_ζ = 1/9`. -/
lemma min_zeta_ge_sq (x : ℝ) : (1 / 9) * min (x ^ 2) 1 ≤ min (zeta x) 1 := by
  have h := zeta_ge x
  have hx2 := sq_nonneg x
  rcases le_total (x ^ 2) 1 with hle | hle
  · rw [min_eq_left hle]
    have : x ^ 2 / 9 ≤ x ^ 2 / (8 + x ^ 2) := div_le_div_of_nonneg_left hx2 (by positivity) (by linarith)
    exact le_min (by linarith) (by nlinarith)
  · rw [min_eq_right hle]
    have : 1 / 9 ≤ x ^ 2 / (8 + x ^ 2) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact le_min (by linarith) (by norm_num)

lemma zeta_half_le_one : zeta (1 / 2) ≤ 1 := by
  have := zeta_le_sq (1 / 2); linarith

/-- If `log μ ≤ -1/2` then `ζ(log μ) ≥ ζ(1/2)`. -/
lemma zeta_half_le (y : ℝ) (hy : y ≤ -1 / 2) : zeta (1 / 2) ≤ zeta y := by
  unfold zeta
  refine Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_cosh.mpr ?_)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 / 2), abs_div, abs_two, abs_of_neg (by linarith)]
  linarith

/-- `φ(x) = min{ζ(log x), 1}`. -/
noncomputable def phiZeta (x : ℝ) : ℝ := min (zeta (Real.log x)) 1

lemma phiZeta_nonneg (x : ℝ) : 0 ≤ phiZeta x := le_min (zeta_nonneg _) zero_le_one

lemma phiZeta_le_one (x : ℝ) : phiZeta x ≤ 1 := min_le_right _ _

lemma zeta_mono_abs {a b : ℝ} (h : |a| ≤ |b|) : zeta a ≤ zeta b := by
  unfold zeta
  refine Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_cosh.mpr ?_)
  rw [abs_div, abs_div, abs_two]; linarith

lemma phiZeta_antitoneOn : AntitoneOn phiZeta (Set.Ioc 0 1) := by
  intro a ha b hb hab
  simp only [phiZeta]
  refine min_le_min_right _ (zeta_mono_abs ?_)
  have la := Real.log_nonpos ha.1.le ha.2
  have lb := Real.log_nonpos hb.1.le hb.2
  rw [abs_of_nonpos la, abs_of_nonpos lb]
  linarith [Real.log_le_log ha.1 hab]

lemma phiZeta_monotoneOn : MonotoneOn phiZeta (Set.Ici 1) := by
  intro a ha b hb hab
  simp only [phiZeta]
  refine min_le_min_right _ (zeta_mono_abs ?_)
  have la := Real.log_nonneg (Set.mem_Ici.mp ha)
  have lb := Real.log_nonneg (Set.mem_Ici.mp hb)
  rw [abs_of_nonneg la, abs_of_nonneg lb]
  exact Real.log_le_log (by linarith [Set.mem_Ici.mp ha]) hab

end GaussianLean
