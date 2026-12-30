import MLEJets.GridTaper.Companion5bFluctSharp
/-!
# Companion Theorem 5(b), HSs step (d): two-jets of `F/G²` (quotient rule, explicit)

All weights of parts (A), (B) have the form `K·F(b)/B_0(k;b)²` (`ν_k(b)B_i(b)/B_0(b)`, `ν_k(b)(∑_jμ_j∂B_j(b) +
c₀B_0(b))/B_0(b)`, `ν_k(b)∂B_i(b)/B_0(b)`). This file gives (general):

* `qd1`, `qd2`: the explicit first and second derivatives of `b ↦ F(b)/G(b)²`;
* `hasDerivAt_div_sq`, `hasDerivAt_qd1`: the quotient rule for them;
* `abs_div_sq_le`, `abs_qd1_le`, `abs_qd2_le`: the bounds `|F/G²| ≤ M/g²`, `|qd1| ≤ (M/g²)(1+2M'/g)L`,
  `|qd2| ≤ (M/g²)(1+6M'/g+6M'²/g²)L²` from `|F^{(r)}| ≤ ML^r`, `|G^{(r)}| ≤ M'L^r` (`r = 1, 2`), `G ≥ g > 0`.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace Microergodic.C5b

/-- `(F/G²)' = (F'G - 2FG')/G³`. -/
def qd1 (F F1 G G1 : ℝ → ℝ) (x : ℝ) : ℝ := (F1 x * G x - 2 * F x * G1 x) / G x ^ 3

/-- `(F/G²)'' = F''/G² - 4F'G'/G³ - 2FG''/G³ + 6FG'²/G⁴`. -/
def qd2 (F F1 F2 G G1 G2 : ℝ → ℝ) (x : ℝ) : ℝ :=
  F2 x / G x ^ 2 - 4 * F1 x * G1 x / G x ^ 3 - 2 * F x * G2 x / G x ^ 3 + 6 * F x * G1 x ^ 2 / G x ^ 4

theorem hasDerivAt_div_sq {F F1 G G1 : ℝ → ℝ} {x : ℝ} (hF : HasDerivAt F (F1 x) x)
    (hG : HasDerivAt G (G1 x) x) (hG0 : G x ≠ 0) :
    HasDerivAt (fun b => F b / G b ^ 2) (qd1 F F1 G G1 x) x := by
  have h := hF.div (hG.pow 2) (pow_ne_zero 2 hG0)
  convert h using 1
  simp only [qd1, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Nat.cast_ofNat]
  field_simp
  ring

theorem hasDerivAt_qd1 {F F1 F2 G G1 G2 : ℝ → ℝ} {x : ℝ} (hF : HasDerivAt F (F1 x) x)
    (hF1 : HasDerivAt F1 (F2 x) x) (hG : HasDerivAt G (G1 x) x) (hG1 : HasDerivAt G1 (G2 x) x)
    (hG0 : G x ≠ 0) :
    HasDerivAt (qd1 F F1 G G1) (qd2 F F1 F2 G G1 G2 x) x := by
  have h := ((hF1.mul hG).sub ((hF.const_mul 2).mul hG1)).div (hG.pow 3) (pow_ne_zero 3 hG0)
  have e : qd1 F F1 G G1 = fun y => (F1 y * G y - 2 * F y * G1 y) / G y ^ 3 := rfl
  rw [e]
  convert h using 1
  simp only [qd2, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Nat.cast_ofNat]
  field_simp
  ring

theorem abs_div_sq_le {a b M g : ℝ} (hg : 0 < g) (hb : g ≤ b) (ha : |a| ≤ M) : |a / b ^ 2| ≤ M / g ^ 2 := by
  have hb0 : 0 < b := hg.trans_le hb
  rw [abs_div, abs_of_pos (pow_pos hb0 2)]
  exact div_le_div₀ ((abs_nonneg a).trans ha) ha (pow_pos hg 2) (pow_le_pow_left₀ hg.le hb 2)

/-- `|a/bⁿ| ≤ M/gⁿ` from `|a| ≤ M`, `b ≥ g > 0`. -/
lemma abs_div_pow_le {a b M g : ℝ} (n : ℕ) (hg : 0 < g) (hb : g ≤ b) (ha : |a| ≤ M) :
    |a / b ^ n| ≤ M / g ^ n := by
  have hb0 : 0 < b := hg.trans_le hb
  rw [abs_div, abs_of_pos (pow_pos hb0 n)]
  exact div_le_div₀ ((abs_nonneg a).trans ha) ha (pow_pos hg n) (pow_le_pow_left₀ hg.le hb n)

theorem abs_qd1_le {F F1 G G1 : ℝ → ℝ} {x M M' g L : ℝ} (hg : 0 < g) (hG : g ≤ G x)
    (hF : |F x| ≤ M) (hF1 : |F1 x| ≤ M * L) (hG1 : |G1 x| ≤ M' * L) :
    |qd1 F F1 G G1 x| ≤ M / g ^ 2 * (1 + 2 * M' / g) * L := by
  have hG0 : 0 < G x := hg.trans_le hG
  have e : qd1 F F1 G G1 x = F1 x / G x ^ 2 - 2 * F x * G1 x / G x ^ 3 := by
    simp only [qd1]; field_simp
  rw [e]
  have h1 := abs_div_pow_le 2 hg hG hF1
  have h2 := abs_div_pow_le 3 hg hG (a := 2 * F x * G1 x) (M := 2 * M * (M' * L)) (by
    rw [abs_mul, abs_mul, abs_two, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hF hG1 (abs_nonneg _) ((abs_nonneg _).trans hF)) zero_le_two)
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  field_simp

theorem abs_qd2_le {F F1 F2 G G1 G2 : ℝ → ℝ} {x M M' g L : ℝ} (hg : 0 < g) (hG : g ≤ G x)
    (hF : |F x| ≤ M) (hF1 : |F1 x| ≤ M * L) (hF2 : |F2 x| ≤ M * L ^ 2) (hG1 : |G1 x| ≤ M' * L)
    (hG2 : |G2 x| ≤ M' * L ^ 2) :
    |qd2 F F1 F2 G G1 G2 x| ≤ M / g ^ 2 * (1 + 6 * M' / g + 6 * M' ^ 2 / g ^ 2) * L ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hF
  have h1 := abs_div_pow_le 2 hg hG hF2
  have h2 := abs_div_pow_le 3 hg hG (a := 4 * F1 x * G1 x) (M := 4 * (M * L) * (M' * L)) (by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hF1 hG1 (abs_nonneg _) ((abs_nonneg _).trans hF1))
      (by norm_num))
  have h3 := abs_div_pow_le 3 hg hG (a := 2 * F x * G2 x) (M := 2 * M * (M' * L ^ 2)) (by
    rw [abs_mul, abs_mul, abs_two, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hF hG2 (abs_nonneg _) hM) zero_le_two)
  have h4 := abs_div_pow_le 4 hg hG (a := 6 * F x * G1 x ^ 2) (M := 6 * M * (M' * L) ^ 2) (by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul hF ?_ (by positivity) hM) (by norm_num)
    exact pow_le_pow_left₀ (abs_nonneg _) hG1 2)
  simp only [qd2]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)) h4).trans_eq ?_
  field_simp
  ring

end Microergodic.C5b
