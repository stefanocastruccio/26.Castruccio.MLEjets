import Mathlib

/-!
# Pointwise K(i) does not give G2: a scalar counterexample

The perturbation used in the counterexample of `GridKunifEtaPaper_51l` (paper wording point for thm:jointbeta,
supp/part3.tex l.775 vs l.811–812), in `d = 1` with `γ' = 1 > d/2`, as a scalar statement:
`g(t, ω) = t² e^{-(tω)²} sin(ω⁴) / √(1+ω²)` (nuisance `t`, frequency `ω`) satisfies
* the nuisance bounds of Assumption H with `γ' = 1`: `|∂_t g| ≤ 8 w₁`, `|∂²_t g| ≤ 40 w₁` for `|t| ≤ 2`
  (`w₁(ω) = (1+|ω|)^{-1}`), and `|g| ≤ t²`, `g(0, ·) = 0`;
* for EVERY fixed `t`, the K(i) gradient bound `|∂_ω g(t, ω)| ≤ C_t w₁(ω)`;
* but NOT with one constant for `t ∈ [0, 1]`.
(In the model counterexample the term is multiplied by `(β-β₀)²`, so that nothing changes at `ϑ₀`.)

No `sorry`, no `axiom`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.KunifCounter

open Real

/-- `t² e^{-(tω)²}`. -/
def ceA (t ω : ℝ) : ℝ := t ^ 2 * exp (-(t * ω) ^ 2)
/-- `sin(ω⁴) / √(1+ω²)`. -/
def ceB (ω : ℝ) : ℝ := sin (ω ^ 4) / √(1 + ω ^ 2)
/-- The perturbation `g(t, ω)`. -/
def ceG (t ω : ℝ) : ℝ := ceA t ω * ceB ω
/-- `∂_t g`. -/
def ceGt (t ω : ℝ) : ℝ := 2 * t * exp (-(t * ω) ^ 2) * (1 - (t * ω) ^ 2) * ceB ω
/-- `∂²_t g`. -/
def ceGtt (t ω : ℝ) : ℝ := exp (-(t * ω) ^ 2) * (2 - 10 * (t * ω) ^ 2 + 4 * (t * ω) ^ 4) * ceB ω
/-- `∂_ω (sin(ω⁴)/√(1+ω²))`. -/
def ceBw (ω : ℝ) : ℝ :=
  (cos (ω ^ 4) * (4 * ω ^ 3) * √(1 + ω ^ 2) - sin (ω ^ 4) * (2 * ω * (1 / (2 * √(1 + ω ^ 2))))) / √(1 + ω ^ 2) ^ 2
/-- `∂_ω g`. -/
def ceGw (t ω : ℝ) : ℝ := t ^ 2 * (exp (-(t * ω) ^ 2) * (-(2 * (t * ω) * t))) * ceB ω + ceA t ω * ceBw ω

lemma sqrt_pos' (ω : ℝ) : 0 < √(1 + ω ^ 2) := Real.sqrt_pos.2 (by positivity)

lemma one_le_sqrt' (ω : ℝ) : 1 ≤ √(1 + ω ^ 2) := by
  have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ω ^ 2 by nlinarith)
  simpa using this

lemma inv_sqrt_le (ω : ℝ) : 1 / √(1 + ω ^ 2) ≤ 2 / (1 + |ω|) := by
  have h1 : 0 < 1 + |ω| := by positivity
  have h2 := sqrt_pos' ω
  rw [div_le_div_iff₀ h2 h1]
  have : (1 + |ω|) ^ 2 ≤ (2 * √(1 + ω ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_abs ω, abs_nonneg ω, sq_nonneg (|ω| - 1)]
  nlinarith [this, h1, h2]

lemma abs_ceB_le (ω : ℝ) : |ceB ω| ≤ 2 / (1 + |ω|) := by
  unfold ceB
  rw [abs_div, abs_of_pos (sqrt_pos' ω)]
  refine le_trans ?_ (inv_sqrt_le ω)
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (sqrt_pos' ω).le

lemma x_exp_le {x : ℝ} (hx : 0 ≤ x) : x * exp (-x) ≤ 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos x)]
  linarith [add_one_le_exp x]

lemma x2_exp_le {x : ℝ} (hx : 0 ≤ x) : x ^ 2 * exp (-x) ≤ 2 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos x)]
  nlinarith [quadratic_le_exp_of_nonneg hx]

lemma hasDerivAt_expsq (t ω : ℝ) :
    HasDerivAt (fun t : ℝ => exp (-(t * ω) ^ 2)) (exp (-(t * ω) ^ 2) * (-(2 * (t * ω) * ω))) t := by
  have e : (fun t : ℝ => exp (-(t * ω) ^ 2)) = fun t => exp (-(t ^ 2 * ω ^ 2)) := by funext t; ring_nf
  rw [e]
  convert ((hasDerivAt_pow 2 t).mul_const (ω ^ 2)).neg.exp using 1
  simp only [Nat.cast_ofNat, Pi.neg_apply]; ring

lemma hasDerivAt_ceG_t (t ω : ℝ) : HasDerivAt (fun t => ceG t ω) (ceGt t ω) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have := (h1.mul (hasDerivAt_expsq t ω)).mul_const (ceB ω)
  convert this using 1
  all_goals first | rfl | (funext x; simp only [ceG, ceA, ceGt, ceGtt, ceGw, Pi.mul_apply, Pi.neg_apply, Nat.cast_ofNat, id]; ring) | (simp only [ceG, ceA, ceGt, ceGtt, ceGw, Pi.mul_apply, Pi.neg_apply, Nat.cast_ofNat, id]; ring) | (simp only [ceG, ceA, ceGt, ceGtt, ceGw, Pi.mul_apply, Pi.neg_apply, Nat.cast_ofNat, id])

lemma hasDerivAt_ceGt_t (t ω : ℝ) : HasDerivAt (fun t => ceGt t ω) (ceGtt t ω) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h3 : HasDerivAt (fun t : ℝ => 1 - (t * ω) ^ 2) (-(2 * (t * ω) * ω)) t := by
    have e : (fun t : ℝ => 1 - (t * ω) ^ 2) = fun t => 1 - t ^ 2 * ω ^ 2 := by funext t; ring_nf
    rw [e]
    convert ((hasDerivAt_pow 2 t).mul_const (ω ^ 2)).const_sub 1 using 1
    simp only [Nat.cast_ofNat]; ring
  have := ((h1.mul (hasDerivAt_expsq t ω)).mul h3).mul_const (ceB ω)
  convert this using 1
  all_goals first | rfl | (funext x; simp only [ceG, ceA, ceGt, ceGtt, ceGw, Pi.mul_apply, Pi.neg_apply, Nat.cast_ofNat, id]; ring) | (simp only [ceG, ceA, ceGt, ceGtt, ceGw, Pi.mul_apply, Pi.neg_apply, Nat.cast_ofNat, id]; ring) | (simp only [ceG, ceA, ceGt, ceGtt, ceGw, Pi.mul_apply, Pi.neg_apply, Nat.cast_ofNat, id])

lemma hasDerivAt_ceB (ω : ℝ) : HasDerivAt ceB (ceBw ω) ω := by
  have hs : HasDerivAt (fun ω : ℝ => sin (ω ^ 4)) (cos (ω ^ 4) * (4 * ω ^ 3)) ω := by
    convert (hasDerivAt_pow 4 ω).sin using 1
    try (simp only [Nat.cast_ofNat]; ring_nf)
  have hq : HasDerivAt (fun ω : ℝ => √(1 + ω ^ 2)) (2 * ω * (1 / (2 * √(1 + ω ^ 2)))) ω := by
    have h0 : HasDerivAt (fun ω : ℝ => 1 + ω ^ 2) (2 * ω) ω := by
      convert (hasDerivAt_pow 2 ω).const_add 1 using 1; simp
    convert h0.sqrt (by positivity) using 1
    try ring
  exact hs.div hq (sqrt_pos' ω).ne'

lemma hasDerivAt_ceG_w (t ω : ℝ) : HasDerivAt (ceG t) (ceGw t ω) ω := by
  have h1 : HasDerivAt (fun ω : ℝ => exp (-(t * ω) ^ 2)) (exp (-(t * ω) ^ 2) * (-(2 * (t * ω) * t))) ω := by
    have e : (fun ω : ℝ => exp (-(t * ω) ^ 2)) = fun ω => exp (-(t ^ 2 * ω ^ 2)) := by funext ω; ring_nf
    rw [e]
    convert ((hasDerivAt_pow 2 ω).const_mul (t ^ 2)).neg.exp using 1
    simp only [Nat.cast_ofNat, Pi.neg_apply]; ring
  have := (h1.const_mul (t ^ 2)).mul (hasDerivAt_ceB ω)
  convert this using 1
  all_goals first | rfl | (funext x; simp only [ceG, ceA, ceGt, ceGtt, ceGw, Pi.mul_apply, Pi.neg_apply, Nat.cast_ofNat, id]; ring) | (simp only [ceG, ceA, ceGt, ceGtt, ceGw, Pi.mul_apply, Pi.neg_apply, Nat.cast_ofNat, id]; ring) | (simp only [ceG, ceA, ceGt, ceGtt, ceGw, Pi.mul_apply, Pi.neg_apply, Nat.cast_ofNat, id])

lemma abs_ceB_le_one (ω : ℝ) : |ceB ω| ≤ 1 := by
  unfold ceB
  rw [abs_div, abs_of_pos (sqrt_pos' ω), div_le_one (sqrt_pos' ω)]
  exact (abs_sin_le_one _).trans (one_le_sqrt' ω)

lemma exp_neg_le_one' {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)

lemma ceG_zero (ω : ℝ) : ceG 0 ω = 0 := by simp [ceG, ceA]

lemma abs_ceG_le (t ω : ℝ) : |ceG t ω| ≤ t ^ 2 := by
  have hx : 0 ≤ (t * ω) ^ 2 := sq_nonneg _
  unfold ceG ceA
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (exp_pos _)]
  have h1 := exp_neg_le_one' hx
  have h2 := abs_ceB_le_one ω
  have h3 := exp_pos (-(t * ω) ^ 2)
  calc t ^ 2 * exp (-(t * ω) ^ 2) * |ceB ω| ≤ t ^ 2 * 1 * 1 := by gcongr
    _ = t ^ 2 := by ring

/-- `|∂_t g| ≤ 8 w₁` for `|t| ≤ 2` (Assumption H(i) with `γ' = 1`). -/
lemma abs_ceGt_le (t ω : ℝ) (ht : |t| ≤ 2) : |ceGt t ω| ≤ 8 / (1 + |ω|) := by
  set x := (t * ω) ^ 2 with hxdef
  have hx : 0 ≤ x := sq_nonneg _
  have he : |exp (-x) * (1 - x)| ≤ 1 := by
    have h1 := exp_neg_le_one' hx
    have h2 := x_exp_le hx
    have h3 := exp_pos (-x)
    rw [abs_le]; constructor <;> nlinarith
  have hB := abs_ceB_le ω
  have e : ceGt t ω = 2 * t * (exp (-x) * (1 - x)) * ceB ω := by unfold ceGt; ring
  rw [e, abs_mul, abs_mul, abs_mul]
  have h0 : 0 ≤ 2 / (1 + |ω|) := by positivity
  calc |2| * |t| * |exp (-x) * (1 - x)| * |ceB ω| ≤ 2 * 2 * 1 * (2 / (1 + |ω|)) := by
        rw [abs_two]; gcongr
    _ = 8 / (1 + |ω|) := by ring

/-- `|∂²_t g| ≤ 40 w₁` (Assumption `|∂²_η log f| ≤ C w_{γ'}`, `γ' = 1`). -/
lemma abs_ceGtt_le (t ω : ℝ) : |ceGtt t ω| ≤ 40 / (1 + |ω|) := by
  set x := (t * ω) ^ 2 with hxdef
  have hx : 0 ≤ x := sq_nonneg _
  have he : |exp (-x) * (2 - 10 * x + 4 * x ^ 2)| ≤ 20 := by
    have h1 := exp_neg_le_one' hx
    have h2 := x_exp_le hx
    have h2' := x2_exp_le hx
    have h3 := exp_pos (-x)
    rw [abs_le]; constructor <;> nlinarith
  have hB := abs_ceB_le ω
  have e : ceGtt t ω = (exp (-x) * (2 - 10 * x + 4 * x ^ 2)) * ceB ω := by
    unfold ceGtt; rw [hxdef]; ring
  rw [e, abs_mul]
  calc |exp (-x) * (2 - 10 * x + 4 * x ^ 2)| * |ceB ω| ≤ 20 * (2 / (1 + |ω|)) := by gcongr
    _ = 40 / (1 + |ω|) := by ring

lemma abs_ceBw_le (ω : ℝ) : |ceBw ω| ≤ 4 * |ω| ^ 3 + |ω| := by
  set q := √(1 + ω ^ 2) with hq
  have hq1 : 1 ≤ q := one_le_sqrt' ω
  have hq0 : 0 < q := by linarith
  have e : ceBw ω = cos (ω ^ 4) * (4 * ω ^ 3) / q - sin (ω ^ 4) * ω / q ^ 3 := by
    unfold ceBw; rw [← hq]; field_simp; try ring
  rw [e]
  have h1 : |cos (ω ^ 4) * (4 * ω ^ 3) / q| ≤ 4 * |ω| ^ 3 := by
    rw [abs_div, abs_of_pos hq0, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    refine (div_le_self (by positivity) hq1).trans ?_
    calc |cos (ω ^ 4)| * (4 * |ω| ^ 3) ≤ 1 * (4 * |ω| ^ 3) := by gcongr; exact abs_cos_le_one _
      _ = 4 * |ω| ^ 3 := one_mul _
  have h2 : |sin (ω ^ 4) * ω / q ^ 3| ≤ |ω| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < q ^ 3), abs_mul]
    refine (div_le_self (by positivity) (one_le_pow₀ hq1)).trans ?_
    calc |sin (ω ^ 4)| * |ω| ≤ 1 * |ω| := by gcongr; exact abs_sin_le_one _
      _ = |ω| := one_mul _
  calc _ ≤ |cos (ω ^ 4) * (4 * ω ^ 3) / q| + |sin (ω ^ 4) * ω / q ^ 3| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

lemma one_add_pow4_exp_le {t : ℝ} (ht : t ≠ 0) (ω : ℝ) :
    (1 + |ω|) ^ 4 * exp (-(t * ω) ^ 2) ≤ 8 + 16 / t ^ 4 := by
  set a := |ω| with ha
  have ha0 : 0 ≤ a := abs_nonneg ω
  have hx : 0 ≤ (t * ω) ^ 2 := sq_nonneg _
  have he1 := exp_neg_le_one' hx
  have he0 := exp_pos (-(t * ω) ^ 2)
  have hx2 := x2_exp_le hx
  have ht4 : 0 < t ^ 4 := by positivity
  have hsq : ((t * ω) ^ 2) ^ 2 = t ^ 4 * a ^ 4 := by
    rw [ha, show a ^ 4 = (a ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [hsq] at hx2
  have hp : (1 + a) ^ 4 ≤ 8 * (1 + a ^ 4) := by
    nlinarith [sq_nonneg (a - 1), sq_nonneg (a ^ 2 - 1), sq_nonneg (a ^ 2 - a), ha0, mul_nonneg ha0 ha0]
  have h4 : a ^ 4 * exp (-(t * ω) ^ 2) ≤ 2 / t ^ 4 := by
    rw [le_div_iff₀ ht4]; nlinarith
  calc (1 + a) ^ 4 * exp (-(t * ω) ^ 2) ≤ 8 * (1 + a ^ 4) * exp (-(t * ω) ^ 2) := by gcongr
    _ = 8 * exp (-(t * ω) ^ 2) + 8 * (a ^ 4 * exp (-(t * ω) ^ 2)) := by ring
    _ ≤ 8 * 1 + 8 * (2 / t ^ 4) := by gcongr
    _ = 8 + 16 / t ^ 4 := by ring

/-- **K(i) holds at every fixed `t`**: `|∂_ω g(t, ω)| ≤ C_t w₁(ω)`. -/
lemma ceGw_bound (t : ℝ) : ∃ C : ℝ, ∀ ω, |ceGw t ω| ≤ C / (1 + |ω|) := by
  by_cases ht : t = 0
  · exact ⟨0, fun ω => by simp [ceGw, ceA, ht]⟩
  refine ⟨t ^ 2 * (2 * t ^ 2 + 5) * (8 + 16 / t ^ 4), fun ω => ?_⟩
  set a := |ω| with ha
  have ha0 : 0 ≤ a := abs_nonneg ω
  have h1a : 0 < 1 + a := by positivity
  rw [le_div_iff₀ h1a]
  set e := exp (-(t * ω) ^ 2) with he
  have he0 : 0 < e := exp_pos _
  have hB := abs_ceB_le_one ω
  have hBw := abs_ceBw_le ω
  rw [← ha] at hBw
  have hst : |t ^ 2 * (e * (-(2 * (t * ω) * t))) * ceB ω| ≤ t ^ 2 * e * (2 * t ^ 2 * a) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos he0, abs_neg, abs_mul, abs_mul,
      abs_mul, abs_two]
    have : |t| * |ω| * |t| = t ^ 2 * a := by rw [ha]; nlinarith [sq_abs t]
    calc t ^ 2 * (e * (2 * (|t| * |ω|) * |t|)) * |ceB ω| ≤ t ^ 2 * (e * (2 * (|t| * |ω|) * |t|)) * 1 := by
          gcongr
      _ = t ^ 2 * e * (2 * (|t| * |ω| * |t|)) := by ring
      _ = _ := by rw [this]; ring
  have hsw : |ceA t ω * ceBw ω| ≤ t ^ 2 * e * (4 * a ^ 3 + a) := by
    unfold ceA; rw [← he, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos he0]
    gcongr
  have htot : |ceGw t ω| ≤ t ^ 2 * e * (2 * t ^ 2 * a + 4 * a ^ 3 + a) := by
    unfold ceGw
    rw [← he]
    calc _ ≤ |t ^ 2 * (e * (-(2 * (t * ω) * t))) * ceB ω| + |ceA t ω * ceBw ω| := abs_add_le _ _
      _ ≤ t ^ 2 * e * (2 * t ^ 2 * a) + t ^ 2 * e * (4 * a ^ 3 + a) := add_le_add hst hsw
      _ = _ := by ring
  have hpoly : (2 * t ^ 2 * a + 4 * a ^ 3 + a) * (1 + a) ≤ (2 * t ^ 2 + 5) * (1 + a) ^ 4 := by
    have h1 : a * (1 + a) ≤ (1 + a) ^ 4 := by
      have h2 : (1 + a) ^ 2 ≤ (1 + a) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h3 : a ^ 3 * (1 + a) ≤ (1 + a) ^ 4 := by
      have : a ^ 3 ≤ (1 + a) ^ 3 := pow_le_pow_left₀ ha0 (by linarith) 3
      nlinarith
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have h4 := mul_le_mul_of_nonneg_left h1 ht2
    nlinarith
  have hexp := one_add_pow4_exp_le ht ω
  rw [← ha, ← he] at hexp
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  calc |ceGw t ω| * (1 + a) ≤ t ^ 2 * e * (2 * t ^ 2 * a + 4 * a ^ 3 + a) * (1 + a) := by gcongr
    _ = t ^ 2 * e * ((2 * t ^ 2 * a + 4 * a ^ 3 + a) * (1 + a)) := by ring
    _ ≤ t ^ 2 * e * ((2 * t ^ 2 + 5) * (1 + a) ^ 4) := by gcongr
    _ = t ^ 2 * (2 * t ^ 2 + 5) * ((1 + a) ^ 4 * e) := by ring
    _ ≤ t ^ 2 * (2 * t ^ 2 + 5) * (8 + 16 / t ^ 4) := by gcongr

/-- Large frequencies where the `ω`-gradient at `t = 1/ω` is `≥ 2/3`. -/
lemma ceGw_large (M : ℝ) : ∃ ω : ℝ, M ≤ ω ∧ 1 ≤ ω ∧ (2 : ℝ) / 3 ≤ |ceGw (1 / ω) ω| := by
  set M' := max M 1 with hM'
  have hM1 : 1 ≤ M' := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_nat_ge (M' ^ 4)
  set y : ℝ := (n : ℝ) * (2 * π) with hy
  have hπ : (1 : ℝ) ≤ 2 * π := by linarith [pi_gt_three]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hy0 : 0 ≤ y := by positivity
  have hyn : (n : ℝ) ≤ y := by nlinarith
  set ω := √(√y) with hω
  have hω0 : 0 ≤ ω := Real.sqrt_nonneg _
  have hω4 : ω ^ 4 = y := by
    rw [show ω ^ 4 = (ω ^ 2) ^ 2 by ring, hω, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hy0]
  have hωM : M' ≤ ω := by
    by_contra hlt
    rw [not_le] at hlt
    have := pow_lt_pow_left₀ hlt hω0 (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have hω1 : 1 ≤ ω := hM1.trans hωM
  have hωpos : 0 < ω := by linarith
  refine ⟨ω, (le_max_left _ _).trans hωM, hω1, ?_⟩
  set t := 1 / ω with ht
  have hsin : sin (ω ^ 4) = 0 := by
    rw [hω4, hy, show (n : ℝ) * (2 * π) = ((2 * n : ℕ) : ℝ) * π by push_cast; ring]
    exact sin_nat_mul_pi _
  have hcos : cos (ω ^ 4) = 1 := by rw [hω4, hy]; exact cos_nat_mul_two_pi n
  have htω : t * ω = 1 := by rw [ht]; field_simp
  set q := √(1 + ω ^ 2) with hq
  have hq0 : 0 < q := sqrt_pos' ω
  have hB : ceB ω = 0 := by unfold ceB; rw [hsin, zero_div]
  have hBw : ceBw ω = 4 * ω ^ 3 / q := by
    unfold ceBw; rw [hsin, hcos, ← hq]; field_simp; try ring
  have hval : ceGw t ω = 4 * exp (-1) * ω / q := by
    unfold ceGw ceA
    rw [hB, hBw, htω, ht]
    field_simp
    ring
  have hqω : q ≤ 2 * ω := by
    rw [hq, Real.sqrt_le_left (by linarith)]
    nlinarith
  have he3 : (1 : ℝ) / 3 < exp (-1) := by
    rw [exp_neg, one_div]
    have := Real.exp_one_lt_d9
    exact inv_strictAnti₀ (exp_pos 1) (by norm_num at this ⊢; linarith)
  rw [hval, abs_of_pos (by positivity)]
  rw [le_div_iff₀ hq0]
  nlinarith

/-- **No uniform constant over `t ∈ [0, 1]`.** -/
theorem ceGw_not_unif : ¬ ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω, |ceGw t ω| ≤ C / (1 + |ω|) := by
  rintro ⟨C, hC⟩
  obtain ⟨ω, hωM, hω1, hlow⟩ := ceGw_large (2 * |C| + 1)
  have hωpos : 0 < ω := by linarith
  have htI : 1 / ω ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hωpos]; exact hω1⟩
  have hbound := hC (1 / ω) htI ω
  have hup : C / (1 + |ω|) < 1 / 2 := by
    rw [abs_of_nonneg hωpos.le, div_lt_iff₀ (by linarith)]
    have := le_abs_self C
    nlinarith
  linarith

/-- **Pointwise K(i) plus the nuisance bounds of Assumption H do not give one gradient constant (G2).**
For `g = ceG` (`d = 1`, `γ' = 1 > d/2`): `g(0, ·) = 0`, `|g| ≤ t²`; `∂_t g`, `∂²_t g` exist with
`|∂_t g| ≤ 8 w₁` (`|t| ≤ 2`), `|∂²_t g| ≤ 40 w₁`; `∂_ω g` exists and, for each `t`, `|∂_ω g(t, ·)| ≤ C_t w₁`; but no
`C` works for all `t ∈ [0, 1]`. -/
theorem kunifEta_counterexample :
    (∀ ω, ceG 0 ω = 0) ∧ (∀ t ω, |ceG t ω| ≤ t ^ 2) ∧
    (∀ t ω, HasDerivAt (fun t => ceG t ω) (ceGt t ω) t) ∧
    (∀ t ω, HasDerivAt (fun t => ceGt t ω) (ceGtt t ω) t) ∧
    (∀ t ω, |t| ≤ 2 → |ceGt t ω| ≤ 8 / (1 + |ω|)) ∧
    (∀ t ω, |ceGtt t ω| ≤ 40 / (1 + |ω|)) ∧
    (∀ t ω, HasDerivAt (ceG t) (ceGw t ω) ω) ∧
    (∀ t, ∃ C : ℝ, ∀ ω, |ceGw t ω| ≤ C / (1 + |ω|)) ∧
    ¬ ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω, |ceGw t ω| ≤ C / (1 + |ω|) :=
  ⟨ceG_zero, abs_ceG_le, hasDerivAt_ceG_t, hasDerivAt_ceGt_t, abs_ceGt_le, abs_ceGtt_le, hasDerivAt_ceG_w,
    ceGw_bound, ceGw_not_unif⟩

end MLEJets.Bridge.KunifCounter
