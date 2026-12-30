import Mathlib

/-!
# `ass:nlbeta` for Matérn, `d ≥ 4`: the one-dimensional log-scale difference lemmas

Paper: `supp/part2.tex` l.556–566 (Matérn verification of `ass:nlbeta`(ii)–(iv) for `d ≥ 4`, the range `a = α²` a jet
coordinate). The paper argues with the normalised Gram matrix of `1`, `L_a`, `B̄`. We use an equivalent, explicit
form of the same linear independence: along each ray, the first log-scale difference `g(4t) − g(t)` kills the constant
(`τ`), and the second difference `g(16t) − 2g(4t) + g(t)` kills both the constant and `log t` (the `β`-direction), so
the remaining `a`-direction (order `t⁻¹`) is read off. Here `t = |ω|²`.

* `uF t s = log(s+4t) − log(s+t)`, `vF t s = log(s+16t) − 2log(s+4t) + log(s+t)`;
* `uF_bounds`, `uF_lip`, `vF_bounds`, `vF_slope`: for `0 ≤ s ≤ t`, `log 4 − 3s/(4t) ≤ uF ≤ log 4`,
  `|uF(s₁) − uF(s₂)| ≤ 3|s₁−s₂|/(4t)`, `0 ≤ vF ≤ 9s/(16t)`, `vF(s₂) − vF(s₁) ≥ (s₂−s₁)/(7t)`;
* **`key_real_52t`**: for `g(s) = c − β log(a+s) + β₀ log(a₀+s)`, `a, a₀ ≥ 0`, `14a, 14a₀ ≤ t`, `β₀ > 0`:
  `(β−β₀)² + β₀²(a−a₀)²/t² ≤ 8000(g(t)² + g(4t)² + g(16t)²)`;
* **`key_real_lin_52t`**: the same for the linear score combination `g(s) = x − y log(a₀+s) + z/(a₀+s)`:
  `y² + z²/t² ≤ 8000(g(t)² + g(4t)² + g(16t)²)` (used for `ass:nlbeta`(ii)).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternNlBetaR52t

open Real Set

/-- `u_s(t) = log(s+4t) − log(s+t)`. -/
def uF (t s : ℝ) : ℝ := Real.log (s + 4 * t) - Real.log (s + t)

/-- `v_s(t) = log(s+16t) − 2log(s+4t) + log(s+t)`. -/
def vF (t s : ℝ) : ℝ := Real.log (s + 16 * t) - 2 * Real.log (s + 4 * t) + Real.log (s + t)

/-- `∂_s u = 1/(s+4t) − 1/(s+t)`. -/
def uD (t s : ℝ) : ℝ := 1 / (s + 4 * t) - 1 / (s + t)

/-- `∂_s v = 1/(s+16t) − 2/(s+4t) + 1/(s+t)`. -/
def vD (t s : ℝ) : ℝ := 1 / (s + 16 * t) - 2 / (s + 4 * t) + 1 / (s + t)

lemma hasDerivAt_log_add {s k : ℝ} (h : 0 < s + k) :
    HasDerivAt (fun x => Real.log (x + k)) (1 / (s + k)) s := by
  have := ((hasDerivAt_id s).add_const k).log h.ne'
  simpa [one_div] using this

lemma hasDerivAt_uF {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) : HasDerivAt (uF t) (uD t s) s := by
  have h1 := hasDerivAt_log_add (s := s) (k := 4 * t) (by linarith)
  have h2 := hasDerivAt_log_add (s := s) (k := t) (by linarith)
  exact h1.sub h2

lemma hasDerivAt_vF {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) : HasDerivAt (vF t) (vD t s) s := by
  have h1 := hasDerivAt_log_add (s := s) (k := 16 * t) (by linarith)
  have h2 := hasDerivAt_log_add (s := s) (k := 4 * t) (by linarith)
  have h3 := hasDerivAt_log_add (s := s) (k := t) (by linarith)
  have := (h1.sub (h2.const_mul 2)).add h3
  refine this.congr_deriv ?_
  unfold vD; ring

lemma vD_eq {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    vD t s = 9 * t * (4 * t - s) / ((s + 16 * t) * (s + 4 * t) * (s + t)) := by
  have h1 : 0 < s + 16 * t := by linarith
  have h2 : 0 < s + 4 * t := by linarith
  have h3 : 0 < s + t := by linarith
  unfold vD
  field_simp
  ring

lemma uD_eq {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    uD t s = -(3 * t / ((s + 4 * t) * (s + t))) := by
  have h2 : 0 < s + 4 * t := by linarith
  have h3 : 0 < s + t := by linarith
  unfold uD
  field_simp
  ring

/-- Monotonicity on `[0,t]` from a derivative that is nonnegative on `(0,t)`. -/
lemma monoOn_of_deriv {t : ℝ} {f f' : ℝ → ℝ} (hf : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt f (f' s) s)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) t, 0 ≤ f' s) : MonotoneOn f (Icc 0 t) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 t)
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) (fun s hs => ?_)
  · rw [interior_Icc] at hs
    exact (hf s (Ioo_subset_Icc_self hs)).hasDerivWithinAt
  · rw [interior_Icc] at hs
    exact hpos s hs

lemma uF_zero {t : ℝ} (ht : 0 < t) : uF t 0 = Real.log 4 := by
  unfold uF
  rw [zero_add, zero_add, Real.log_mul (by norm_num) ht.ne']
  ring

lemma vF_zero {t : ℝ} (ht : 0 < t) : vF t 0 = 0 := by
  unfold vF
  simp only [zero_add]
  rw [Real.log_mul (by norm_num) ht.ne', Real.log_mul (by norm_num) ht.ne',
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

/-- `uF` is antitone and `uF + 3s/(4t)` is monotone on `[0,t]`. -/
lemma uF_mono {t : ℝ} (ht : 0 < t) :
    AntitoneOn (uF t) (Icc 0 t) ∧ MonotoneOn (fun s => uF t s + 3 * s / (4 * t)) (Icc 0 t) := by
  constructor
  · have h := monoOn_of_deriv (t := t) (f := fun s => -uF t s) (f' := fun s => -uD t s)
      (fun s hs => (hasDerivAt_uF ht hs.1).neg) (fun s hs => by
        rw [uD_eq ht hs.1.le, neg_neg]
        have : 0 < s + 4 * t := by linarith [hs.1]
        have : 0 < s + t := by linarith [hs.1]
        positivity)
    intro x hx y hy hxy
    have := h hx hy hxy
    simpa using this
  · refine monoOn_of_deriv (f' := fun s => uD t s + 3 / (4 * t)) (fun s hs => ?_) (fun s hs => ?_)
    · have := (hasDerivAt_uF ht hs.1).add ((hasDerivAt_id s).const_mul 3 |>.div_const (4 * t))
      exact this.congr_deriv (by ring)
    · rw [uD_eq ht hs.1.le]
      have h2 : 0 < s + 4 * t := by linarith [hs.1]
      have h3 : 0 < s + t := by linarith [hs.1]
      have key : 3 * t / ((s + 4 * t) * (s + t)) ≤ 3 / (4 * t) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hs.1]
      linarith

lemma uF_bounds {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.log 4 - 3 * s / (4 * t) ≤ uF t s ∧ uF t s ≤ Real.log 4 := by
  obtain ⟨h1, h2⟩ := uF_mono ht
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have hsI : s ∈ Icc 0 t := ⟨hs, hst⟩
  have a1 := h1 h0 hsI hs
  have a2 : uF t 0 + 3 * 0 / (4 * t) ≤ uF t s + 3 * s / (4 * t) := h2 h0 hsI hs
  rw [uF_zero ht] at a1 a2
  simp only [mul_zero, zero_div, add_zero] at a2
  constructor <;> linarith

lemma uF_lip {t s₁ s₂ : ℝ} (ht : 0 < t) (h1 : s₁ ∈ Icc 0 t) (h2 : s₂ ∈ Icc 0 t) :
    |uF t s₁ - uF t s₂| ≤ 3 * |s₁ - s₂| / (4 * t) := by
  obtain ⟨hA, hM⟩ := uF_mono ht
  have h4t : 0 < 4 * t := by positivity
  rcases le_total s₁ s₂ with h | h
  · have a1 := hA h1 h2 h
    have a2 := hM h1 h2 h
    simp only at a2
    rw [abs_of_nonneg (sub_nonneg.2 a1), abs_of_nonpos (sub_nonpos.2 h)]
    have : 3 * s₂ / (4 * t) - 3 * s₁ / (4 * t) = 3 * -(s₁ - s₂) / (4 * t) := by ring
    linarith
  · have a1 := hA h2 h1 h
    have a2 := hM h2 h1 h
    simp only at a2
    rw [abs_of_nonpos (sub_nonpos.2 a1), abs_of_nonneg (sub_nonneg.2 h)]
    have : 3 * s₁ / (4 * t) - 3 * s₂ / (4 * t) = 3 * (s₁ - s₂) / (4 * t) := by ring
    linarith

/-- `vF − s/(7t)` and `9s/(16t) − vF` are monotone on `[0,t]`. -/
lemma vF_mono {t : ℝ} (ht : 0 < t) :
    MonotoneOn (fun s => vF t s - s / (7 * t)) (Icc 0 t) ∧
      MonotoneOn (fun s => 9 * s / (16 * t) - vF t s) (Icc 0 t) := by
  constructor
  · refine monoOn_of_deriv (f' := fun s => vD t s - 1 / (7 * t)) (fun s hs => ?_) (fun s hs => ?_)
    · have := (hasDerivAt_vF ht hs.1).sub ((hasDerivAt_id s).div_const (7 * t))
      exact this.congr_deriv (by ring)
    · rw [vD_eq ht hs.1.le, sub_nonneg]
      have hs0 := hs.1; have hst := hs.2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e1 : 0 < s + 16 * t := by linarith
      have e2 : 0 < s + 4 * t := by linarith
      have e3 : 0 < s + t := by linarith
      have b1 : s + 16 * t ≤ 17 * t := by linarith
      have b2 : s + 4 * t ≤ 5 * t := by linarith
      have b3 : s + t ≤ 2 * t := by linarith
      have hP : (s + 16 * t) * (s + 4 * t) * (s + t) ≤ 170 * t ^ 3 := by
        have := mul_le_mul (mul_le_mul b1 b2 e2.le (by positivity)) b3 e3.le (by positivity)
        nlinarith
      have hq : 3 * t ≤ 4 * t - s := by linarith
      have : 1 * ((s + 16 * t) * (s + 4 * t) * (s + t)) ≤ 9 * t * (4 * t - s) * (7 * t) := by
        nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : (0:ℝ) ≤ 63 * t ^ 2)]
      linarith
  · refine monoOn_of_deriv (f' := fun s => 9 / (16 * t) - vD t s) (fun s hs => ?_) (fun s hs => ?_)
    · have := ((hasDerivAt_id s).const_mul 9 |>.div_const (16 * t)).sub (hasDerivAt_vF ht hs.1)
      exact this.congr_deriv (by ring)
    · rw [vD_eq ht hs.1.le, sub_nonneg]
      have hs0 := hs.1
      have e1 : 0 < s + 16 * t := by linarith
      have e2 : 0 < s + 4 * t := by linarith
      have e3 : 0 < s + t := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have b1 : 16 * t ≤ s + 16 * t := by linarith
      have b2 : 4 * t ≤ s + 4 * t := by linarith
      have b3 : t ≤ s + t := by linarith
      have hP : 64 * t ^ 3 ≤ (s + 16 * t) * (s + 4 * t) * (s + t) := by
        have := mul_le_mul (mul_le_mul b1 b2 (by positivity) e1.le) b3 ht.le (by positivity)
        nlinarith
      have hq : 4 * t - s ≤ 4 * t := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : (0:ℝ) ≤ 144 * t ^ 2)]

lemma vF_bounds {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ vF t s ∧ vF t s ≤ 9 * s / (16 * t) := by
  obtain ⟨h1, h2⟩ := vF_mono ht
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have hsI : s ∈ Icc 0 t := ⟨hs, hst⟩
  have a1 : vF t 0 - 0 / (7 * t) ≤ vF t s - s / (7 * t) := h1 h0 hsI hs
  have a2 : 9 * 0 / (16 * t) - vF t 0 ≤ 9 * s / (16 * t) - vF t s := h2 h0 hsI hs
  simp only [vF_zero ht, mul_zero, zero_div, sub_zero] at a1 a2
  have : 0 ≤ s / (7 * t) := by positivity
  constructor <;> linarith

lemma vF_slope {t s₁ s₂ : ℝ} (ht : 0 < t) (h1 : s₁ ∈ Icc 0 t) (h2 : s₂ ∈ Icc 0 t) :
    |s₁ - s₂| / (7 * t) ≤ |vF t s₁ - vF t s₂| := by
  obtain ⟨hM, -⟩ := vF_mono ht
  rcases le_total s₁ s₂ with h | h
  · have a := hM h1 h2 h
    simp only at a
    have e : s₂ / (7 * t) - s₁ / (7 * t) = (s₂ - s₁) / (7 * t) := by ring
    rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    have hd : (s₂ - s₁) / (7 * t) ≤ vF t s₂ - vF t s₁ := by linarith
    rw [abs_sub_comm]
    exact hd.trans (le_abs_self _)
  · have a := hM h2 h1 h
    simp only at a
    have e : s₁ / (7 * t) - s₂ / (7 * t) = (s₁ - s₂) / (7 * t) := by ring
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    have hd : (s₁ - s₂) / (7 * t) ≤ vF t s₁ - vF t s₂ := by linarith
    exact hd.trans (le_abs_self _)

lemma one_le_log_four : 1 ≤ Real.log 4 := by
  have h := Real.log_two_gt_d9
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; linarith

/-- The abstract elimination: from `A₁ = −YU − B(U−U₀)`, `A₂ = −YV − B(V−V₀)` with `U ≥ 1`, `|U−U₀| ≤ w`,
`|V| ≤ 1/14`, `|V−V₀| ≥ w/7`, `B ≥ 0`: `Y² + B²w² ≤ 1000(A₁² + A₂²)`. -/
lemma elim_abs {Y B w U U0 V V0 A1 A2 : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w) (hU : 1 ≤ U) (hUU : |U - U0| ≤ w)
    (hV : |V| ≤ 1 / 14) (hVV : w / 7 ≤ |V - V0|) (hA1 : A1 = -Y * U - B * (U - U0))
    (hA2 : A2 = -Y * V - B * (V - V0)) : Y ^ 2 + B ^ 2 * w ^ 2 ≤ 1000 * (A1 ^ 2 + A2 ^ 2) := by
  have hY : |Y| ≤ |A1| + B * w := by
    have e : Y * U = -A1 - B * (U - U0) := by rw [hA1]; ring
    have h1 : |Y| ≤ |Y * U| := by
      rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < U)]
      nlinarith [abs_nonneg Y]
    rw [e] at h1
    calc |Y| ≤ |-A1 - B * (U - U0)| := h1
      _ ≤ |A1| + |B * (U - U0)| := by
          rw [show -A1 - B * (U - U0) = -A1 + -(B * (U - U0)) by ring]
          refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_neg]
      _ ≤ |A1| + B * w := by
          rw [abs_mul, abs_of_nonneg hB]
          nlinarith
  have hBw : B * w ≤ 14 * |A2| + |A1| := by
    have e : B * (V - V0) = -A2 - Y * V := by rw [hA2]; ring
    have h1 : B * w / 7 ≤ |B * (V - V0)| := by
      rw [abs_mul, abs_of_nonneg hB]
      have := mul_le_mul_of_nonneg_left hVV hB
      linarith [show B * (w / 7) = B * w / 7 by ring]
    rw [e] at h1
    have h2 : |-A2 - Y * V| ≤ |A2| + |Y| / 14 := by
      rw [show -A2 - Y * V = -A2 + -(Y * V) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_neg, abs_mul]
      nlinarith [abs_nonneg Y]
    linarith
  have hY2 : |Y| ≤ 2 * |A1| + 14 * |A2| := by linarith
  have hBw0 : 0 ≤ B * w := mul_nonneg hB hw
  have s1 : Y ^ 2 ≤ (2 * |A1| + 14 * |A2|) ^ 2 := by
    rw [← sq_abs Y]; exact pow_le_pow_left₀ (abs_nonneg _) hY2 2
  have s2 : (B * w) ^ 2 ≤ (14 * |A2| + |A1|) ^ 2 := pow_le_pow_left₀ hBw0 hBw 2
  have q1 : A1 ^ 2 = |A1| ^ 2 := (sq_abs A1).symm
  have q2 : A2 ^ 2 = |A2| ^ 2 := (sq_abs A2).symm
  nlinarith [sq_nonneg (|A1| - 7 * |A2|), sq_nonneg (|A1| - 14 * |A2|), abs_nonneg A1, abs_nonneg A2]

/-- `(A₁, A₂)` in terms of the three values. -/
lemma sq_diff_le (p q r : ℝ) : (q - p) ^ 2 + (r - 2 * q + p) ^ 2 ≤ 8 * (p ^ 2 + q ^ 2 + r ^ 2) := by
  nlinarith [sq_nonneg (p + q), sq_nonneg (q + r), sq_nonneg (p - r), sq_nonneg (p + 2 * q), sq_nonneg (r + q),
    sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p + r)]

/-- **The key one-dimensional bound** for the Matérn log ratio along a ray (`t = |ω|²`). -/
theorem key_real_52t {a a0 t β β0 c : ℝ} (ha : 0 ≤ a) (ha0 : 0 ≤ a0) (hat : 14 * a ≤ t) (ha0t : 14 * a0 ≤ t)
    (ht : 0 < t) (hβ0 : 0 < β0) :
    (β - β0) ^ 2 + β0 ^ 2 * (a - a0) ^ 2 / t ^ 2 ≤
      8000 * ((c - β * Real.log (a + t) + β0 * Real.log (a0 + t)) ^ 2 +
        (c - β * Real.log (a + 4 * t) + β0 * Real.log (a0 + 4 * t)) ^ 2 +
        (c - β * Real.log (a + 16 * t) + β0 * Real.log (a0 + 16 * t)) ^ 2) := by
  set p := c - β * Real.log (a + t) + β0 * Real.log (a0 + t)
  set q := c - β * Real.log (a + 4 * t) + β0 * Real.log (a0 + 4 * t)
  set r := c - β * Real.log (a + 16 * t) + β0 * Real.log (a0 + 16 * t)
  have haI : a ∈ Icc 0 t := ⟨ha, by linarith⟩
  have ha0I : a0 ∈ Icc 0 t := ⟨ha0, by linarith⟩
  set w := |a - a0| / t with hw
  have hw0 : 0 ≤ w := by positivity
  obtain ⟨hU1, -⟩ := uF_bounds ht ha haI.2
  have hU : 1 ≤ uF t a := by
    have := one_le_log_four
    have : 3 * a / (4 * t) ≤ 3 / 56 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hl := Real.log_two_gt_d9
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hUU : |uF t a - uF t a0| ≤ w := by
    refine (uF_lip ht haI ha0I).trans ?_
    rw [hw, div_le_div_iff₀ (by positivity) ht]
    nlinarith [abs_nonneg (a - a0)]
  have hV : |vF t a| ≤ 1 / 14 := by
    obtain ⟨h1, h2⟩ := vF_bounds ht ha haI.2
    rw [abs_of_nonneg h1]
    refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hVV : w / 7 ≤ |vF t a - vF t a0| := by
    have := vF_slope ht haI ha0I
    rw [hw]; convert this using 1; field_simp
  have hA1 : q - p = -(β - β0) * uF t a - β0 * (uF t a - uF t a0) := by
    simp only [p, q, uF]; ring
  have hA2 : r - 2 * q + p = -(β - β0) * vF t a - β0 * (vF t a - vF t a0) := by
    simp only [p, q, r, vF]; ring
  have hmain := elim_abs hβ0.le hw0 hU hUU hV hVV hA1 hA2
  have hsq := sq_diff_le p q r
  have hww : β0 ^ 2 * (a - a0) ^ 2 / t ^ 2 = β0 ^ 2 * w ^ 2 := by
    rw [hw, div_pow, sq_abs]; ring
  rw [hww]
  nlinarith

/-- **The same bound for the linear score combination** `x − y log(a₀+s) + z/(a₀+s)` (`ass:nlbeta`(ii)):
`y² + z²/t² ≤ 8000(g(t)² + g(4t)² + g(16t)²)`. -/
theorem key_real_lin_52t {a0 t x y z : ℝ} (ha0 : 0 ≤ a0) (ha0t : 14 * a0 ≤ t) (ht : 0 < t) :
    y ^ 2 + z ^ 2 / t ^ 2 ≤
      8000 * ((x - y * Real.log (a0 + t) + z / (a0 + t)) ^ 2 +
        (x - y * Real.log (a0 + 4 * t) + z / (a0 + 4 * t)) ^ 2 +
        (x - y * Real.log (a0 + 16 * t) + z / (a0 + 16 * t)) ^ 2) := by
  set p := x - y * Real.log (a0 + t) + z / (a0 + t)
  set q := x - y * Real.log (a0 + 4 * t) + z / (a0 + 4 * t)
  set r := x - y * Real.log (a0 + 16 * t) + z / (a0 + 16 * t)
  have ha0I : a0 ∈ Icc 0 t := ⟨ha0, by linarith⟩
  set w := |z| / t with hw
  have hw0 : 0 ≤ w := by positivity
  obtain ⟨hU1, -⟩ := uF_bounds ht ha0 ha0I.2
  have hU : 1 ≤ uF t a0 := by
    have : 3 * a0 / (4 * t) ≤ 3 / 56 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hl := Real.log_two_gt_d9
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  -- the derivative values
  have e1 : 0 < a0 + t := by linarith
  have e2 : 0 < a0 + 4 * t := by linarith
  have e3 : 0 < a0 + 16 * t := by linarith
  have hUD : |uD t a0| ≤ 1 / t := by
    rw [uD_eq ht ha0, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) ht]
    nlinarith
  have hV : |vF t a0| ≤ 1 / 14 := by
    obtain ⟨h1, h2⟩ := vF_bounds ht ha0 ha0I.2
    rw [abs_of_nonneg h1]
    refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hVD : 1 / (7 * t) ≤ vD t a0 := by
    rw [vD_eq ht ha0, div_le_div_iff₀ (by positivity) (by positivity)]
    have b1 : a0 + 16 * t ≤ 17 * t := by linarith
    have b2 : a0 + 4 * t ≤ 5 * t := by linarith
    have b3 : a0 + t ≤ 2 * t := by linarith
    have hP : (a0 + 16 * t) * (a0 + 4 * t) * (a0 + t) ≤ 170 * t ^ 3 := by
      have := mul_le_mul (mul_le_mul b1 b2 e2.le (by positivity)) b3 e1.le (by positivity)
      nlinarith
    have hq : 3 * t ≤ 4 * t - a0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : (0:ℝ) ≤ 63 * t ^ 2)]
  -- elimination with `B = 1`, `U₀ = U + z·uD`, `V₀ = V + z·vD`
  have hA1 : q - p = -y * uF t a0 - 1 * (uF t a0 - (uF t a0 + z * uD t a0)) := by
    simp only [p, q, uF, uD]; ring
  have hA2 : r - 2 * q + p = -y * vF t a0 - 1 * (vF t a0 - (vF t a0 + z * vD t a0)) := by
    simp only [p, q, r, vF, vD]; ring
  have hUU : |uF t a0 - (uF t a0 + z * uD t a0)| ≤ w := by
    rw [show uF t a0 - (uF t a0 + z * uD t a0) = -(z * uD t a0) by ring, abs_neg, abs_mul, hw]
    calc |z| * |uD t a0| ≤ |z| * (1 / t) := mul_le_mul_of_nonneg_left hUD (abs_nonneg z)
      _ = |z| / t := by ring
  have hVV : w / 7 ≤ |vF t a0 - (vF t a0 + z * vD t a0)| := by
    rw [show vF t a0 - (vF t a0 + z * vD t a0) = -(z * vD t a0) by ring, abs_neg, abs_mul, hw]
    have hvd0 : 0 ≤ vD t a0 := le_trans (by positivity) hVD
    rw [abs_of_nonneg hvd0]
    calc |z| / t / 7 = |z| * (1 / (7 * t)) := by field_simp
      _ ≤ |z| * vD t a0 := mul_le_mul_of_nonneg_left hVD (abs_nonneg z)
  have hmain := elim_abs zero_le_one hw0 hU hUU hV hVV hA1 hA2
  have hsq := sq_diff_le p q r
  have hww : z ^ 2 / t ^ 2 = w ^ 2 := by rw [hw, div_pow, sq_abs]
  rw [hww]
  nlinarith

end MLEJets.Bridge.MaternNlBetaR52t
