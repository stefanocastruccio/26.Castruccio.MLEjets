import MLEJets.NlBetaLowerAsymp
import MLEJets.NlBetaMaternCorr
import MLEJets.NlBetaMaternEnv
import MLEJets.Bridge.EnvSysExp

/-!
# Toward the field lower bound of `prop:nlkl`: the logarithmic oscillation of `e^{s} − 1` for `v₁ ≥ 0`

Paper: `supp/part2.tex`, proof of `prop:nlkl`, (ID1) by (c). The Rayleigh clause of Construction 2
(`constr2_mixed_concrete`) is available for symbols with a logarithmic oscillation
`|g(ω) − g(k)| ≤ 2B W_k(ω)^{1/2}`, `W_k = logW k`. For the field symbol `g = e^{s} − 1`,
`s = v₀ + v₁(2L − log(a+|ω|²))`:

* if `v₁ ≥ 0`, `s ≤ S = v₀ + v₁(2L − log a)` everywhere, and `|e^x − e^y| ≤ e^{max}|x − y|` gives
  **`link_expm1_logOsc`**: `|g(ω) − g(k)| ≤ 2(e^S v₁ C_a)W_k(ω)^{1/2}` (`C_a = maternCa a`, from `maternLa_abs_le`
  at scale `1+|k|`). So on `v₁ ≥ 0` the existing clause applies, with `B = O(v₁)`.
* if `v₁ < 0`, `e^{s}` grows like `|ω|^{2|v₁|}` and no bound by `B W_k^{1/2}` holds globally; the clause needs the
  power-weighted closeness `∫((1+|ω|)/(1+|k|))^{2a}f₀|p_k − q_k|² ≤ Cε^{2b'}f₀(k)` (`quclose_a_tv_power` applied
  to `(1+|ω|)^{2a}f₀`, exponent `b' = β₀ − a`), not yet assembled into a Construction 2 clause.

* `abs_exp_sub_exp_le`: `|e^x − e^y| ≤ e^{max(x,y)}|x − y|`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Set MLEJets.QuClose GaussianLean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `|e^x − e^y| ≤ e^{max(x,y)}|x − y|`. -/
lemma abs_exp_sub_exp_le (x y : ℝ) : |Real.exp x - Real.exp y| ≤ Real.exp (max x y) * |x - y| := by
  have key : ∀ x y : ℝ, y ≤ x → |Real.exp x - Real.exp y| ≤ Real.exp x * |x - y| := fun x y h => by
    have h1 : Real.exp y = Real.exp x * Real.exp (y - x) := by rw [← Real.exp_add]; ring_nf
    have h2 := Real.add_one_le_exp (y - x)
    have h3 : Real.exp y ≤ Real.exp x := Real.exp_le_exp.2 h
    rw [abs_of_nonneg (sub_nonneg.2 h3), abs_of_nonneg (sub_nonneg.2 h), h1]
    have := Real.exp_pos x
    nlinarith
  rcases le_total y x with h | h
  · rw [max_eq_left h]; exact key x y h
  · rw [max_eq_right h, abs_sub_comm, abs_sub_comm x y]; exact key y x h

/-- `|log(a+|ω|²) − log(a+|k|²)| ≤ 2C_a W_k(ω)^{1/2}`. -/
lemma log_sq_osc {a : ℝ} (ha : 0 < a) (k ω : E) :
    |Real.log (a + ‖ω‖ ^ 2) - Real.log (a + ‖k‖ ^ 2)| ≤ 2 * maternCa a * Real.sqrt (logW k ω) := by
  have hK : 0 < 1 + ‖k‖ := by positivity
  have h1 := maternLa_abs_le (d := d) ha hK ω
  have h2 := maternLa_abs_le (d := d) ha hK k
  have hw : lamE (1 + ‖k‖)⁻¹ ω = Real.sqrt (logW k ω) := by
    rw [lamE_inv_eq, NlBeta.sqrt_logW_eq]
  have hk1 : lamE (1 + ‖k‖)⁻¹ k = 1 := by
    rw [lamE_inv_eq, div_self hK.ne', Real.log_one, abs_zero, add_zero]
  rw [hw] at h1
  rw [hk1, mul_one] at h2
  have hs1 : 1 ≤ Real.sqrt (logW k ω) := by rw [NlBeta.sqrt_logW_eq]; linarith [abs_nonneg (Real.log ((1 + ‖ω‖) / (1 + ‖k‖)))]
  have hCa : 0 ≤ maternCa a := by
    have := abs_nonneg (maternLa a (1 + ‖k‖) k); linarith
  unfold maternLa at h1 h2
  have hpa : ∀ z : E, 0 < a + ‖z‖ ^ 2 := fun z => by positivity
  rw [Real.log_div (hpa ω).ne' (by positivity), abs_neg] at h1
  rw [Real.log_div (hpa k).ne' (by positivity), abs_neg] at h2
  have e : Real.log (a + ‖ω‖ ^ 2) - Real.log (a + ‖k‖ ^ 2) =
      (Real.log (a + ‖ω‖ ^ 2) - Real.log ((1 + ‖k‖) ^ 2)) - (Real.log (a + ‖k‖ ^ 2) - Real.log ((1 + ‖k‖) ^ 2)) := by
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  nlinarith

/-- **The logarithmic oscillation of the field symbol `e^{s} − 1` for `v₁ ≥ 0`**: with
`s(ω) = v₀ + v₁(2L − log(a+|ω|²))` and `S = v₀ + v₁(2L − log a)`,
`|(e^{s(ω)} − 1) − (e^{s(k)} − 1)| ≤ 2(e^S v₁ C_a)W_k(ω)^{1/2}`. -/
theorem link_expm1_logOsc {a : ℝ} (ha : 0 < a) {v0 v1 Ln : ℝ} (hv1 : 0 ≤ v1) (k ω : E) :
    |(Real.exp (v0 + v1 * (2 * Ln - Real.log (a + ‖ω‖ ^ 2))) - 1) -
        (Real.exp (v0 + v1 * (2 * Ln - Real.log (a + ‖k‖ ^ 2))) - 1)| ≤
      2 * (Real.exp (v0 + v1 * (2 * Ln - Real.log a)) * v1 * maternCa a) * Real.sqrt (logW k ω) := by
  set S := v0 + v1 * (2 * Ln - Real.log a)
  have hle : ∀ z : E, v0 + v1 * (2 * Ln - Real.log (a + ‖z‖ ^ 2)) ≤ S := fun z => by
    have : Real.log a ≤ Real.log (a + ‖z‖ ^ 2) := Real.log_le_log ha (le_add_of_nonneg_right (by positivity))
    simp only [S]; nlinarith
  rw [sub_sub_sub_cancel_right]
  refine (abs_exp_sub_exp_le _ _).trans ?_
  have hm : Real.exp (max (v0 + v1 * (2 * Ln - Real.log (a + ‖ω‖ ^ 2)))
      (v0 + v1 * (2 * Ln - Real.log (a + ‖k‖ ^ 2)))) ≤ Real.exp S :=
    Real.exp_le_exp.2 (max_le (hle ω) (hle k))
  have hd : |v0 + v1 * (2 * Ln - Real.log (a + ‖ω‖ ^ 2)) - (v0 + v1 * (2 * Ln - Real.log (a + ‖k‖ ^ 2)))| ≤
      v1 * (2 * maternCa a * Real.sqrt (logW k ω)) := by
    have e : v0 + v1 * (2 * Ln - Real.log (a + ‖ω‖ ^ 2)) - (v0 + v1 * (2 * Ln - Real.log (a + ‖k‖ ^ 2))) =
        -(v1 * (Real.log (a + ‖ω‖ ^ 2) - Real.log (a + ‖k‖ ^ 2))) := by ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg hv1]
    exact mul_le_mul_of_nonneg_left (log_sq_osc ha k ω) hv1
  calc Real.exp (max _ _) * |_| ≤ Real.exp S * (v1 * (2 * maternCa a * Real.sqrt (logW k ω))) :=
        mul_le_mul hm hd (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- **The envelope system of the field symbol** `g' = e^{v₀}(e^{s'} − 1)`, `s' = v₁(2 log N − log(a+|ω|²))`
(`= v₁L_a` at scale `N`), for `2C_a|v₁| ≤ 1` and `8C_a|v₁| ≤ d` (`envSys_exp_transfer` with `maternLa_envSys` and
`log_sq_osc`); with `c = e^{v₀} − 1`, `c + g' = e^{s} − 1`. -/
theorem link_expm1_envSys (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) {N : ℝ} (hN : 0 < N) (v0 v1 : ℝ)
    (hv1 : 2 * maternCa a * |v1| ≤ 1) (hv1d : 4 * (2 * maternCa a * |v1|) ≤ d) (S : Set E) :
    GaussianLean.R1.EnvSys S (fun ω => Real.exp v0 * (Real.exp (v1 * maternLa a N ω) - 1))
      (fun ω => Real.exp 1 * (1 + 4 / (d : ℝ)) * |Real.exp v0| * Real.exp |v1 * maternLa a N ω| *
        (4 * maternCa a * |v1| * lamE N⁻¹ ω + 2 * maternCa a * |v1|))
      (fun ω => Real.exp 2 * |Real.exp v0| * Real.exp |v1 * maternLa a N ω| * ((15 + 2 / a) * |v1| * (1 + ‖ω‖)⁻¹))
      (Real.exp 2 * max 2 1) := by
  have henv := maternLa_envSys hd ha hN v1 S
  have hfr : (Module.finrank ℝ E : ℝ) = d := by simp
  have hCa : 0 ≤ maternCa a := by
    have := abs_nonneg (maternLa (d := d) a N 0)
    have := maternLa_abs_le (d := d) ha hN 0
    have := one_le_lamE N⁻¹ (0 : E)
    nlinarith
  have H := GaussianLean.R1.envSys_exp_transfer (K := S) (h := fun ω : E => v1 * maternLa a N ω)
    (ℓ := fun ω => 4 * maternCa a * |v1| * lamE N⁻¹ ω) (p := fun ω => (15 + 2 / a) * |v1| * (1 + ‖ω‖)⁻¹)
    (c₀ := Real.exp v0) (δ := 2 * maternCa a * |v1|) (Cp := 2) (by rw [hfr]; exact_mod_cast hd) two_pos
    (by positivity) hv1 (by rw [hfr]; exact hv1d) henv.m_nonneg henv.o_nonneg ?_ henv.m_comp henv.o_comp ?_
    (fun k hk ω hn => henv.s2 k hk ω hn)
  · rw [hfr] at H; exact H
  · intro ω
    have h1 := maternLa_abs_le (d := d) ha hN ω
    have hl := one_le_lamE N⁻¹ ω
    rw [abs_mul]
    have : |v1| * |maternLa a N ω| ≤ |v1| * (maternCa a * lamE N⁻¹ ω) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    nlinarith [abs_nonneg v1, mul_nonneg (mul_nonneg hCa (abs_nonneg v1)) (zero_le_one.trans hl)]
  · intro ω k
    have h := log_sq_osc (d := d) ha k ω
    rw [NlBeta.sqrt_logW_eq] at h
    have e : v1 * maternLa a N ω - v1 * maternLa a N k =
        -(v1 * (Real.log (a + ‖ω‖ ^ 2) - Real.log (a + ‖k‖ ^ 2))) := by
      unfold maternLa
      rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]
      ring
    rw [e, abs_neg, abs_mul]
    calc |v1| * |Real.log (a + ‖ω‖ ^ 2) - Real.log (a + ‖k‖ ^ 2)|
        ≤ |v1| * (2 * maternCa a * (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|)) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring

end MLEJets.NlBeta
