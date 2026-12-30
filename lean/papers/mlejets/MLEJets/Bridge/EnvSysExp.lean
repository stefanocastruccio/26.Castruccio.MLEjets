import MLEJets.TVSum

/-!
# Envelope systems for `c₀(e^{h} − 1)` from a logarithmic oscillation of `h`

Paper: `supp/part2.tex`, proof of `prop:nlkl`, (ID1) by (c): the field symbol is `r = c_τ + g`, `g = e^{v₀}(e^{s'} − 1)`,
and `lem:tv-sum` needs an envelope system `(m, o)` for `g`. Here `h = s'` has a *logarithmic* oscillation
`|h(ω) − h(k)| ≤ δ(1 + |log((1+|ω|)/(1+|k|))|)` with `δ` small (on the near region `δ ≍ |v₁| ≲ 1/L`), so
`e^{h(ω)}/e^{h(k)} ≤ e^{δ}(1+|ω−k|)^{δ}`, which the factor `(1+|ω−k|)^{d/2}` of (S1) absorbs when `4δ ≤ d`.

* `one_add_log_le_rpow`: `1 + log(1+x) ≤ (1 + 1/ε)(1+x)^ε`, `ε > 0`;
* `abs_log_ratio_le_one_of_near`: `|log((1+|ω|)/(1+|k|))| ≤ 1` when `|ω − k| ≤ |k|/2`;
* **`envSys_exp_transfer`** (general): from `|h| ≤ ℓ`, the logarithmic oscillation (`δ ≤ 1`, `4δ ≤ d`), a local
  Lipschitz bound `|h(ω) − h(k)| ≤ |ω − k|p(k)` on `K`, and comparability of `ℓ`, `p`, the triple
  `g' = c₀(e^{h} − 1)`, `m = e(1 + 4/d)|c₀|e^{|h|}(ℓ + δ)`, `o = e²|c₀|e^{|h|}p` is an envelope system with
  `C_* = e²max(C_p, 1)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.R1

open MeasureTheory

/-- `1 + log(1+x) ≤ (1 + 1/ε)(1+x)^ε` for `x ≥ 0`, `ε > 0`. -/
lemma one_add_log_le_rpow {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    1 + Real.log (1 + x) ≤ (1 + 1 / ε) * (1 + x) ^ ε := by
  have h1 : (0 : ℝ) < 1 + x := by linarith
  set z := (1 + x) ^ ε
  have hz1 : 1 ≤ z := Real.one_le_rpow (by linarith) hε.le
  have hlz : Real.log z = ε * Real.log (1 + x) := Real.log_rpow h1 ε
  have hl : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog : Real.log (1 + x) ≤ (z - 1) / ε := by
    rw [le_div_iff₀ hε]; linarith [mul_comm ε (Real.log (1 + x))]
  have : (z - 1) / ε ≤ z / ε := div_le_div_of_nonneg_right (by linarith) hε.le
  have e : (1 + 1 / ε) * z = z + z / ε := by ring
  rw [e]; linarith

section Exp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `|log((1+|ω|)/(1+|k|))| ≤ 1` on `|ω − k| ≤ |k|/2`. -/
lemma abs_log_ratio_le_one_of_near {ω k : V} (h : ‖ω - k‖ ≤ ‖k‖ / 2) :
    |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤ 1 := by
  have h1 := norm_le_insert' ω k
  have h2 := norm_le_insert' k ω
  rw [norm_sub_rev] at h2
  have hω : 0 < 1 + ‖ω‖ := by positivity
  have hk : 0 < 1 + ‖k‖ := by positivity
  have u1 : 1 + ‖ω‖ ≤ 2 * (1 + ‖k‖) := by linarith
  have u2 : 1 + ‖k‖ ≤ 2 * (1 + ‖ω‖) := by linarith
  have l1 := Real.log_le_log hω u1
  have l2 := Real.log_le_log hk u2
  rw [Real.log_mul (by norm_num) hk.ne'] at l1
  rw [Real.log_mul (by norm_num) hω.ne'] at l2
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  rw [abs_le, Real.log_div hω.ne' hk.ne']
  constructor <;> linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `|log((1+|ω|)/(1+|k|))| ≤ log(1+|ω − k|)`. -/
lemma abs_log_ratio_le_log' (ω k : V) :
    |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤ Real.log (1 + ‖ω - k‖) := by
  have hω : 0 < 1 + ‖ω‖ := by positivity
  have hk : 0 < 1 + ‖k‖ := by positivity
  have h1 : 1 + ‖ω‖ ≤ (1 + ‖k‖) * (1 + ‖ω - k‖) := by
    have := norm_le_insert' ω k; nlinarith [norm_nonneg k, norm_nonneg (ω - k)]
  have h2 : 1 + ‖k‖ ≤ (1 + ‖ω‖) * (1 + ‖ω - k‖) := by
    have := norm_le_insert' k ω
    rw [norm_sub_rev] at this
    nlinarith [norm_nonneg ω, norm_nonneg (ω - k)]
  rw [Real.log_div hω.ne' hk.ne', abs_le]
  have l1 := Real.log_le_log hω h1
  have l2 := Real.log_le_log hk h2
  rw [Real.log_mul hk.ne' (by positivity)] at l1
  rw [Real.log_mul hω.ne' (by positivity)] at l2
  constructor <;> linarith

/-- `|e^x − e^y| ≤ e^{|y|}e^{|x−y|}|x − y|`. -/
lemma abs_exp_sub_exp_le' (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ Real.exp |y| * Real.exp |x - y| * |x - y| := by
  have h1 : Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  rw [h1, abs_mul, abs_of_pos (Real.exp_pos y)]
  have h2 : |Real.exp (x - y) - 1| ≤ Real.exp |x - y| * |x - y| := by
    rcases le_total 0 (x - y) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.add_one_le_exp (x - y)])]
      have := Real.add_one_le_exp (-(x - y))
      have e : Real.exp (-(x - y)) * Real.exp (x - y) = 1 := by rw [← Real.exp_add]; simp
      have hp := Real.exp_pos (x - y)
      nlinarith
    · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h])]
      have := Real.add_one_le_exp (x - y)
      have : 1 ≤ Real.exp (-(x - y)) := Real.one_le_exp (by linarith)
      nlinarith
  have hy : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.2 (le_abs_self y)
  calc Real.exp y * |Real.exp (x - y) - 1| ≤ Real.exp |y| * (Real.exp |x - y| * |x - y|) :=
        mul_le_mul hy h2 (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

local notation "dV" => (Module.finrank ℝ V : ℝ)

/-- **Envelope system of `c₀(e^{h} − 1)`** (see the module docstring). -/
theorem envSys_exp_transfer (hdV : 0 < dV) {K : Set V} {h ℓ p : V → ℝ} {c₀ δ Cp : ℝ} (hCp0 : 0 < Cp)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδd : 4 * δ ≤ dV) (hℓ0 : ∀ ω, 0 ≤ ℓ ω) (hp0 : ∀ ω, 0 ≤ p ω)
    (hℓ : ∀ ω, |h ω| ≤ ℓ ω)
    (hℓc : ∀ ω k : V, ‖ω - k‖ ≤ ‖k‖ / 2 → Cp⁻¹ * ℓ k ≤ ℓ ω ∧ ℓ ω ≤ Cp * ℓ k)
    (hpc : ∀ ω k : V, ‖ω - k‖ ≤ ‖k‖ / 2 → Cp⁻¹ * p k ≤ p ω ∧ p ω ≤ Cp * p k)
    (hosc : ∀ ω k : V, |h ω - h k| ≤ δ * (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|))
    (hlip : ∀ k ∈ K, ∀ ω : V, ‖ω - k‖ ≤ ‖k‖ / 2 → |h ω - h k| ≤ ‖ω - k‖ * p k) :
    EnvSys K (fun ω => c₀ * (Real.exp (h ω) - 1))
      (fun ω => Real.exp 1 * (1 + 4 / dV) * |c₀| * Real.exp |h ω| * (ℓ ω + δ))
      (fun ω => Real.exp 2 * |c₀| * Real.exp |h ω| * p ω) (Real.exp 2 * max Cp 1) := by
  set Cm := Real.exp 1 * (1 + 4 / dV)
  have hCm1 : 1 ≤ Cm := by
    have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have : 1 ≤ 1 + 4 / dV := by have : 0 ≤ 4 / dV := by positivity
                                linarith
    nlinarith
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  set Cs := Real.exp 2 * max Cp 1
  have hCp1 : 1 ≤ max Cp 1 := le_max_right _ _
  -- near pairs: `|h ω − h k| ≤ 2`, so `e^{|h ω|} ≤ e²e^{|h k|}`
  have hnear : ∀ ω k : V, ‖ω - k‖ ≤ ‖k‖ / 2 → |h ω - h k| ≤ 2 := fun ω k hn => by
    have := hosc ω k
    have := abs_log_ratio_le_one_of_near hn
    nlinarith [abs_nonneg (Real.log ((1 + ‖ω‖) / (1 + ‖k‖)))]
  have hexp : ∀ ω k : V, ‖ω - k‖ ≤ ‖k‖ / 2 → Real.exp |h ω| ≤ Real.exp 2 * Real.exp |h k| := fun ω k hn => by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have := abs_sub_abs_le_abs_sub (h ω) (h k); linarith [hnear ω k hn]
  have hexp' : ∀ ω k : V, ‖ω - k‖ ≤ ‖k‖ / 2 → Real.exp |h k| ≤ Real.exp 2 * Real.exp |h ω| := fun ω k hn => by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have := abs_sub_abs_le_abs_sub (h k) (h ω); rw [abs_sub_comm] at this; linarith [hnear ω k hn]
  have hc0 : 0 ≤ |c₀| := abs_nonneg _
  -- generic comparability for `F(ω) = A e^{|h ω|} q(ω)`
  have hcomp : ∀ (A : ℝ) (q : V → ℝ), 0 ≤ A → (∀ ω, 0 ≤ q ω) →
      (∀ ω k : V, ‖ω - k‖ ≤ ‖k‖ / 2 → q ω ≤ max Cp 1 * q k ∧ q k ≤ max Cp 1 * q ω) →
      ∀ ω k : V, ‖ω - k‖ ≤ ‖k‖ / 2 →
        Cs⁻¹ * (A * Real.exp |h k| * q k) ≤ A * Real.exp |h ω| * q ω ∧
          A * Real.exp |h ω| * q ω ≤ Cs * (A * Real.exp |h k| * q k) := by
    intro A q hA hq hqc ω k hn
    obtain ⟨q1, q2⟩ := hqc ω k hn
    have e1 := hexp ω k hn
    have e2 := hexp' ω k hn
    have hCs : 0 < Cs := by positivity
    have up : ∀ ω k : V, Real.exp |h ω| ≤ Real.exp 2 * Real.exp |h k| → q ω ≤ max Cp 1 * q k →
        A * Real.exp |h ω| * q ω ≤ Cs * (A * Real.exp |h k| * q k) := fun ω k ea qa => by
      calc A * Real.exp |h ω| * q ω ≤ A * (Real.exp 2 * Real.exp |h k|) * (max Cp 1 * q k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ea hA) qa (hq ω) (by positivity)
        _ = Cs * (A * Real.exp |h k| * q k) := by simp only [Cs]; ring
    refine ⟨?_, up ω k e1 q1⟩
    rw [inv_mul_le_iff₀ hCs]
    exact up k ω e2 q2
  have hℓc' : ∀ ω k : V, ‖ω - k‖ ≤ ‖k‖ / 2 → ℓ ω + δ ≤ max Cp 1 * (ℓ k + δ) ∧
      ℓ k + δ ≤ max Cp 1 * (ℓ ω + δ) := fun ω k hn => by
    obtain ⟨l1, l2⟩ := hℓc ω k hn
    have hk := hℓ0 k; have hω := hℓ0 ω
    have l1' : ℓ k ≤ Cp * ℓ ω := by rw [inv_mul_le_iff₀ hCp0] at l1; exact l1
    constructor
    · nlinarith [le_max_left Cp 1, le_max_right Cp 1]
    · nlinarith [le_max_left Cp 1, le_max_right Cp 1]
  have hpc' : ∀ ω k : V, ‖ω - k‖ ≤ ‖k‖ / 2 → p ω ≤ max Cp 1 * p k ∧ p k ≤ max Cp 1 * p ω := fun ω k hn => by
    obtain ⟨l1, l2⟩ := hpc ω k hn
    have hk := hp0 k; have hω := hp0 ω
    have l1' : p k ≤ Cp * p ω := by rw [inv_mul_le_iff₀ hCp0] at l1; exact l1
    constructor
    · nlinarith [le_max_left Cp 1, le_max_right Cp 1]
    · nlinarith [le_max_left Cp 1, le_max_right Cp 1]
  refine ⟨fun ω => by have := hℓ0 ω; positivity, fun ω => by have := hp0 ω; positivity, fun ω k hn => ?_,
    fun ω k hn => ?_, fun ω _ => ?_, fun k _ ω => ?_, fun k hk ω hn => ?_⟩
  · have := hcomp (Cm * |c₀|) (fun ω => ℓ ω + δ) (by positivity) (fun ω => by have := hℓ0 ω; linarith) hℓc' ω k hn
    simpa only [Cm, mul_assoc] using this
  · have := hcomp (Real.exp 2 * |c₀|) p (by positivity) hp0 hpc' ω k hn
    simpa only [mul_assoc] using this
  · -- (S1a)
    have h1 : |Real.exp (h ω) - 1| ≤ Real.exp |h ω| * |h ω| := by
      have := abs_exp_sub_exp_le' (h ω) 0
      simpa using this
    rw [abs_mul]
    calc |c₀| * |Real.exp (h ω) - 1| ≤ |c₀| * (Real.exp |h ω| * ℓ ω) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hℓ ω) (Real.exp_pos _).le)) hc0
      _ ≤ Cm * |c₀| * Real.exp |h ω| * (ℓ ω + δ) := by
          have := hℓ0 ω
          have hE := (Real.exp_pos |h ω|).le
          have : |c₀| * Real.exp |h ω| * ℓ ω ≤ |c₀| * Real.exp |h ω| * (ℓ ω + δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have : |c₀| * Real.exp |h ω| * (ℓ ω + δ) ≤ Cm * (|c₀| * Real.exp |h ω| * (ℓ ω + δ)) :=
            le_mul_of_one_le_left (by positivity) hCm1
          nlinarith
  · -- (S1b)
    set x := ‖ω - k‖
    have hx : 0 ≤ x := norm_nonneg _
    have hy := abs_log_ratio_le_log' ω k
    have hos := hosc ω k
    have hD : |h ω - h k| ≤ δ * (1 + Real.log (1 + x)) :=
      hos.trans (mul_le_mul_of_nonneg_left (by linarith) hδ0)
    have hl0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    have hE : Real.exp |h ω - h k| ≤ Real.exp 1 * (1 + x) ^ δ := by
      rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    have hlog := one_add_log_le_rpow hx (show 0 < dV / 4 by positivity)
    have hpow : (1 + x) ^ δ * (1 + x) ^ (dV / 4) ≤ (1 + x) ^ (dV / 2) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hmain := abs_exp_sub_exp_le' (h ω) (h k)
    have e1 : c₀ * (Real.exp (h ω) - 1) - c₀ * (Real.exp (h k) - 1) = c₀ * (Real.exp (h ω) - Real.exp (h k)) := by
      ring
    rw [e1, abs_mul]
    have hq : 1 + 1 / (dV / 4) = 1 + 4 / dV := by field_simp
    rw [hq] at hlog
    have hc4 : 0 ≤ 1 + 4 / dV := by positivity
    have step : |Real.exp (h ω) - Real.exp (h k)| ≤
        Real.exp |h k| * (Real.exp 1 * (1 + 4 / dV) * δ) * (1 + x) ^ (dV / 2) := by
      refine hmain.trans ?_
      have hδx : |h ω - h k| ≤ δ * ((1 + 4 / dV) * (1 + x) ^ (dV / 4)) :=
        hD.trans (mul_le_mul_of_nonneg_left hlog hδ0)
      calc Real.exp |h k| * Real.exp |h ω - h k| * |h ω - h k|
          ≤ Real.exp |h k| * (Real.exp 1 * (1 + x) ^ δ) * (δ * ((1 + 4 / dV) * (1 + x) ^ (dV / 4))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le) hδx (abs_nonneg _) (by positivity)
        _ = Real.exp |h k| * (Real.exp 1 * (1 + 4 / dV) * δ) * ((1 + x) ^ δ * (1 + x) ^ (dV / 4)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hk0 := hℓ0 k
    calc |c₀| * |Real.exp (h ω) - Real.exp (h k)|
        ≤ |c₀| * (Real.exp |h k| * (Real.exp 1 * (1 + 4 / dV) * δ) * (1 + x) ^ (dV / 2)) :=
          mul_le_mul_of_nonneg_left step hc0
      _ = (1 + x) ^ (dV / 2) * (Cm * |c₀| * Real.exp |h k| * δ) := by simp only [Cm]; ring
      _ ≤ (1 + x) ^ (dV / 2) * (Cm * |c₀| * Real.exp |h k| * (ℓ k + δ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ?_
          positivity
  · -- (S2)
    have hmain := abs_exp_sub_exp_le' (h ω) (h k)
    have e1 : c₀ * (Real.exp (h ω) - 1) - c₀ * (Real.exp (h k) - 1) = c₀ * (Real.exp (h ω) - Real.exp (h k)) := by
      ring
    rw [e1, abs_mul]
    have hE : Real.exp |h ω - h k| ≤ Real.exp 2 := Real.exp_le_exp.2 (hnear ω k hn)
    have hl := hlip k hk ω hn
    calc |c₀| * |Real.exp (h ω) - Real.exp (h k)|
        ≤ |c₀| * (Real.exp |h k| * Real.exp 2 * (‖ω - k‖ * p k)) := by
          refine mul_le_mul_of_nonneg_left (hmain.trans ?_) hc0
          exact mul_le_mul (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le) hl (abs_nonneg _) (by positivity)
      _ = ‖ω - k‖ * (Real.exp 2 * |c₀| * Real.exp |h k| * p k) := by ring

end Exp

end GaussianLean.R1
