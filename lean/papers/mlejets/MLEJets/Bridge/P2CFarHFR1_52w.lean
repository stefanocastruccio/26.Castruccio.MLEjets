import MLEJets.Bridge.P2CRawFR1_51m
import MLEJets.Bridge.P2CNuisTailPieces_52j

/-!
# `cor:far`(c) over `Θ × H` for `affModelK`: the family in the range coordinate, (FR1)

Paper: `supp/tool_far.tex`, `sec:far-brackets` (`lem:far-brackets`(i), `lem:nlbrackets`) on the raw parameter set
`𝒫 = Θ × H × S` (`supp/part2.tex` l.536–539, l.625–629), for the affine-link Matérn family of `thm:part2`(c).

The nuisance `η` enters the covariance only through the range `a(η)`. On `{Δ₁u₁ ≥ −h}`,
`Σₙ(u,η) = Σ[f_{φ(u,η)}] + φ₂(u)I` with the FOUR-parameter family
`f_p(ω) = e^{τ₀+p₀+2Lₙp₁}(p₃+|ω|²)^{-(β₀+p₁)}`, `φ(u,η) = (raw τ, raw β, σ_ε², a(η))`. Its log-score is bounded by
`Mₙ(1+log(1+|ω|))` on `{−h ≤ p₁, β₀+p₁ ≤ B_ν, a₋ ≤ p₃ ≤ a₊}` (the `p₃`-score is `−(β₀+p₁)/(p₃+|ω|²)`), so
`farFR1_noisy` gives the cover by cubes in `(raw θ, a(η))` with brackets of size `δ = C'ρ log n` (the cells in
`a(η)` have width `ρ`, as in the paper).

* `fH_52w`, `phiH_52w`, `MH_52w`, `C4H_52w`;
* `affK_farCov_Sig_fH_52w` (the covariance at any `η` in the four-parameter family);
* `log_fH_52w`, `fH_hasFDerivWithinAt_52w`, `fH_score_le_52w`, `fH_le_pow_52w`;
* **`affK_farFR1_H_52w`** ((FR1) on any far set in `Θ × H`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge MLEJets.FarBlocks
open scoped Matrix

variable {d : ℕ} {r : ℕ}

/-- **The four-parameter family**: `f_p(ω) = e^{τ₀+p₀+2Lₙp₁}(p₃+|ω|²)^{-(β₀+p₁)}`. -/
def fH_52w (τ0 β0 : ℝ) (L : ℕ → ℝ) (n : ℕ) (p : Fin 4 → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (τ0 + p 0 + 2 * L n * p 1) * Part1Lower.maternDens (p 3) (β0 + p 1) ω

/-- The parameter of `(u, η)`: `(raw τ, raw β, σ_ε², a(η))`. -/
def phiH_52w (a : P2Vec r → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (n : ℕ)
    (θ : (Fin (2 + 1) → ℝ) × P2Vec r) : Fin 4 → ℝ :=
  ![affRaw Δ σ0sq n θ.1 0, affRaw Δ σ0sq n θ.1 1, affRaw Δ σ0sq n θ.1 2, a θ.2]

/-- The log-score constant `Mₙ = 2|Lₙ| + |log a₋| + log max(a₊,1) + B_ν/a₋ + 3`. -/
def MH_52w (L : ℕ → ℝ) (n : ℕ) (alo ahi Bν : ℝ) : ℝ :=
  2 * |L n| + |Real.log alo| + Real.log (max ahi 1) + Bν / alo + 3

/-- The bracket constant `C₄ = 4Mₙ/2` of `farFR1_noisy` (`q = 4`). -/
def C4H_52w (L : ℕ → ℝ) (n : ℕ) (alo ahi Bν : ℝ) : ℝ := ((4 : ℕ) : ℝ) * MH_52w L n alo ahi Bν / 2

lemma phiH_52w_apply (a : P2Vec r → ℝ) (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (n : ℕ)
    (θ : (Fin (2 + 1) → ℝ) × P2Vec r) :
    phiH_52w a Δ σ0sq n θ 0 = affRaw Δ σ0sq n θ.1 0 ∧ phiH_52w a Δ σ0sq n θ 1 = affRaw Δ σ0sq n θ.1 1 ∧
      phiH_52w a Δ σ0sq n θ 2 = affRaw Δ σ0sq n θ.1 2 ∧ phiH_52w a Δ σ0sq n θ 3 = a θ.2 := by
  simp [phiH_52w]

lemma fH_pos_52w (τ0 β0 : ℝ) (L : ℕ → ℝ) (n : ℕ) {p : Fin 4 → ℝ} (hp : 0 < p 3) (ω : EuclideanSpace ℝ (Fin d)) :
    0 < fH_52w τ0 β0 L n p ω :=
  mul_pos (Real.exp_pos _) (Part1Lower.maternDens_pos hp _ ω)

/-- `log f_p(ω) = τ₀ + p₀ + 2Lₙp₁ − (β₀+p₁)log(p₃+|ω|²)` for `p₃ > 0`. -/
lemma log_fH_52w (τ0 β0 : ℝ) (L : ℕ → ℝ) (n : ℕ) {p : Fin 4 → ℝ} (hp : 0 < p 3) (ω : EuclideanSpace ℝ (Fin d)) :
    Real.log (fH_52w τ0 β0 L n p ω) =
      τ0 + p 0 + 2 * L n * p 1 - (β0 + p 1) * Real.log (p 3 + ‖ω‖ ^ 2) := by
  have hy : 0 < p 3 + ‖ω‖ ^ 2 := by positivity
  unfold fH_52w Part1Lower.maternDens
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hy _).ne', Real.log_exp, Real.log_rpow hy]
  ring

/-- `f_p(ω) = exp(τ₀ + p₀ + 2Lₙp₁ − (β₀+p₁)log(p₃+|ω|²))`. -/
lemma fH_eq_exp_52w (τ0 β0 : ℝ) (L : ℕ → ℝ) (n : ℕ) {p : Fin 4 → ℝ} (hp : 0 < p 3) (ω : EuclideanSpace ℝ (Fin d)) :
    fH_52w τ0 β0 L n p ω = Real.exp (τ0 + p 0 + 2 * L n * p 1 - (β0 + p 1) * Real.log (p 3 + ‖ω‖ ^ 2)) := by
  rw [← log_fH_52w τ0 β0 L n hp ω, Real.exp_log (fH_pos_52w τ0 β0 L n hp ω)]

/-- The range coordinate clamped below at `a₋` (only used to have a positive family off the parameter set). -/
def clampH_52w (alo : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ := Function.update p 3 (max (p 3) alo)

lemma clampH_eq_52w {alo : ℝ} {p : Fin 4 → ℝ} (h : alo ≤ p 3) : clampH_52w alo p = p := by
  unfold clampH_52w
  rw [max_eq_left h]
  exact Function.update_eq_self 3 p

lemma clampH_pos_52w {alo : ℝ} (halo : 0 < alo) (p : Fin 4 → ℝ) : 0 < clampH_52w alo p 3 := by
  unfold clampH_52w
  rw [Function.update_self]
  exact lt_of_lt_of_le halo (le_max_right _ _)

variable (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`affModelK`'s covariance at ANY nuisance value in the four-parameter family**: on `Δ₁u₁ ≥ −h`,
`Σₙ(u,η) = Σ[f_{φ(u,η)}] + φ₂(u)I`. -/
theorem affK_farCov_Sig_fH_52w (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (u : Fin (2 + 1) → ℝ) (η : P2Vec r)
    (hu : -(Wq.h) ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 1 * u 1) :
    @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n u η)
      (specCov volume (xd n) (fH_52w τ0 β0 L n
          (phiH_52w a ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n (u, η))) +
        (affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n u 2) • 1) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  show specCov volume (xd n) (fun ω => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n (WithLp.toLp 2 u) η ω) +
      (σ0sq * Real.exp (Δ n (Fin.last 2) * u (Fin.last 2) / σ0sq)) • 1 = _
  congr 2
  funext ω
  rw [affF_eq_exp_52j a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n u η hu ω]
  have h3 : 0 < phiH_52w a Δ σ0sq n (u, η) 3 := by simp [phiH_52w]; exact ha η
  rw [fH_eq_exp_52w τ0 β0 L n h3 ω]
  congr 1

/-- The `p`-derivative of `log f_p(ω)`. -/
def fHScore_52w (β0 : ℝ) (L : ℕ → ℝ) (n : ℕ) (ω : EuclideanSpace ℝ (Fin d)) (y : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
    (2 * L n) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 -
    ((β0 + y 1) • ((y 3 + ‖ω‖ ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) +
      Real.log (y 3 + ‖ω‖ ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)

lemma fH_hasFDerivAt_aux_52w (β0 : ℝ) (L : ℕ → ℝ) (n : ℕ) (ω : EuclideanSpace ℝ (Fin d)) {y : Fin 4 → ℝ}
    (hy : 0 < y 3) :
    HasFDerivAt (fun p : Fin 4 → ℝ => τ0 + p 0 + 2 * L n * p 1 - (β0 + p 1) * Real.log (p 3 + ‖ω‖ ^ 2))
      (fHScore_52w β0 L n ω y) y := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt (x := y)
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt (x := y)
  have h3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt (x := y)
  have hy' : (fun p : Fin 4 → ℝ => p 3 + ‖ω‖ ^ 2) y ≠ 0 := by
    show y 3 + ‖ω‖ ^ 2 ≠ 0
    positivity
  have hlog := (h3.add_const (‖ω‖ ^ 2)).log hy'
  have hmul := (h1.const_add β0).mul hlog
  have hall := ((h0.const_add τ0).add (h1.const_mul (2 * L n))).sub hmul
  convert hall using 1
  · funext p; simp
  · simp only [fHScore_52w]
    simp

/-- **The log-score of the four-parameter family on `U`**, as `HasFDerivWithinAt`. -/
lemma fH_hasFDerivWithinAt_52w (β0 : ℝ) (L : ℕ → ℝ) (n : ℕ) (ω : EuclideanSpace ℝ (Fin d))
    {U : Set (Fin 4 → ℝ)} (hU : ∀ p ∈ U, 0 < p 3) {y : Fin 4 → ℝ} (hy : y ∈ U) :
    HasFDerivWithinAt (fun p => Real.log (fH_52w τ0 β0 L n p ω)) (fHScore_52w β0 L n ω y) U y := by
  refine (fH_hasFDerivAt_aux_52w τ0 β0 L n ω (hU y hy)).hasFDerivWithinAt.congr (fun p hp => ?_) ?_
  · exact log_fH_52w τ0 β0 L n (hU p hp) ω
  · exact log_fH_52w τ0 β0 L n (hU y hy) ω

/-- `|log(y₃+|ω|²)| ≤ |log a₋| + log max(a₊,1) + log 2 + 2log(1+|ω|)` for `a₋ ≤ y₃ ≤ a₊`. -/
lemma abs_log_range_le_52w {alo ahi y3 : ℝ} (halo : 0 < alo) (h1 : alo ≤ y3) (h2 : y3 ≤ ahi)
    (ω : EuclideanSpace ℝ (Fin d)) :
    |Real.log (y3 + ‖ω‖ ^ 2)| ≤ |Real.log alo| + Real.log (max ahi 1) + Real.log 2 + 2 * Real.log (1 + ‖ω‖) := by
  have hy0 : 0 < y3 := lt_of_lt_of_le halo h1
  have hpos : 0 < y3 + ‖ω‖ ^ 2 := by positivity
  have hl1 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  have hm1 : 0 ≤ Real.log (max ahi 1) := Real.log_nonneg (le_max_right _ _)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor
  · have := Real.log_le_log halo (by nlinarith [sq_nonneg ‖ω‖] : alo ≤ y3 + ‖ω‖ ^ 2)
    have := neg_abs_le (Real.log alo)
    linarith
  · have hmax : y3 + ‖ω‖ ^ 2 ≤ 2 * max ahi 1 * (1 + ‖ω‖) ^ 2 := by
      have h1' := le_max_left ahi 1
      have h2' := le_max_right ahi 1
      nlinarith [norm_nonneg ω, sq_nonneg ‖ω‖]
    have hm0 : 0 < max ahi 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have := Real.log_le_log hpos hmax
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hm0.ne',
      Real.log_pow] at this
    push_cast at this
    have := abs_nonneg (Real.log alo)
    linarith

/-- **The log-score bound**: `|∂_{p_a} log f_p(ω)| ≤ Mₙ(1+log(1+|ω|))` for `0 ≤ β₀+y₁ ≤ B_ν`, `a₋ ≤ y₃ ≤ a₊`. -/
lemma fH_score_le_52w (β0 : ℝ) (L : ℕ → ℝ) (n : ℕ) (ω : EuclideanSpace ℝ (Fin d)) {alo ahi Bν : ℝ}
    (halo : 0 < alo) {y : Fin 4 → ℝ} (hy1 : 0 ≤ β0 + y 1) (hy1' : β0 + y 1 ≤ Bν) (hy3 : alo ≤ y 3)
    (hy3' : y 3 ≤ ahi) (j : Fin 4) :
    |fHScore_52w β0 L n ω y (Pi.single j 1)| ≤ MH_52w L n alo ahi Bν * (1 + Real.log (1 + ‖ω‖)) := by
  have hl1 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  have hm1 : 0 ≤ Real.log (max ahi 1) := Real.log_nonneg (le_max_right _ _)
  have hy0 : 0 < y 3 := lt_of_lt_of_le halo hy3
  have hpos : 0 < y 3 + ‖ω‖ ^ 2 := by positivity
  have hBν : 0 ≤ Bν := hy1.trans hy1'
  have hBa : 0 ≤ Bν / alo := div_nonneg hBν halo.le
  have hM3 : 3 ≤ MH_52w L n alo ahi Bν := by
    unfold MH_52w; have := abs_nonneg (L n); have := abs_nonneg (Real.log alo); linarith
  have hMX : MH_52w L n alo ahi Bν ≤ MH_52w L n alo ahi Bν * (1 + Real.log (1 + ‖ω‖)) := by
    have : 0 ≤ MH_52w L n alo ahi Bν * Real.log (1 + ‖ω‖) := mul_nonneg (by linarith) hl1
    nlinarith
  fin_cases j
  · simp [fHScore_52w]; linarith
  · have key : fHScore_52w β0 L n ω y (Pi.single 1 1) = 2 * L n - Real.log (y 3 + ‖ω‖ ^ 2) := by
      simp [fHScore_52w]
    show |fHScore_52w β0 L n ω y (Pi.single 1 1)| ≤ _
    rw [key]
    have hlog := abs_log_range_le_52w halo hy3 hy3' ω
    have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
    calc |2 * L n - Real.log (y 3 + ‖ω‖ ^ 2)| ≤ |2 * L n| + |Real.log (y 3 + ‖ω‖ ^ 2)| := abs_sub _ _
      _ ≤ 2 * |L n| + (|Real.log alo| + Real.log (max ahi 1) + Real.log 2 + 2 * Real.log (1 + ‖ω‖)) := by
          rw [abs_mul, abs_two]; linarith
      _ ≤ MH_52w L n alo ahi Bν * (1 + Real.log (1 + ‖ω‖)) := by
          unfold MH_52w
          have : 0 ≤ (2 * |L n| + |Real.log alo| + Real.log (max ahi 1) + Bν / alo + 1) * Real.log (1 + ‖ω‖) :=
            mul_nonneg (by positivity) hl1
          nlinarith
  · simp [fHScore_52w]; nlinarith
  · have key : fHScore_52w β0 L n ω y (Pi.single 3 1) = -((β0 + y 1) * (y 3 + ‖ω‖ ^ 2)⁻¹) := by
      simp [fHScore_52w]
    show |fHScore_52w β0 L n ω y (Pi.single 3 1)| ≤ _
    rw [key, abs_neg]
    have h1 : |(β0 + y 1) * (y 3 + ‖ω‖ ^ 2)⁻¹| ≤ Bν / alo := by
      rw [abs_mul, abs_of_nonneg hy1, abs_of_pos (inv_pos.2 hpos)]
      rw [← div_eq_mul_inv]
      calc (β0 + y 1) / (y 3 + ‖ω‖ ^ 2) ≤ Bν / (y 3 + ‖ω‖ ^ 2) := div_le_div_of_nonneg_right hy1' hpos.le
        _ ≤ Bν / alo := div_le_div_of_nonneg_left hBν halo (by nlinarith [sq_nonneg ‖ω‖])
    have : Bν / alo ≤ MH_52w L n alo ahi Bν := by
      unfold MH_52w; have := abs_nonneg (L n); have := abs_nonneg (Real.log alo); linarith
    linarith

/-- The power bound: `f_p(ω) ≤ e^{τ₀+T_τ}(2/min(a₋,1))^{B_ν}(1+|ω|)^{-2(β₀−R₁)}`. -/
lemma fH_le_pow_52w (β0 : ℝ) (L : ℕ → ℝ) (n : ℕ) {alo R₁ Bν Tτ : ℝ} (halo : 0 < alo) {p : Fin 4 → ℝ}
    (hpτ : p 0 + 2 * L n * p 1 ≤ Tτ) (hp1l : -R₁ ≤ p 1) (hp1u : β0 + p 1 ≤ Bν) (hν : 0 ≤ β0 + p 1)
    (hp3 : alo ≤ p 3) (ω : EuclideanSpace ℝ (Fin d)) :
    fH_52w τ0 β0 L n p ω ≤ Real.exp (τ0 + Tτ) * (2 / min alo 1) ^ Bν * (1 + ‖ω‖) ^ (-(2 * (β0 - R₁))) := by
  have hp30 : 0 < p 3 := lt_of_lt_of_le halo hp3
  have h1 := maternDens_le_pow (d := d) hp30 hν ω
  have hmin : min alo 1 ≤ min (p 3) 1 := min_le_min_right _ hp3
  have hmin0 : 0 < min alo 1 := lt_min halo one_pos
  have hb1 : 1 ≤ 2 / min (p 3) 1 := by
    rw [le_div_iff₀ (lt_min hp30 one_pos)]; linarith [min_le_right (p 3) 1]
  have hb2 : 2 / min (p 3) 1 ≤ 2 / min alo 1 := div_le_div_of_nonneg_left (by norm_num) hmin0 hmin
  have he : Real.exp (τ0 + p 0 + 2 * L n * p 1) ≤ Real.exp (τ0 + Tτ) := Real.exp_le_exp.2 (by linarith)
  have h2 : (2 / min (p 3) 1) ^ (β0 + p 1) ≤ (2 / min alo 1) ^ Bν :=
    (Real.rpow_le_rpow_of_exponent_le hb1 hp1u).trans (Real.rpow_le_rpow (by linarith) hb2 (by linarith))
  have h3 : (1 + ‖ω‖) ^ (-(2 * (β0 + p 1))) ≤ (1 + ‖ω‖) ^ (-(2 * (β0 - R₁))) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith)
  unfold fH_52w
  calc Real.exp (τ0 + p 0 + 2 * L n * p 1) * Part1Lower.maternDens (p 3) (β0 + p 1) ω
      ≤ Real.exp (τ0 + Tτ) * ((2 / min (p 3) 1) ^ (β0 + p 1) * (1 + ‖ω‖) ^ (-(2 * (β0 + p 1)))) :=
        mul_le_mul he h1 (Part1Lower.maternDens_pos hp30 _ ω).le (by positivity)
    _ ≤ Real.exp (τ0 + Tτ) * ((2 / min alo 1) ^ Bν * (1 + ‖ω‖) ^ (-(2 * (β0 - R₁)))) := by
        gcongr
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **(FR1) for `affModelK` on a far set in `Θ × H`**: cubes in `(raw τ, raw β, σ_ε², a(η))` (side `ρ`), brackets
`Σ⁻_k ≤ Σₙ(θ) ≤ Σ⁺_k ≤ e^δΣ⁻_k` with `δ = C'ρ log n`, centres `c_k` in the image `φ(Θ_far)`, and
`Σ⁺_k = Σ[f_{c_k}e^{C₄ρX}] + (c_{k,2}+ρ)I`, `C₄ = 4Mₙ/2`, `X(ω) = 1+log(1+|ω|)`. -/
theorem affK_farFR1_H_52w (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (n : ℕ) (Θfar : Set ((Fin (2 + 1) → ℝ) × P2Vec r)) (hne : Θfar.Nonempty)
    {R₀ R₁ R₁u Rσ alo ahi : ℝ} (hR0 : 0 ≤ R₀) (hR1 : 0 ≤ R₁) (hRβ : R₁ ≤ Wq.h) (halo : 0 < alo)
    (hΘ : ∀ θ ∈ Θfar,
      |affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 0| ≤ R₀ ∧
      (-R₁ ≤ affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 1 ∧
        affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 1 ≤ R₁u) ∧
      |affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2| ≤ Rσ ∧
      alo ≤ a θ.2 ∧ a θ.2 ≤ ahi)
    {Tτ : ℝ} (hTau : ∀ θ ∈ Θfar,
      affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 0 +
        2 * L n * affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 1 ≤ Tτ)
    {ρ s : ℝ} (hρ : 0 < ρ)
    (hρ1 : C4H_52w L n alo ahi (β0 + R₁u) * ρ ≤ 1)
    (hρs : C4H_52w L n alo ahi (β0 + R₁u) * ρ ≤ 2 * (β0 - R₁) - s) (hs : (d : ℝ) < s)
    {n' C₂ C' Cρ σlo : ℝ} (hn : 3 ≤ (K n : ℝ)) (hnn : n' = K n) (hC₂ : 0 ≤ C₂) (hσlo : 0 < σlo)
    (hσl : ∀ θ ∈ Θfar,
      σlo ≤ affRaw ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n θ.1 2)
    (hρσ : ρ ≤ σlo / 2) (hρn : n' ^ (-Cρ) ≤ ρ)
    (hC' : 8 * C4H_52w L n alo ahi (β0 + R₁u) * (C₂ + 1) ≤ C') (hC'σ : 8 ≤ C' * σlo)
    (hexp : 2 + Cρ ≤ C₂ * (s - d))
    (hnK : 4 * (Real.exp (τ0 + Tτ) * (2 / min alo 1) ^ (β0 + R₁u) * Real.exp 1 * d *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (s - d)) / (C' * σlo) ≤ n') :
    ∃ A : FarFR1 ((Fin (2 + 1) → ℝ) × P2Vec r) (Fin 4 → ℤ)
        (fun θ => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2) Θfar,
      A.δ = C' * ρ * Real.log n' ∧
      (A.s.card : ℝ) ≤ (4 * max (max R₀ (max R₁ R₁u)) (max Rσ ahi) / ρ + 2) ^ 4 ∧
      ∃ c : (Fin 4 → ℤ) → (Fin 4 → ℝ),
        (∀ k, c k ∈ phiH_52w a ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq n '' Θfar) ∧
        (∀ k, @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) (A.Sp k) (specCov volume (xd n) (fun ω =>
          fH_52w τ0 β0 L n (c k) ω *
            Real.exp (C4H_52w L n alo ahi (β0 + R₁u) * ρ * (1 + Real.log (1 + ‖ω‖)))) +
          (c k 2 + ρ) • 1)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Δ := P.natΔ L K xd σ0sq
  set Bν : ℝ := β0 + R₁u with hBν
  set M : ℝ := MH_52w L n alo ahi Bν
  have hM : 0 ≤ M := by
    have h0 : -R₁ ≤ R₁u := by
      obtain ⟨θ, hθ⟩ := hne
      have := (hΘ θ hθ).2.1; linarith
    have : 0 ≤ Bν / alo := div_nonneg (by have := Wq.pos; have := Wq.lt; linarith) halo.le
    have := abs_nonneg (L n); have := abs_nonneg (Real.log alo)
    have := Real.log_nonneg (le_max_right ahi 1)
    simp only [M, MH_52w]; linarith
  have hβh : 0 < β0 - Wq.h := by have := Wq.pos; have := Wq.lt; linarith
  have hdh : (d : ℝ) < 2 * (β0 - Wq.h) := by have := Wq.pos; have := Wq.lt; linarith
  set U : Set (Fin 4 → ℝ) := {p | -(Wq.h) ≤ p 1 ∧ β0 + p 1 ≤ Bν ∧ alo ≤ p 3 ∧ p 3 ≤ ahi}
  have hU : Convex ℝ U := by
    intro x hx y hy t u ht hu htu
    simp only [U, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hU3 : ∀ p ∈ U, 0 < p 3 := fun p hp => lt_of_lt_of_le halo hp.2.2.1
  set φ : (Fin (2 + 1) → ℝ) × P2Vec r → Fin 4 → ℝ := phiH_52w a Δ σ0sq n
  have hφ : ∀ θ, φ θ 0 = affRaw Δ σ0sq n θ.1 0 ∧ φ θ 1 = affRaw Δ σ0sq n θ.1 1 ∧
      φ θ 2 = affRaw Δ σ0sq n θ.1 2 ∧ φ θ 3 = a θ.2 := fun θ => phiH_52w_apply a Δ σ0sq n θ
  set S := φ '' Θfar
  have hSU : S ⊆ U := by
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨e0, e1, e2, e3⟩ := hφ θ
    obtain ⟨-, ⟨h1l, h1u⟩, -, h3l, h3u⟩ := hΘ θ hθ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e1]; linarith
    · rw [e1]; simp only [hBν]; linarith
    · rw [e3]; exact h3l
    · rw [e3]; exact h3u
  have hfi : ∀ p ∈ U, Integrable (fH_52w τ0 β0 L n p) := fun p hp => by
    have h1 : (d : ℝ) < 2 * (β0 + p 1) := by have := hp.1; linarith
    have := (Part1Lower.maternDens_integrable (d := d) (hU3 p hp) h1).const_mul
      (Real.exp (τ0 + p 0 + 2 * L n * p 1))
    exact this
  have hfS : ∀ p ∈ S, ∀ ω : EuclideanSpace ℝ (Fin d), fH_52w τ0 β0 L n p ω ≤
      (Real.exp (τ0 + Tτ) * (2 / min alo 1) ^ Bν) * (1 + ‖ω‖) ^ (-(2 * (β0 - R₁))) := by
    rintro _ ⟨θ, hθ, rfl⟩ ω
    obtain ⟨e0, e1, e2, e3⟩ := hφ θ
    obtain ⟨-, ⟨h1l, h1u⟩, -, h3l, h3u⟩ := hΘ θ hθ
    refine fH_le_pow_52w τ0 β0 L n halo (Tτ := Tτ) ?_ ?_ ?_ ?_ ?_ ω
    · rw [e0, e1]; exact hTau θ hθ
    · rw [e1]; exact h1l
    · rw [e1]; simp only [hBν]; linarith
    · rw [e1]; linarith
    · rw [e3]; exact h3l
  set Rm : ℝ := max (max R₀ (max R₁ R₁u)) (max Rσ ahi)
  have hSR : ∀ p ∈ S, ∀ i, |p i| ≤ Rm := by
    rintro _ ⟨θ, hθ, rfl⟩ i
    obtain ⟨e0, e1, e2, e3⟩ := hφ θ
    obtain ⟨h0, ⟨h1l, h1u⟩, h2, h3l, h3u⟩ := hΘ θ hθ
    fin_cases i
    · show |φ θ 0| ≤ Rm
      rw [e0]; exact h0.trans ((le_max_left _ _).trans (le_max_left _ _))
    · show |φ θ 1| ≤ Rm
      rw [e1]
      have : |affRaw Δ σ0sq n θ.1 1| ≤ max R₁ R₁u :=
        abs_le.2 ⟨by linarith [le_max_left R₁ R₁u], h1u.trans (le_max_right _ _)⟩
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
    · show |φ θ 2| ≤ Rm
      rw [e2]; exact h2.trans ((le_max_left _ _).trans (le_max_right _ _))
    · show |φ θ 3| ≤ Rm
      rw [e3, abs_of_pos (lt_of_lt_of_le halo h3l)]
      exact h3u.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hnv : ∀ p ∈ U, ∀ p' ∈ U, ‖p - p'‖ ≤ ρ / 2 → |p 2 - p' 2| ≤ ρ := fun p _ p' _ h => by
    have := norm_le_pi_norm (p - p') 2
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith
  have hσS : ∀ p ∈ S, σlo ≤ p 2 := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [(hφ θ).2.2.1]; exact hσl θ hθ
  have hSig : ∀ θ ∈ Θfar, @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ)
      ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2)
      (specCov volume (xd n) (fH_52w τ0 β0 L n (φ θ)) + (φ θ 2) • 1) := by
    intro θ hθ
    have hu : -(Wq.h) ≤ Δ n 1 * θ.1 1 := by
      have := (hΘ θ hθ).2.1.1
      show -(Wq.h) ≤ affRaw Δ σ0sq n θ.1 1
      linarith
    rw [(hφ θ).2.2.1]
    exact affK_farCov_Sig_fH_52w a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ n θ.1 θ.2 hu
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hscore : ∀ ω : EuclideanSpace ℝ (Fin d), ∀ y ∈ U, ∀ j, |fHScore_52w β0 L n ω y (Pi.single j 1)| ≤ M * (1 + Real.log (1 + ‖ω‖)) :=
    fun ω y hy j => fH_score_le_52w β0 L n ω halo (by have := hy.1; linarith) hy.2.1 hy.2.2.1 hy.2.2.2 j
  set f : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ := fun p => fH_52w τ0 β0 L n (clampH_52w alo p) with hfdef
  have hfU : ∀ p ∈ U, f p = fH_52w τ0 β0 L n p := fun p hp => by
    simp only [hfdef, clampH_eq_52w hp.2.2.1]
  obtain ⟨A, hAδ, hAcard, c, hcS, -, hSp⟩ := farFR1_noisy volume (xd n) (q := 4) (f := f)
    (fun p ω => fH_pos_52w τ0 β0 L n (clampH_pos_52w halo p) ω) (fun p hp => (hfU p hp).symm ▸ hfi p hp) hU
    (F' := fun ω y => fHScore_52w β0 L n ω y)
    (fun ω y hy => (fH_hasFDerivWithinAt_52w τ0 β0 L n ω hU3 hy).congr
      (fun p hp => by simp only [hfU p hp]) (by simp only [hfU y hy])) hM hscore
    (nv := fun p => p 2) hρ hnv hSU
    (hne.image φ) (le_trans hR0 ((le_max_left _ _).trans (le_max_left _ _))) hSR
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (div_nonneg zero_le_two (le_min halo.le zero_le_one)) _))
    (fun p hp ω => by rw [hfU p (hSU hp)]; exact hfS p hp ω) hρ1 hρs (by rw [hfr]; exact hs) hn hnn hC₂ hσlo
    hσS hρσ hρn hC' hC'σ (by rw [hfr]; exact hexp)
    (by rw [hfr]; exact hnK) φ Θfar (fun θ hθ => ⟨θ, hθ, rfl⟩)
    (fun θ => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.farCov.Sig n θ.1 θ.2)
    (fun θ hθ => by rw [hfU _ (hSU ⟨θ, hθ, rfl⟩)]; exact hSig θ hθ)
  refine ⟨A, hAδ, hAcard, c, hcS, fun k => ?_⟩
  rw [hSp k, hfU _ (hSU (hcS k))]
  rfl

end MLEJets.NlBetaW
