import MLEJets.Bridge.P1CorVerifyPeriodicCellCover

/-!
# `cor:verify`(b), periodic designs, part 59: the taper constants with an `h`-dependent eigenvalue floor

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474-478). The constants `sharpGS`, `sharpG1` of the
taper bound carry the lower eigenvalue bound `c` of the blocks `G'_h[f](k_m)` and `If = ∫|f|`. For the family the
blocks sit at frequencies `|k_m| ≍ 1/h`, where `G'_h[f₀](k_m) ≍ f₀(k_m) ≍ h^s`, so `c = c_n → 0` polynomially:
`tendsto_ratio_sharpGS` / `tendsto_ratio_sharpG1` / `tendsto_const_integral_diag` (fixed `c`) do not apply as they stand.
Here `c_n`, `If_n` vary, and the hypothesis is only that the alias tail `h^{N−r}` beats them:
`h_n^{N−r}|K_n|If_n/c_n → 0` (resp. `h_n^{N−r}If_n/c_n → 0`), which holds for `c_n ≳ h_n^s`, `|K_n| ≲ h_n^{-d}` as soon
as `N − r > d + s` (tapers can be taken with arbitrarily fast Fourier decay).

* **`tendsto_ratio_sharpGS_var`**, **`tendsto_ratio_sharpG1_var`**, **`tendsto_const_integral_diag_var`**;
* `sharpGS_pos`, `sharpG1_pos` (the positivity hypotheses `hG0`, `hG1`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Filter Topology Matrix
open scoped Real

variable {d p : ℕ} (P : PerPattern d p)

/-- `A²qKapS(κ/h)·X → 0` whenever `h^{N−r}X → 0` (`A²qKapS = tailES(2C_χ + tailES)`, `tailES ∝ h^{N−r}`). -/
lemma tendsto_A_sq_qKapS_mul {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {κ r N Cχ : ℝ}
    (hκ : 0 < κ) (hNr : r < N) {X : ℕ → ℝ} (hX : Tendsto (fun n => h n ^ (N - r) * X n) atTop (𝓝 0)) :
    Tendsto (fun n => (h n ^ d * |P.B.det|) ^ 2 * P.qKapS (h n) r N Cχ (κ / h n) * X n) atTop (𝓝 0) := by
  set K0 := Cχ * κ ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)
  have he := P.tendsto_tailES hh hh0 (Cχ := Cχ) hκ hNr
  have h2 := (hX.const_mul K0).mul (he.const_add (2 * Cχ))
  rw [mul_zero, zero_mul] at h2
  refine h2.congr fun n => ?_
  rw [P.A_sq_mul_qKapS (hh n), P.tailES_div_eq hκ (hh n)]
  ring

/-- **`A^{-2}(2π)^dIχ/sharpGS → 1/C_η`** with `c = c_n`, `If = If_n`, under `h_n^{N−r}|K_n|If_n/c_n → 0`. -/
theorem tendsto_ratio_sharpGS_var {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {κ r N Cχ : ℝ}
    (hκ : 0 < κ) (hNr : r < N) {Kc : ℕ → ℕ} {If c : ℕ → ℝ}
    (hKc : Tendsto (fun n => h n ^ (N - r) * (Kc n * (If n / c n))) atTop (𝓝 0)) (L Bχ Iχ η : ℝ)
    (hpos : 0 < (L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)) :
    Tendsto (fun n => (h n ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * Iχ) /
        P.sharpGS (h n) r N Cχ L Bχ Iχ η (If n) (Kc n) (c n) (κ / h n)) atTop
      (𝓝 (((2 * Real.pi) ^ d * Iχ) / ((L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)))) := by
  set C0 := (L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)
  have h1 := (P.tendsto_A_sq_qKapS_mul hh hh0 (Cχ := Cχ) hκ hNr hKc).mul_const (p : ℝ)
  rw [zero_mul] at h1
  have hden := h1.const_add C0
  rw [add_zero] at hden
  have hlim := (tendsto_const_nhds (x := (2 * Real.pi) ^ d * Iχ)).div hden hpos.ne'
  refine hlim.congr fun n => ?_
  have hA : 0 < h n ^ d * |P.B.det| := mul_pos (pow_pos (hh n) d) (abs_pos.2 P.B_det)
  have hA2 : (h n ^ d * |P.B.det|)⁻¹ ^ 2 ≠ 0 := by positivity
  have e : P.sharpGS (h n) r N Cχ L Bχ Iχ η (If n) (Kc n) (c n) (κ / h n) = (h n ^ d * |P.B.det|)⁻¹ ^ 2 *
      (C0 + (h n ^ d * |P.B.det|) ^ 2 * P.qKapS (h n) r N Cχ (κ / h n) * (Kc n * (If n / c n)) * p) := by
    have hX : (h n ^ d * |P.B.det|)⁻¹ ^ 2 * (h n ^ d * |P.B.det|) ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hA.ne', one_pow]
    rw [P.sharpGS_eq]
    simp only [C0]
    linear_combination (-(P.qKapS (h n) r N Cχ (κ / h n) * Kc n * If n * (p / c n))) * hX
  simp only [Pi.div_apply]
  rw [e, mul_div_mul_left _ _ hA2]

/-- **`A^{-2}(2π)^dIχ/sharpG1 → 1/(1+η)`** with `c = c_n`, `If = If_n`, under `h_n^{N−r}If_n/c_n → 0`. -/
theorem tendsto_ratio_sharpG1_var {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {κ r N Cχ : ℝ}
    (hκ : 0 < κ) (hNr : r < N) {If c : ℕ → ℝ} (hc : Tendsto (fun n => h n ^ (N - r) * (If n / c n)) atTop (𝓝 0))
    (Iχ η : ℝ) (hpos : 0 < (1 + η) * ((2 * Real.pi) ^ d * Iχ)) :
    Tendsto (fun n => (h n ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * Iχ) /
        P.sharpG1 (h n) r N Cχ Iχ η (If n) (c n) (κ / h n)) atTop
      (𝓝 (((2 * Real.pi) ^ d * Iχ) / ((1 + η) * ((2 * Real.pi) ^ d * Iχ)))) := by
  set C0 := (1 + η) * ((2 * Real.pi) ^ d * Iχ)
  have h1 := (P.tendsto_A_sq_qKapS_mul hh hh0 (Cχ := Cχ) hκ hNr hc).mul_const (p : ℝ)
  rw [zero_mul] at h1
  have hden := h1.const_add C0
  rw [add_zero] at hden
  have hlim := (tendsto_const_nhds (x := (2 * Real.pi) ^ d * Iχ)).div hden hpos.ne'
  refine hlim.congr fun n => ?_
  have hA : 0 < h n ^ d * |P.B.det| := mul_pos (pow_pos (hh n) d) (abs_pos.2 P.B_det)
  have hA2 : (h n ^ d * |P.B.det|)⁻¹ ^ 2 ≠ 0 := by positivity
  have e : P.sharpG1 (h n) r N Cχ Iχ η (If n) (c n) (κ / h n) = (h n ^ d * |P.B.det|)⁻¹ ^ 2 *
      (C0 + (h n ^ d * |P.B.det|) ^ 2 * P.qKapS (h n) r N Cχ (κ / h n) * (If n / c n) * p) := by
    have hX : (h n ^ d * |P.B.det|)⁻¹ ^ 2 * (h n ^ d * |P.B.det|) ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hA.ne', one_pow]
    simp only [sharpG1, C0]
    linear_combination (-(P.qKapS (h n) r N Cχ (κ / h n) * If n * (p / c n))) * hX
  simp only [Pi.div_apply]
  rw [e, mul_div_mul_left _ _ hA2]

/-- **The constant of the integral-form bound with an `h`-dependent eigenvalue floor** (generalises
`tendsto_const_integral_diag`): `a_n²/(sharpGS_n·sharpG1_n) → (2π)^dIχ/(C_η(1+η))` under
`h_n^{N−r}|K_n|If_n/c_n → 0` and `h_n^{N−r}If_n/c_n → 0`. -/
theorem tendsto_const_integral_diag_var {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    {κ r N Cχ : ℝ} (hκ : 0 < κ) (hNr : r < N) {Kc : ℕ → ℕ} {If c : ℕ → ℝ}
    (hKc : Tendsto (fun n => h n ^ (N - r) * (Kc n * (If n / c n))) atTop (𝓝 0))
    (hc : Tendsto (fun n => h n ^ (N - r) * (If n / c n)) atTop (𝓝 0)) (L Bχ Iχ η : ℝ)
    (hpos : 0 < (L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ))
    (hpos1 : 0 < (1 + η) * ((2 * Real.pi) ^ d * Iχ)) :
    Tendsto (fun n => ((h n ^ d * |P.B.det|)⁻¹ ^ 2 * ((2 * Real.pi) ^ d * Iχ)) ^ 2 /
        (P.sharpGS (h n) r N Cχ L Bχ Iχ η (If n) (Kc n) (c n) (κ / h n) *
          P.sharpG1 (h n) r N Cχ Iχ η (If n) (c n) (κ / h n))) atTop
      (𝓝 (((2 * Real.pi) ^ d * Iχ) / ((L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ)) *
        (((2 * Real.pi) ^ d * Iχ) / ((1 + η) * ((2 * Real.pi) ^ d * Iχ))))) := by
  have H := (P.tendsto_ratio_sharpGS_var hh hh0 (Cχ := Cχ) hκ hNr hKc L Bχ Iχ η hpos).mul
    (P.tendsto_ratio_sharpG1_var hh hh0 (Cχ := Cχ) hκ hNr hc Iχ η hpos1)
  refine H.congr fun n => ?_
  rw [div_mul_div_comm, ← sq]

/-- `sharpGS > 0` (the hypothesis `hG0` of the taper bounds) for `Iχ > 0`, `η > 0`, `L ≥ 0`, `If ≥ 0`, `c > 0`. -/
lemma sharpGS_pos {h : ℝ} (hh : 0 < h) {r N Cχ L Bχ Iχ η If c t : ℝ} (Kc : ℕ) (hCχ : 0 ≤ Cχ) (ht : 0 ≤ t)
    (hL : 0 ≤ L) (hIχ : 0 < Iχ) (hη : 0 < η) (hIf : 0 ≤ If) (hc : 0 < c) :
    0 < P.sharpGS h r N Cχ L Bχ Iχ η If Kc c t := by
  rw [P.sharpGS_eq]
  have h1 : 0 < (L ^ d * Bχ ^ 2 / Iχ + η) * (1 + η) * ((2 * Real.pi) ^ d * Iχ) * (h ^ d * |P.B.det|)⁻¹ ^ 2 := by
    have : 0 ≤ L ^ d * Bχ ^ 2 / Iχ := by positivity
    have hA : 0 < h ^ d * |P.B.det| := mul_pos (pow_pos hh d) (abs_pos.2 P.B_det)
    positivity
  have h2 : 0 ≤ P.qKapS h r N Cχ t * If * (Kc * (p / c)) := by
    have := P.qKapS_nonneg (r := r) (N := N) hh hCχ ht
    positivity
  linarith

/-- `sharpG1 > 0` (the hypothesis `hG1` of the taper bounds) for `Iχ > 0`, `η ≥ 0`, `If ≥ 0`, `c > 0`. -/
lemma sharpG1_pos {h : ℝ} (hh : 0 < h) {r N Cχ Iχ η If c t : ℝ} (hCχ : 0 ≤ Cχ) (ht : 0 ≤ t) (hIχ : 0 < Iχ)
    (hη : 0 ≤ η) (hIf : 0 ≤ If) (hc : 0 < c) : 0 < P.sharpG1 h r N Cχ Iχ η If c t := by
  unfold sharpG1
  have hA : 0 < h ^ d * |P.B.det| := mul_pos (pow_pos hh d) (abs_pos.2 P.B_det)
  have h1 : 0 < (1 + η) * ((2 * Real.pi) ^ d * Iχ) * (h ^ d * |P.B.det|)⁻¹ ^ 2 := by positivity
  have h2 : 0 ≤ P.qKapS h r N Cχ t * If * (p / c) := by
    have := P.qKapS_nonneg (r := r) (N := N) hh hCχ ht
    positivity
  linarith

end MLEJets.Periodic.PerPattern
