import GaussianLean.Traces.ModelClosenessL2

/-!
# `lem:tv-close`: the normalized differences `δ = p/‖p‖ - q/‖q‖` as functions in `L²(ν)`

Function-level companion of `GaussianLean.Traces.ModelCloseness` (abstract Hilbert space, `T` linear) and
`ModelClosenessL2` (`dk_le_L2`): here the weight `W` is any real function, possibly unbounded (e.g. the
logarithmic weight `W_k^{1/2}`), so no linear operator on `L²` is needed.

* `abs_eLpNorm_sub_le`: `|‖p‖ - ‖q‖| ≤ ‖p - q‖` for the real `L²(ν)` norms;
* `weighted_delta_fun_le`: `‖W(P⁻¹p - Q⁻¹q)‖ ≤ (4/3)‖W(p-q)‖/Q + (4/3)ε‖Wq‖/Q` when `|P - Q| ≤ εQ`, `ε ≤ 1/4`;
* `dk_le_of_close`: **`lem:tv-close`, `d_k` from closeness**: if `‖p - q‖ ≤ ϵ‖q‖`, `‖W(p - q)‖ ≤ ϵ‖q‖w`,
  `‖Wq‖ ≤ C₂‖q‖w` and `|g - g(k)| = |h| ≤ B(|W| + w)`, then with `u = p/‖p‖`, `ũ = q/‖q‖`, `δ = u - ũ`:
  `d_k = ‖hδ‖ + ‖hũ‖‖δ‖ ≤ B((4/3)(1+C₂) + 6 + 3C₂) ϵ w`.
-/

open MeasureTheory
open scoped ENNReal

namespace GaussianLean.ModelClose

variable {α F : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `|‖p‖₂ - ‖q‖₂| ≤ ‖p - q‖₂` for `p, q ∈ L²(ν)`. -/
theorem abs_eLpNorm_sub_le {p q : α → F} (hp : MemLp p 2 ν) (hq : MemLp q 2 ν) :
    |(eLpNorm p 2 ν).toReal - (eLpNorm q 2 ν).toReal| ≤ (eLpNorm (p - q) 2 ν).toReal := by
  have := abs_norm_sub_norm_le (hp.toLp p) (hq.toLp q)
  rwa [← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at this

/-- **Weighted normalized difference**: if `|P - Q| ≤ εQ`, `ε ≤ 1/4`, `Q > 0`, then
`‖W(P⁻¹p - Q⁻¹q)‖₂ ≤ (4/3)‖W(p-q)‖₂/Q + (4/3)ε‖Wq‖₂/Q`. -/
theorem weighted_delta_fun_le (W : α → ℝ) (p q : α → F) {P Q ε : ℝ} (hQ : 0 < Q) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 4) (hPQ : |P - Q| ≤ ε * Q) (hpq : MemLp (fun x => W x • (p x - q x)) 2 ν)
    (hq : MemLp (fun x => W x • q x) 2 ν) :
    (eLpNorm (fun x => W x • (P⁻¹ • p x - Q⁻¹ • q x)) 2 ν).toReal ≤
      4 / 3 * ((eLpNorm (fun x => W x • (p x - q x)) 2 ν).toReal / Q) +
        4 / 3 * ε * ((eLpNorm (fun x => W x • q x) 2 ν).toReal / Q) := by
  have hP : 3 / 4 * Q ≤ P := by have := (abs_le.1 hPQ).1; nlinarith
  have hP0 : 0 < P := by linarith
  have e : (fun x => W x • (P⁻¹ • p x - Q⁻¹ • q x)) =
      (P⁻¹ • fun x => W x • (p x - q x)) + ((P⁻¹ - Q⁻¹) • fun x => W x • q x) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_sub, sub_smul, smul_comm (W x)]
    abel
  have hle := eLpNorm_add_le (f := P⁻¹ • fun x => W x • (p x - q x))
    (g := (P⁻¹ - Q⁻¹) • fun x => W x • q x) (p := 2) (μ := ν) (by norm_num)
  rw [← e, eLpNorm_const_smul, eLpNorm_const_smul] at hle
  have hf1 : ‖P⁻¹‖ₑ * eLpNorm (fun x => W x • (p x - q x)) 2 ν ≠ ∞ :=
    ENNReal.mul_ne_top eNorm_ne_top hpq.eLpNorm_ne_top
  have hf2 : ‖P⁻¹ - Q⁻¹‖ₑ * eLpNorm (fun x => W x • q x) 2 ν ≠ ∞ :=
    ENNReal.mul_ne_top eNorm_ne_top hq.eLpNorm_ne_top
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf1, hf2⟩) hle).trans ?_
  rw [ENNReal.toReal_add hf1 hf2, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]
  set A := (eLpNorm (fun x => W x • (p x - q x)) 2 ν).toReal
  set Bq := (eLpNorm (fun x => W x • q x) 2 ν).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ Bq := ENNReal.toReal_nonneg
  have h1 : ‖P⁻¹‖ ≤ 4 / 3 / Q := by
    rw [norm_inv, Real.norm_of_nonneg hP0.le, le_div_iff₀ hQ, inv_mul_eq_div, div_le_iff₀ hP0]
    linarith
  have h2 : ‖P⁻¹ - Q⁻¹‖ ≤ 4 / 3 * ε / Q := by
    rw [inv_sub_inv hP0.ne' hQ.ne', Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hP0 hQ),
      abs_sub_comm, div_le_div_iff₀ (by positivity) hQ]
    have := mul_le_mul_of_nonneg_right hPQ hQ.le
    nlinarith [mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ 4 / 3 * ε * Q)]
  calc ‖P⁻¹‖ * A + ‖P⁻¹ - Q⁻¹‖ * Bq ≤ 4 / 3 / Q * A + 4 / 3 * ε / Q * Bq :=
        add_le_add (mul_le_mul_of_nonneg_right h1 hA) (mul_le_mul_of_nonneg_right h2 hB)
    _ = _ := by ring

/-- **`lem:tv-close`, `d_k` bound from closeness of `p` to `q`**, all in `L²(ν)`: let `Q = ‖q‖ > 0`,
`P = ‖p‖`, `ũ = Q⁻¹q`, `δ = P⁻¹p - Q⁻¹q`. If `‖p - q‖ ≤ ϵQ` (`ϵ ≤ 1/4`), `‖W(p - q)‖ ≤ ϵQw`,
`‖Wq‖ ≤ C₂Qw`, and `|h| ≤ B(|W| + w)` a.e., then `‖hδ‖ + ‖hũ‖‖δ‖ ≤ B((4/3)(1+C₂) + 6 + 3C₂)ϵw`. -/
theorem dk_le_of_close (h W : α → ℝ) (p q : α → F) {B w ϵ C2 : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w)
    (hϵ0 : 0 ≤ ϵ) (hϵ : ϵ ≤ 1 / 4) (hC2 : 0 ≤ C2) (hhm : AEStronglyMeasurable h ν)
    (hp : MemLp p 2 ν) (hq : MemLp q 2 ν) (hQ : 0 < (eLpNorm q 2 ν).toReal)
    (hWp : MemLp (fun x => W x • p x) 2 ν) (hWq : MemLp (fun x => W x • q x) 2 ν)
    (hpt : ∀ᵐ x ∂ν, |h x| ≤ B * (|W x| + w))
    (ha1 : (eLpNorm (p - q) 2 ν).toReal ≤ ϵ * (eLpNorm q 2 ν).toReal)
    (haW : (eLpNorm (fun x => W x • (p x - q x)) 2 ν).toReal ≤ ϵ * (eLpNorm q 2 ν).toReal * w)
    (h4 : (eLpNorm (fun x => W x • q x) 2 ν).toReal ≤ C2 * (eLpNorm q 2 ν).toReal * w) :
    (eLpNorm (fun x => h x • ((eLpNorm p 2 ν).toReal⁻¹ • p x - (eLpNorm q 2 ν).toReal⁻¹ • q x)) 2 ν).toReal +
        (eLpNorm (fun x => h x • ((eLpNorm q 2 ν).toReal⁻¹ • q x)) 2 ν).toReal *
          (eLpNorm (fun x => (eLpNorm p 2 ν).toReal⁻¹ • p x - (eLpNorm q 2 ν).toReal⁻¹ • q x) 2 ν).toReal ≤
      B * (4 / 3 * (1 + C2) + 6 + 3 * C2) * ϵ * w := by
  set P := (eLpNorm p 2 ν).toReal
  set Q := (eLpNorm q 2 ν).toReal
  set δ : α → F := fun x => P⁻¹ • p x - Q⁻¹ • q x with hδdef
  set ut : α → F := fun x => Q⁻¹ • q x with hutdef
  have hPQ : |P - Q| ≤ ϵ * Q := (abs_eLpNorm_sub_le hp hq).trans ha1
  have hδm : MemLp δ 2 ν := (hp.const_smul P⁻¹).sub (hq.const_smul Q⁻¹)
  have hum : MemLp ut 2 ν := hq.const_smul Q⁻¹
  have eWδ : (fun x => W x • δ x) = P⁻¹ • (fun x => W x • p x) - Q⁻¹ • (fun x => W x • q x) := by
    ext x; simp only [hδdef, Pi.sub_apply, Pi.smul_apply, smul_sub, smul_comm (W x)]
  have eWu : (fun x => W x • ut x) = Q⁻¹ • (fun x => W x • q x) := by
    ext x; simp only [hutdef, Pi.smul_apply, smul_comm (W x)]
  have hWδm : MemLp (fun x => W x • δ x) 2 ν := by
    rw [eWδ]; exact (hWp.const_smul _).sub (hWq.const_smul _)
  have hWum : MemLp (fun x => W x • ut x) 2 ν := by rw [eWu]; exact hWq.const_smul _
  have hWpq : MemLp (fun x => W x • (p x - q x)) 2 ν := by
    have e : (fun x => W x • (p x - q x)) = (fun x => W x • p x) - (fun x => W x • q x) := by
      ext x; simp [smul_sub]
    rw [e]; exact hWp.sub hWq
  have hQinv : ‖Q⁻¹‖ * Q = 1 := by
    rw [norm_inv, Real.norm_of_nonneg hQ.le, inv_mul_cancel₀ hQ.ne']
  -- `‖ũ‖ = 1`
  have hut : (eLpNorm ut 2 ν).toReal = 1 := by
    rw [show ut = Q⁻¹ • q from rfl, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]
    exact hQinv
  -- `‖δ‖ ≤ 3ϵ`
  have hδ : (eLpNorm δ 2 ν).toReal ≤ 3 * ϵ := by
    have h1 := weighted_delta_fun_le (ν := ν) (fun _ => (1 : ℝ)) p q hQ hϵ0 hϵ hPQ
      ((hp.sub hq).const_smul (1 : ℝ)) (hq.const_smul (1 : ℝ))
    simp only [one_smul] at h1
    have e : (fun x => p x - q x) = p - q := rfl
    rw [e] at h1
    have h2 : (eLpNorm p 2 ν).toReal ≤ (1 + ϵ) * Q := by
      have := (abs_le.1 hPQ).2; simp only [P] at this; linarith
    have hq1 : (eLpNorm (fun x => q x) 2 ν).toReal / Q = 1 := div_self hQ.ne'
    rw [hq1] at h1
    have h3 : (eLpNorm (p - q) 2 ν).toReal / Q ≤ ϵ := by rw [div_le_iff₀ hQ]; exact ha1
    calc (eLpNorm δ 2 ν).toReal ≤ 4 / 3 * ((eLpNorm (p - q) 2 ν).toReal / Q) + 4 / 3 * ϵ * 1 := h1
      _ ≤ 4 / 3 * ϵ + 4 / 3 * ϵ * 1 := by gcongr
      _ ≤ 3 * ϵ := by linarith
  -- `‖Wδ‖ ≤ (4/3)(1+C₂)ϵw`
  have hWδ : (eLpNorm (fun x => W x • δ x) 2 ν).toReal ≤ 4 / 3 * (1 + C2) * ϵ * w := by
    have h1 := weighted_delta_fun_le (ν := ν) W p q hQ hϵ0 hϵ hPQ hWpq hWq
    have ha : (eLpNorm (fun x => W x • (p x - q x)) 2 ν).toReal / Q ≤ ϵ * w := by
      rw [div_le_iff₀ hQ]; linarith
    have hb : (eLpNorm (fun x => W x • q x) 2 ν).toReal / Q ≤ C2 * w := by
      rw [div_le_iff₀ hQ]; linarith
    calc (eLpNorm (fun x => W x • δ x) 2 ν).toReal ≤ 4 / 3 * (ϵ * w) + 4 / 3 * ϵ * (C2 * w) :=
          h1.trans (by gcongr)
      _ = _ := by ring
  -- `‖Wũ‖ ≤ C₂w`
  have hWu : (eLpNorm (fun x => W x • ut x) 2 ν).toReal ≤ C2 * w := by
    rw [eWu, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv, Real.norm_of_nonneg hQ.le,
      inv_mul_le_iff₀ hQ]
    linarith
  exact dk_le_L2 h W δ ut hB hw hpt (hhm.smul hδm.aestronglyMeasurable) (hhm.smul hum.aestronglyMeasurable)
    hWδm hWum hδm hum hδ hut hWδ hWu

/-- **`L²(f)` norms from weighted integrals**: in `L²(ν)`, `ν = f·μ` (`f ≥ 0` measurable), if
`∫ W² f |ψ|² dμ ≤ A²` (`A ≥ 0`) then `‖Wψ‖_{L²(ν)} ≤ A`. -/
theorem eLpNorm_withDensity_weighted_le {β : Type*} [MeasurableSpace β] {μ : Measure β} {f : β → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (Wt : β → ℝ) (ψ : β → F) {A : ℝ} (hA : 0 ≤ A)
    (hφ : AEStronglyMeasurable (fun x => Wt x • ψ x) (μ.withDensity fun x => ENNReal.ofReal (f x)))
    (h : ∫⁻ x, ENNReal.ofReal (Wt x ^ 2 * f x) * ‖ψ x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (A ^ 2)) :
    (eLpNorm (fun x => Wt x • ψ x) 2 (μ.withDensity fun x => ENNReal.ofReal (f x))).toReal ≤ A := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hφ]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have h1 : ∫⁻ x, ‖Wt x • ψ x‖ₑ ^ 2 ∂(μ.withDensity fun x => ENNReal.ofReal (f x)) ≤
      ENNReal.ofReal A ^ 2 := by
    refine (lintegral_withDensity_le_lintegral_mul μ hf.ennreal_ofReal _).trans ?_
    rw [← ENNReal.ofReal_pow hA]
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h
    simp only [Pi.mul_apply, eNorm_smul, mul_pow, Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← mul_assoc,
      ← ENNReal.ofReal_mul (hf0 x), mul_comm (f x)]
  refine ENNReal.toReal_le_of_le_ofReal hA ?_
  calc (∫⁻ x, ‖Wt x • ψ x‖ₑ ^ 2 ∂(μ.withDensity fun x => ENNReal.ofReal (f x))) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal A ^ 2) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = ENNReal.ofReal A := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

end GaussianLean.ModelClose
