import GaussianLean.Traces.ModelClosenessDelta

/-!
# `lem:tv-close` with closeness hypotheses in the `f(k)` form

Complements `GaussianLean.Traces.ModelClosenessDelta` (`dk_le_of_close`, hypotheses `‖W(p-q)‖ ≤ ϵ‖q‖w`):

* `dk_le_of_close_kappa`: the same with `‖W(p-q)‖ ≤ κϵ‖q‖w` (a separate constant `κ` for the weighted closeness), giving
  `d_k ≤ B((4/3)(κ + C₂) + 6 + 3C₂)ϵw`; with `κ = c^{-1/2}` this takes the paper's hypotheses
  `∫Wf|p-q|² ≤ ϵ²W(k)f(k)` once `‖q‖² ≥ cf(k)`;
* `weighted_delta_le_fk`: **the weighted claim of `lem:tv-close`**: in `L²(ν)`, `ν = f·μ`, if `‖p-q‖ ≤ ε‖q‖`
  (`ε ≤ 1/4`), `‖q‖² ≥ c f_k`, `∫W f|p-q|² ≤ ε'²W_* f_k` and `∫W f|q/‖q‖|² ≤ C W_*`, then
  `‖W^{1/2}δ‖ ≤ (4/3)(ε'/√c + ε√C)√W_*`, so `∫Wf|δ|² ≤ (32/9)(1/c + C)(ε'² + ε²)W_*`;
* `log_two_add_le`: `log(2+|ω|) ≤ (1+|ω-k|)log(2+|k|)`; `eps_sq_ge`: `Kε^{2b} ≤ (C₁ε^b(1+log(1/ε)))²` for `C₁² ≥ K`;
* `dk_le_sum`: the `d_k` step for a finite sum of weights (`|h| ≤ ∑_a B_a(|W_a| + w_a)`), giving
  `d_k ≤ (C₁ + 6 + 3C₂)ε ∑_a B_a w_a` (power envelope systems).
-/

open MeasureTheory
open scoped ENNReal

namespace GaussianLean.ModelClose

variable {α F : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **`d_k` from closeness with a separate weighted constant**: as `dk_le_of_close`, with `‖W(p-q)‖ ≤ κϵ‖q‖w`. -/
theorem dk_le_of_close_kappa (h W : α → ℝ) (p q : α → F) {B w ϵ κ C2 : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w)
    (hϵ0 : 0 ≤ ϵ) (hϵ : ϵ ≤ 1 / 4) (hκ : 0 ≤ κ) (hC2 : 0 ≤ C2) (hhm : AEStronglyMeasurable h ν)
    (hp : MemLp p 2 ν) (hq : MemLp q 2 ν) (hQ : 0 < (eLpNorm q 2 ν).toReal)
    (hWp : MemLp (fun x => W x • p x) 2 ν) (hWq : MemLp (fun x => W x • q x) 2 ν)
    (hpt : ∀ᵐ x ∂ν, |h x| ≤ B * (|W x| + w))
    (ha1 : (eLpNorm (p - q) 2 ν).toReal ≤ ϵ * (eLpNorm q 2 ν).toReal)
    (haW : (eLpNorm (fun x => W x • (p x - q x)) 2 ν).toReal ≤ κ * ϵ * (eLpNorm q 2 ν).toReal * w)
    (h4 : (eLpNorm (fun x => W x • q x) 2 ν).toReal ≤ C2 * (eLpNorm q 2 ν).toReal * w) :
    (eLpNorm (fun x => h x • ((eLpNorm p 2 ν).toReal⁻¹ • p x - (eLpNorm q 2 ν).toReal⁻¹ • q x)) 2 ν).toReal +
        (eLpNorm (fun x => h x • ((eLpNorm q 2 ν).toReal⁻¹ • q x)) 2 ν).toReal *
          (eLpNorm (fun x => (eLpNorm p 2 ν).toReal⁻¹ • p x - (eLpNorm q 2 ν).toReal⁻¹ • q x) 2 ν).toReal ≤
      B * (4 / 3 * (κ + C2) + 6 + 3 * C2) * ϵ * w := by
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
  have hut : (eLpNorm ut 2 ν).toReal = 1 := by
    rw [show ut = Q⁻¹ • q from rfl, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]
    exact hQinv
  have hδ : (eLpNorm δ 2 ν).toReal ≤ 3 * ϵ := by
    have h1 := weighted_delta_fun_le (ν := ν) (fun _ => (1 : ℝ)) p q hQ hϵ0 hϵ hPQ
      ((hp.sub hq).const_smul (1 : ℝ)) (hq.const_smul (1 : ℝ))
    simp only [one_smul] at h1
    have e : (fun x => p x - q x) = p - q := rfl
    rw [e] at h1
    have hq1 : (eLpNorm (fun x => q x) 2 ν).toReal / Q = 1 := div_self hQ.ne'
    rw [hq1] at h1
    have h3 : (eLpNorm (p - q) 2 ν).toReal / Q ≤ ϵ := by rw [div_le_iff₀ hQ]; exact ha1
    calc (eLpNorm δ 2 ν).toReal ≤ 4 / 3 * ((eLpNorm (p - q) 2 ν).toReal / Q) + 4 / 3 * ϵ * 1 := h1
      _ ≤ 4 / 3 * ϵ + 4 / 3 * ϵ * 1 := by gcongr
      _ ≤ 3 * ϵ := by linarith
  have hWδ : (eLpNorm (fun x => W x • δ x) 2 ν).toReal ≤ 4 / 3 * (κ + C2) * ϵ * w := by
    have h1 := weighted_delta_fun_le (ν := ν) W p q hQ hϵ0 hϵ hPQ hWpq hWq
    have ha : (eLpNorm (fun x => W x • (p x - q x)) 2 ν).toReal / Q ≤ κ * ϵ * w := by
      rw [div_le_iff₀ hQ]; linarith
    have hb : (eLpNorm (fun x => W x • q x) 2 ν).toReal / Q ≤ C2 * w := by
      rw [div_le_iff₀ hQ]; linarith
    calc (eLpNorm (fun x => W x • δ x) 2 ν).toReal ≤ 4 / 3 * (κ * ϵ * w) + 4 / 3 * ϵ * (C2 * w) :=
          h1.trans (by gcongr)
      _ = _ := by ring
  have hWu : (eLpNorm (fun x => W x • ut x) 2 ν).toReal ≤ C2 * w := by
    rw [eWu, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv, Real.norm_of_nonneg hQ.le,
      inv_mul_le_iff₀ hQ]
    linarith
  exact dk_le_L2 h W δ ut hB hw hpt (hhm.smul hδm.aestronglyMeasurable) (hhm.smul hum.aestronglyMeasurable)
    hWδm hWum hδm hum hδ hut hWδ hWu

/-- **The weighted claim of `lem:tv-close`** (`f(k)` form): in `L²(ν)`, `ν = f·μ`, with `W = W_t²`,
`‖p-q‖ ≤ ε‖q‖`, `ε ≤ 1/4`, `‖q‖² ≥ c f_k`, `∫W f|p-q|² ≤ ε'² W_* f_k`, `∫W f|q/‖q‖|² ≤ C W_*`:
`‖W_t δ‖ ≤ (4/3)(ε'/√c + ε√C)√W_*`. -/
theorem weighted_delta_le_fk {μ : Measure α} {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (Wt : α → ℝ) (p q : α → F) {ε ε' c C Ws fk : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (hε' : 0 ≤ ε') (hc : 0 < c)
    (hC : 0 ≤ C) (hWs : 0 ≤ Ws) (hfk : 0 ≤ fk)
    (hp : MemLp p 2 (μ.withDensity fun x => ENNReal.ofReal (f x)))
    (hq : MemLp q 2 (μ.withDensity fun x => ENNReal.ofReal (f x)))
    (hWp : MemLp (fun x => Wt x • p x) 2 (μ.withDensity fun x => ENNReal.ofReal (f x)))
    (hWq : MemLp (fun x => Wt x • q x) 2 (μ.withDensity fun x => ENNReal.ofReal (f x)))
    (hQ : 0 < (eLpNorm q 2 (μ.withDensity fun x => ENNReal.ofReal (f x))).toReal)
    (hcf : c * fk ≤ (eLpNorm q 2 (μ.withDensity fun x => ENNReal.ofReal (f x))).toReal ^ 2)
    (ha1 : (eLpNorm (p - q) 2 (μ.withDensity fun x => ENNReal.ofReal (f x))).toReal ≤
      ε * (eLpNorm q 2 (μ.withDensity fun x => ENNReal.ofReal (f x))).toReal)
    (haW : ∫⁻ x, ENNReal.ofReal (Wt x ^ 2 * f x) * ‖p x - q x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (ε' ^ 2 * Ws * fk))
    (h4 : ∫⁻ x, ENNReal.ofReal (Wt x ^ 2 * f x) *
        ‖(eLpNorm q 2 (μ.withDensity fun x => ENNReal.ofReal (f x))).toReal⁻¹ • q x‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (C * Ws)) :
    (eLpNorm (fun x => Wt x • ((eLpNorm p 2 (μ.withDensity fun x => ENNReal.ofReal (f x))).toReal⁻¹ • p x -
        (eLpNorm q 2 (μ.withDensity fun x => ENNReal.ofReal (f x))).toReal⁻¹ • q x)) 2
        (μ.withDensity fun x => ENNReal.ofReal (f x))).toReal ≤
      4 / 3 * (ε' / Real.sqrt c + ε * Real.sqrt C) * Real.sqrt Ws := by
  set ν := μ.withDensity fun x => ENNReal.ofReal (f x)
  set Q := (eLpNorm q 2 ν).toReal
  have hPQ : |(eLpNorm p 2 ν).toReal - Q| ≤ ε * Q := (abs_eLpNorm_sub_le hp hq).trans ha1
  have hWpq : MemLp (fun x => Wt x • (p x - q x)) 2 ν := by
    have e : (fun x => Wt x • (p x - q x)) = (fun x => Wt x • p x) - (fun x => Wt x • q x) := by
      ext x; simp [smul_sub]
    rw [e]; exact hWp.sub hWq
  have h1 := weighted_delta_fun_le (ν := ν) Wt p q hQ hε0 hε hPQ hWpq hWq
  -- `‖W_t(p-q)‖ ≤ ε'√(W_* f_k)`
  have hA : (eLpNorm (fun x => Wt x • (p x - q x)) 2 ν).toReal ≤ ε' * Real.sqrt (Ws * fk) := by
    refine eLpNorm_withDensity_weighted_le hf hf0 Wt (fun x => p x - q x) (by positivity)
      hWpq.aestronglyMeasurable (haW.trans (le_of_eq ?_))
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring_nf
  -- `‖W_t q‖ ≤ √(C W_*) Q`
  have hB : (eLpNorm (fun x => Wt x • q x) 2 ν).toReal ≤ Real.sqrt (C * Ws) * Q := by
    have hu := eLpNorm_withDensity_weighted_le hf hf0 Wt (fun x => Q⁻¹ • q x) (Real.sqrt_nonneg (C * Ws))
      ((hWq.const_smul Q⁻¹).aestronglyMeasurable.congr (Filter.Eventually.of_forall fun x => by
        simp only [Pi.smul_apply, smul_comm (Wt x)])) (h4.trans (le_of_eq (by rw [Real.sq_sqrt (by positivity)])))
    have e : (fun x => Wt x • (Q⁻¹ • q x)) = Q⁻¹ • (fun x => Wt x • q x) := by
      ext x; simp only [Pi.smul_apply, smul_comm (Wt x)]
    rw [e, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv, Real.norm_of_nonneg hQ.le,
      inv_mul_le_iff₀ hQ] at hu
    linarith
  -- `√f_k ≤ Q/√c`
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hfkQ : Real.sqrt fk ≤ Q / Real.sqrt c := by
    rw [le_div_iff₀ hsc, ← Real.sqrt_mul hfk, ← Real.sqrt_sq hQ.le]
    exact Real.sqrt_le_sqrt (by linarith)
  calc (eLpNorm (fun x => Wt x • ((eLpNorm p 2 ν).toReal⁻¹ • p x - Q⁻¹ • q x)) 2 ν).toReal
      ≤ 4 / 3 * ((eLpNorm (fun x => Wt x • (p x - q x)) 2 ν).toReal / Q) +
          4 / 3 * ε * ((eLpNorm (fun x => Wt x • q x) 2 ν).toReal / Q) := h1
    _ ≤ 4 / 3 * (ε' * Real.sqrt (Ws * fk) / Q) + 4 / 3 * ε * (Real.sqrt (C * Ws) * Q / Q) := by
        gcongr
    _ = 4 / 3 * (ε' * Real.sqrt Ws * (Real.sqrt fk / Q)) + 4 / 3 * ε * (Real.sqrt C * Real.sqrt Ws) := by
        rw [Real.sqrt_mul hWs, Real.sqrt_mul hC, mul_div_cancel_right₀ _ hQ.ne']; ring
    _ ≤ 4 / 3 * (ε' * Real.sqrt Ws * (1 / Real.sqrt c)) + 4 / 3 * ε * (Real.sqrt C * Real.sqrt Ws) := by
        have hrat : Real.sqrt fk / Q ≤ 1 / Real.sqrt c := by
          rw [div_le_div_iff₀ hQ hsc, one_mul]; rw [le_div_iff₀ hsc] at hfkQ; linarith
        have := mul_le_mul_of_nonneg_left hrat (by positivity : (0 : ℝ) ≤ 4 / 3 * (ε' * Real.sqrt Ws))
        linarith
    _ = 4 / 3 * (ε' / Real.sqrt c + ε * Real.sqrt C) * Real.sqrt Ws := by ring

/-- The squared form: `∫Wf|δ|² = ‖W_tδ‖² ≤ (32/9)(1/c + C)(ε'² + ε²)W_*`. -/
theorem weighted_delta_sq_le_fk {x ε ε' c C Ws : ℝ} (hx0 : 0 ≤ x) (hε0 : 0 ≤ ε) (hε' : 0 ≤ ε') (hc : 0 < c)
    (hC : 0 ≤ C) (hWs : 0 ≤ Ws) (h : x ≤ 4 / 3 * (ε' / Real.sqrt c + ε * Real.sqrt C) * Real.sqrt Ws) :
    x ^ 2 ≤ 32 / 9 * (1 / c + C) * (ε' ^ 2 + ε ^ 2) * Ws := by
  have h2 := pow_le_pow_left₀ hx0 h 2
  set X := ε' / Real.sqrt c + ε * Real.sqrt C
  have e : (4 / 3 * X * Real.sqrt Ws) ^ 2 = 16 / 9 * X ^ 2 * Ws := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hWs]; ring
  rw [e] at h2
  have e1 : (ε' / Real.sqrt c) ^ 2 = ε' ^ 2 / c := by rw [div_pow, Real.sq_sqrt hc.le]
  have e2 : (ε * Real.sqrt C) ^ 2 = ε ^ 2 * C := by rw [mul_pow, Real.sq_sqrt hC]
  have h3 : X ^ 2 ≤ 2 * (ε' ^ 2 / c + ε ^ 2 * C) := by
    simp only [X]; rw [← e1, ← e2]; nlinarith [sq_nonneg (ε' / Real.sqrt c - ε * Real.sqrt C)]
  have h4 : ε' ^ 2 / c + ε ^ 2 * C ≤ (1 / c + C) * (ε' ^ 2 + ε ^ 2) := by
    have : ε' ^ 2 / c = 1 / c * ε' ^ 2 := by ring
    rw [this]
    have : 0 ≤ 1 / c := by positivity
    nlinarith [sq_nonneg ε, sq_nonneg ε']
  have h5 := mul_le_mul_of_nonneg_right (h3.trans (by linarith [h4] : 2 * (ε' ^ 2 / c + ε ^ 2 * C) ≤
    2 * ((1 / c + C) * (ε' ^ 2 + ε ^ 2)))) (by positivity : (0 : ℝ) ≤ 16 / 9 * Ws)
  nlinarith

/-- **Pointwise bound by a finite sum of weights, in `L²(ν)`**: if `|h| ≤ ∑_a B_a(|W_a| + w_a)` a.e., then
`‖hφ‖ ≤ ∑_a B_a(‖W_aφ‖ + w_a‖φ‖)`. -/
theorem norm_smul_le_of_pointwise_sum {ι : Type*} (s : Finset ι) (h : α → ℝ) (W : ι → α → ℝ) (φ : α → F)
    (Bw w : ι → ℝ) (hB : ∀ a ∈ s, 0 ≤ Bw a) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hhφ : AEStronglyMeasurable (fun x => h x • φ x) ν) (hWφ : ∀ a ∈ s, MemLp (fun x => W a x • φ x) 2 ν)
    (hφ : MemLp φ 2 ν) (hpt : ∀ᵐ x ∂ν, |h x| ≤ ∑ a ∈ s, Bw a * (|W a x| + w a)) :
    (eLpNorm (fun x => h x • φ x) 2 ν).toReal ≤
      ∑ a ∈ s, Bw a * ((eLpNorm (fun x => W a x • φ x) 2 ν).toReal + w a * (eLpNorm φ 2 ν).toReal) := by
  set G : ι → α → ℝ := fun a x => Bw a * (‖W a x • φ x‖ + w a * ‖φ x‖)
  have h1 : eLpNorm (fun x => h x • φ x) 2 ν ≤ eLpNorm (∑ a ∈ s, G a) 2 ν := by
    refine eLpNorm_mono_ae_real hhφ (hpt.mono fun x hx => ?_)
    rw [Finset.sum_apply, norm_smul, Real.norm_eq_abs]
    calc |h x| * ‖φ x‖ ≤ (∑ a ∈ s, Bw a * (|W a x| + w a)) * ‖φ x‖ :=
          mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = ∑ a ∈ s, G a x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [G, norm_smul, Real.norm_eq_abs]; ring
  have h2 := eLpNorm_sum_le (f := G) (s := s) (p := 2) (μ := ν) (by norm_num)
  have h3 : ∀ a ∈ s, eLpNorm (G a) 2 ν ≤ ENNReal.ofReal (Bw a *
      ((eLpNorm (fun x => W a x • φ x) 2 ν).toReal + w a * (eLpNorm φ 2 ν).toReal)) := by
    intro a ha
    have e : G a = Bw a • ((fun x => ‖W a x • φ x‖) + w a • fun x => ‖φ x‖) := by
      ext x; simp [G, smul_eq_mul]
    rw [e, eLpNorm_const_smul]
    have hadd := eLpNorm_add_le (f := fun x => ‖W a x • φ x‖) (g := w a • fun x => ‖φ x‖) (p := 2) (μ := ν)
      (by norm_num)
    rw [eLpNorm_const_smul, eLpNorm_norm _ (hWφ a ha).aestronglyMeasurable,
      eLpNorm_norm _ hφ.aestronglyMeasurable] at hadd
    calc ‖Bw a‖ₑ * eLpNorm ((fun x => ‖W a x • φ x‖) + w a • fun x => ‖φ x‖) 2 ν
        ≤ ‖Bw a‖ₑ * (eLpNorm (fun x => W a x • φ x) 2 ν + ‖w a‖ₑ * eLpNorm φ 2 ν) := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (hB a ha), ENNReal.ofReal_add ENNReal.toReal_nonneg
            (mul_nonneg (hw a ha) ENNReal.toReal_nonneg), ENNReal.ofReal_mul (hw a ha),
            ENNReal.ofReal_toReal (hWφ a ha).eLpNorm_ne_top, ENNReal.ofReal_toReal hφ.eLpNorm_ne_top,
            Real.eNorm_eq_ofReal (hB a ha), Real.eNorm_eq_ofReal (hw a ha)]
  have h0 : ∀ a ∈ s, 0 ≤ Bw a * ((eLpNorm (fun x => W a x • φ x) 2 ν).toReal + w a * (eLpNorm φ 2 ν).toReal) :=
    fun a ha => mul_nonneg (hB a ha) (add_nonneg ENNReal.toReal_nonneg (mul_nonneg (hw a ha) ENNReal.toReal_nonneg))
  have h4 := h1.trans (h2.trans ((Finset.sum_le_sum h3).trans_eq (ENNReal.ofReal_sum_of_nonneg h0).symm))
  exact ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg h0) h4

/-- **The `d_k` step for a finite sum of weights** (power envelope systems): if `|h| ≤ ∑_a B_a(|W_a| + w_a)`,
`‖W_aδ‖ ≤ C₁εw_a`, `‖W_aũ‖ ≤ C₂w_a`, `‖δ‖ ≤ 3ε`, `‖ũ‖ = 1`, then
`‖hδ‖ + ‖hũ‖‖δ‖ ≤ (C₁ + 6 + 3C₂)ε ∑_a B_a w_a`. -/
theorem dk_le_sum {ι : Type*} (s : Finset ι) (h : α → ℝ) (W : ι → α → ℝ) (Bw w : ι → ℝ) (δ ut : α → F)
    {ε C1 C2 : ℝ} (hε : 0 ≤ ε) (hB : ∀ a ∈ s, 0 ≤ Bw a) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hpt : ∀ᵐ x ∂ν, |h x| ≤ ∑ a ∈ s, Bw a * (|W a x| + w a))
    (hhδ : AEStronglyMeasurable (fun x => h x • δ x) ν) (hhu : AEStronglyMeasurable (fun x => h x • ut x) ν)
    (hWδm : ∀ a ∈ s, MemLp (fun x => W a x • δ x) 2 ν) (hWum : ∀ a ∈ s, MemLp (fun x => W a x • ut x) 2 ν)
    (hδm : MemLp δ 2 ν) (hum : MemLp ut 2 ν) (hδ : (eLpNorm δ 2 ν).toReal ≤ 3 * ε)
    (hut : (eLpNorm ut 2 ν).toReal = 1)
    (hWδ : ∀ a ∈ s, (eLpNorm (fun x => W a x • δ x) 2 ν).toReal ≤ C1 * ε * w a)
    (hWu : ∀ a ∈ s, (eLpNorm (fun x => W a x • ut x) 2 ν).toReal ≤ C2 * w a) :
    (eLpNorm (fun x => h x • δ x) 2 ν).toReal +
        (eLpNorm (fun x => h x • ut x) 2 ν).toReal * (eLpNorm δ 2 ν).toReal ≤
      (C1 + 6 + 3 * C2) * ε * ∑ a ∈ s, Bw a * w a := by
  have h1 := norm_smul_le_of_pointwise_sum s h W δ Bw w hB hw hhδ hWδm hδm hpt
  have h2 := norm_smul_le_of_pointwise_sum s h W ut Bw w hB hw hhu hWum hum hpt
  rw [hut] at h2
  have e1 : (eLpNorm (fun x => h x • δ x) 2 ν).toReal ≤ (C1 + 3) * ε * ∑ a ∈ s, Bw a * w a := by
    refine h1.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have := hWδ a ha
    have : w a * (eLpNorm δ 2 ν).toReal ≤ w a * (3 * ε) := mul_le_mul_of_nonneg_left hδ (hw a ha)
    have hB' := hB a ha
    nlinarith
  have e2 : (eLpNorm (fun x => h x • ut x) 2 ν).toReal ≤ (C2 + 1) * ∑ a ∈ s, Bw a * w a := by
    refine h2.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have := hWu a ha
    have hB' := hB a ha
    nlinarith
  have hS : 0 ≤ ∑ a ∈ s, Bw a * w a := Finset.sum_nonneg fun a ha => mul_nonneg (hB a ha) (hw a ha)
  have hC2 : 0 ≤ (C2 + 1) * ∑ a ∈ s, Bw a * w a := le_trans ENNReal.toReal_nonneg e2
  have e3 := mul_le_mul e2 hδ ENNReal.toReal_nonneg hC2
  nlinarith

/-- `log(2+|ω|) ≤ (1+|ω-k|) log(2+|k|)`. -/
lemma log_two_add_le {W : Type*} [NormedAddCommGroup W] (ω k : W) : Real.log (2 + ‖ω‖) ≤ (1 + ‖ω - k‖) * Real.log (2 + ‖k‖) := by
  set t := ‖ω - k‖
  have ht : 0 ≤ t := norm_nonneg _
  have hk2 : 0 < 2 + ‖k‖ := by positivity
  have hl2 : (1 : ℝ) / 2 ≤ Real.log (2 + ‖k‖) := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log (2 + ‖k‖) := Real.log_le_log (by norm_num) (by linarith [norm_nonneg k])
    linarith
  have hω : ‖ω‖ ≤ ‖k‖ + t := by
    have := norm_le_insert' ω k; simp only [t]; linarith
  have h1 : Real.log (2 + ‖ω‖) ≤ Real.log ((2 + ‖k‖) * (1 + t / (2 + ‖k‖))) := by
    refine Real.log_le_log (by positivity) ?_
    rw [mul_add, mul_one, mul_div_cancel₀ _ hk2.ne']; linarith
  rw [Real.log_mul hk2.ne' (by positivity)] at h1
  have h2 : Real.log (1 + t / (2 + ‖k‖)) ≤ t / (2 + ‖k‖) := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t / (2 + ‖k‖)); linarith
  have h3 : t / (2 + ‖k‖) ≤ t / 2 := div_le_div_of_nonneg_left ht (by norm_num) (by linarith [norm_nonneg k])
  have h4 : t / 2 ≤ t * Real.log (2 + ‖k‖) := by nlinarith
  nlinarith

/-- `Kε^{2b} ≤ ϵ²` for `ϵ = C₁ε^b(1+log(1/ε))`, `C₁² ≥ K`, `0 < ε ≤ 1`. -/
lemma eps_sq_ge {K C₁ ε b : ℝ} (hK : 0 ≤ K) (hC : K ≤ C₁ ^ 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    K * ε ^ (2 * b) ≤ (C₁ * ε ^ b * (1 + Real.log (1 / ε))) ^ 2 := by
  have hl : 1 ≤ 1 + Real.log (1 / ε) := by
    have : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    linarith
  have he : ε ^ (2 * b) = (ε ^ b) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; ring_nf
  have hl2 : 1 ≤ (1 + Real.log (1 / ε)) ^ 2 := one_le_pow₀ hl
  have hp : 0 ≤ (ε ^ b) ^ 2 := sq_nonneg _
  rw [he, mul_pow, mul_pow]
  calc K * (ε ^ b) ^ 2 ≤ C₁ ^ 2 * (ε ^ b) ^ 2 := by gcongr
    _ ≤ C₁ ^ 2 * (ε ^ b) ^ 2 * (1 + Real.log (1 / ε)) ^ 2 := le_mul_of_one_le_right (by positivity) hl2

end GaussianLean.ModelClose
