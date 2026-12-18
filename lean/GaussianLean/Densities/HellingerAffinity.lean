import GaussianLean.Densities.Density

/-!
# Hellinger affinity: data processing

For densities `p, q` with respect to a measure `ρ`, the Hellinger affinity of `ρ.withDensity p` and `ρ.withDensity q` is
`∫⁻ (p q)^{1/2} dρ`. This file proves:

* `sqrt_mul_le_add_half`: `(a b)^{1/2} ≤ (a + b)/2` in `ℝ≥0∞`;
* `lintegral_sqrt_mul_le_half`: the variational bound `∫ (p q)^{1/2} ≤ ½ (∫ g p + ∫ g⁻¹ q)` for any `g` with values in
  `(0, ∞)`;
* `lintegral_sqrt_mul_le_of_map` (**data processing**): if `f` maps the two laws to laws with densities `p', q'` with
  respect to `ρ'`, both with values in `(0, ∞)`, then `∫ (p q)^{1/2} dρ ≤ ∫ (p' q')^{1/2} dρ'`: the affinity does not
  decrease under a measurable map. (The positivity of the image densities avoids conditional expectations: the
  optimal `g = (q'/p')^{1/2} ∘ f` is then explicit.)
-/

namespace GaussianLean.Density

open MeasureTheory
open scoped ENNReal NNReal

/-- Arithmetic–geometric mean inequality in `ℝ≥0∞`: `(a b)^{1/2} ≤ (a + b)/2`. -/
lemma sqrt_mul_le_add_half (a b : ℝ≥0∞) : (a * b) ^ (1 / 2 : ℝ) ≤ (a + b) / 2 := by
  rcases eq_or_ne a ∞ with ha | ha
  · simp [ha, ENNReal.top_div_of_ne_top]
  rcases eq_or_ne b ∞ with hb | hb
  · simp [hb, ENNReal.top_div_of_ne_top]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  rw [← ENNReal.coe_mul, ← ENNReal.coe_rpow_of_nonneg _ (by norm_num), ← ENNReal.coe_add,
    ← ENNReal.coe_two, ← ENNReal.coe_div two_ne_zero, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (NNReal.coe_nonneg a)]
  have h1 := Real.sq_sqrt (NNReal.coe_nonneg a)
  have h2 := Real.sq_sqrt (NNReal.coe_nonneg b)
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]

/-- `(p q)^{1/2} ≤ ½ (g p + g⁻¹ q)` for `g ∈ (0, ∞)`. -/
lemma sqrt_mul_le_weighted (p q g : ℝ≥0∞) (hg0 : g ≠ 0) (hgt : g ≠ ∞) :
    (p * q) ^ (1 / 2 : ℝ) ≤ (g * p + g⁻¹ * q) / 2 := by
  have : p * q = (g * p) * (g⁻¹ * q) := by
    rw [mul_mul_mul_comm, ENNReal.mul_inv_cancel hg0 hgt, one_mul]
  rw [this]
  exact sqrt_mul_le_add_half _ _

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Variational bound for the affinity**: `∫ (p q)^{1/2} dρ ≤ ½ (∫ g p dρ + ∫ g⁻¹ q dρ)` for measurable `g` with
values in `(0, ∞)`. -/
theorem lintegral_sqrt_mul_le_half (ρ : Measure α) {p q g : α → ℝ≥0∞} (hp : Measurable p) (hg : Measurable g)
    (hg0 : ∀ x, g x ≠ 0) (hgt : ∀ x, g x ≠ ∞) :
    ∫⁻ x, (p x * q x) ^ (1 / 2 : ℝ) ∂ρ ≤ (∫⁻ x, g x * p x ∂ρ + ∫⁻ x, (g x)⁻¹ * q x ∂ρ) / 2 := by
  calc ∫⁻ x, (p x * q x) ^ (1 / 2 : ℝ) ∂ρ ≤ ∫⁻ x, (g x * p x + (g x)⁻¹ * q x) / 2 ∂ρ :=
        lintegral_mono fun x => sqrt_mul_le_weighted _ _ _ (hg0 x) (hgt x)
    _ = (∫⁻ x, g x * p x ∂ρ + ∫⁻ x, (g x)⁻¹ * q x ∂ρ) / 2 := by
        simp_rw [ENNReal.div_eq_inv_mul]
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (f := fun a => g a * p a) (hg.mul hp)]

/-- `a (b/a)^{1/2} = (a b)^{1/2}` and `b (b/a)^{-1/2} = (a b)^{1/2}` for `a, b ∈ (0, ∞)`. -/
lemma mul_sqrt_div_eq (a b : ℝ≥0∞) (ha0 : a ≠ 0) (hat : a ≠ ∞) (hb0 : b ≠ 0) (hbt : b ≠ ∞) :
    a * (b / a) ^ (1 / 2 : ℝ) = (a * b) ^ (1 / 2 : ℝ) ∧
      ((b / a) ^ (1 / 2 : ℝ))⁻¹ * b = (a * b) ^ (1 / 2 : ℝ) := by
  have hh : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  set sa := a ^ (1 / 2 : ℝ)
  set sb := b ^ (1 / 2 : ℝ)
  have hsa0 : sa ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 ha0) hat).ne'
  have hsat : sa ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hat
  have hsb0 : sb ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hb0) hbt).ne'
  have hsbt : sb ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hbt
  have ea : a = sa * sa := by rw [← ENNReal.rpow_add _ _ ha0 hat, hh, ENNReal.rpow_one]
  have eb : b = sb * sb := by rw [← ENNReal.rpow_add _ _ hb0 hbt, hh, ENNReal.rpow_one]
  have ediv : (b / a) ^ (1 / 2 : ℝ) = sb * sa⁻¹ := by
    rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), div_eq_mul_inv]
  have emul : (a * b) ^ (1 / 2 : ℝ) = sa * sb := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  rw [ediv, emul]
  constructor
  · calc a * (sb * sa⁻¹) = sa * sb * (sa * sa⁻¹) := by rw [ea]; ring
      _ = sa * sb := by rw [ENNReal.mul_inv_cancel hsa0 hsat, mul_one]
  · rw [ENNReal.mul_inv (Or.inl hsb0) (Or.inl hsbt), inv_inv]
    calc sb⁻¹ * sa * b = sa * sb * (sb * sb⁻¹) := by rw [eb]; ring
      _ = sa * sb := by rw [ENNReal.mul_inv_cancel hsb0 hsbt, mul_one]

/-- **Data processing for the Hellinger affinity.** Let `P = ρ.withDensity p`, `Q = ρ.withDensity q` and let a
measurable `f` map them to `ρ'.withDensity p'` and `ρ'.withDensity q'`, where `p', q'` take values in `(0, ∞)`. Then
the affinity does not decrease: `∫ (p q)^{1/2} dρ ≤ ∫ (p' q')^{1/2} dρ'`. -/
theorem lintegral_sqrt_mul_le_of_map (ρ : Measure α) (ρ' : Measure β) {p q : α → ℝ≥0∞} {p' q' : β → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q) (hp' : Measurable p') (hq' : Measurable q')
    {f : α → β} (hf : Measurable f)
    (hP : (ρ.withDensity p).map f = ρ'.withDensity p') (hQ : (ρ.withDensity q).map f = ρ'.withDensity q')
    (hp'0 : ∀ y, p' y ≠ 0) (hp't : ∀ y, p' y ≠ ∞) (hq'0 : ∀ y, q' y ≠ 0) (hq't : ∀ y, q' y ≠ ∞) :
    ∫⁻ x, (p x * q x) ^ (1 / 2 : ℝ) ∂ρ ≤ ∫⁻ y, (p' y * q' y) ^ (1 / 2 : ℝ) ∂ρ' := by
  set g : β → ℝ≥0∞ := fun y => (q' y / p' y) ^ (1 / 2 : ℝ)
  have hgm : Measurable g := (hq'.div hp').pow_const _
  have hd0 : ∀ y, q' y / p' y ≠ 0 := fun y => by
    rw [ne_eq, ENNReal.div_eq_zero_iff, not_or]; exact ⟨hq'0 y, hp't y⟩
  have hdt : ∀ y, q' y / p' y ≠ ∞ := fun y => ENNReal.div_ne_top (hq't y) (hp'0 y)
  have hg0 : ∀ y, g y ≠ 0 := fun y =>
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (hd0 y)) (hdt y)).ne'
  have hgt : ∀ y, g y ≠ ∞ := fun y => ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hdt y)
  have h1 := lintegral_sqrt_mul_le_half ρ (q := q) hp (hgm.comp hf) (fun x => hg0 (f x)) (fun x => hgt (f x))
  have e1 : ∫⁻ x, g (f x) * p x ∂ρ = ∫⁻ y, (p' y * q' y) ^ (1 / 2 : ℝ) ∂ρ' := by
    simp_rw [mul_comm (g (f _))]
    change ∫⁻ x, (p * (g ∘ f)) x ∂ρ = _
    rw [← lintegral_withDensity_eq_lintegral_mul₀' hp.aemeasurable, Function.comp_def, ← lintegral_map hgm hf, hP,
      lintegral_withDensity_eq_lintegral_mul _ hp' hgm]
    · refine lintegral_congr fun y => ?_
      exact (mul_sqrt_div_eq _ _ (hp'0 y) (hp't y) (hq'0 y) (hq't y)).1
    · exact ((hgm.comp hf).aemeasurable)
  have e2 : ∫⁻ x, (g (f x))⁻¹ * q x ∂ρ = ∫⁻ y, (p' y * q' y) ^ (1 / 2 : ℝ) ∂ρ' := by
    simp_rw [mul_comm (g (f _))⁻¹]
    change ∫⁻ x, (q * (g⁻¹ ∘ f)) x ∂ρ = _
    rw [← lintegral_withDensity_eq_lintegral_mul₀' hq.aemeasurable, Function.comp_def, ← lintegral_map hgm.inv hf, hQ,
      lintegral_withDensity_eq_lintegral_mul _ hq' hgm.inv]
    · refine lintegral_congr fun y => ?_
      rw [Pi.mul_apply, mul_comm]
      exact (mul_sqrt_div_eq _ _ (hp'0 y) (hp't y) (hq'0 y) (hq't y)).2
    · exact ((hgm.inv.comp hf).aemeasurable)
  simp only [Function.comp_apply] at h1
  rw [e1, e2, ← two_mul, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top] at h1
  exact h1

end GaussianLean.Density
