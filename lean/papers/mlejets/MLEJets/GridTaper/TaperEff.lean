import Microergodic.GRLimit

/-!
# The taper efficiency `eff_tap = (∫χ²)²/(|D|∫χ⁴) ≤ 1` (`cor:closedform`(a))

Main text, `cor:closedform`(a): "the efficiency is the taper efficiency `eff_tap = (∫χ²)²/(|D|∫χ⁴) ≤ 1`, equal to one
only for a flat taper"; proof of `cor:closedform` (`supp/part3.tex`, Section `sec:proofs-cor`):
`κ_χ = L^d/(|D|eff(χ))`.

* `effTap`: `(∫χ²)²/(|D|∫χ⁴)`.
* `effTap_le_one`: `eff_tap ≤ 1` for a taper vanishing off `D` (`|D| < ∞`), by `∫_D(χ² − m)² ≥ 0`, `m = ∫χ²/|D|`.
* `effTap_eq_one`: `eff_tap = 1` forces `χ² = m` a.e. on `D` (a flat taper).
* `kappaChi_eq_effTap`: `κ_χ = L^d/(|D| eff_tap)` (`Microergodic.kappaChi`, the companion's constant).

No `sorry`, no `axiom`.
-/

open MeasureTheory

namespace MLEJets.TaperEff

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The taper efficiency `(∫χ²)²/(|D|∫χ⁴)`, `|D| = μ.real D`. -/
noncomputable def effTap (μ : Measure α) (χ : α → ℝ) (D : Set α) : ℝ :=
  (∫ x, χ x ^ 2 ∂μ) ^ 2 / (μ.real D * ∫ x, χ x ^ 4 ∂μ)

/-- `∫_D (χ² − m)² = ∫χ⁴ − 2m∫χ² + m²|D|` for a taper vanishing off `D`. -/
lemma integral_sq_dev {χ : α → ℝ} {D : Set α} (hD : MeasurableSet D) (hDf : μ D ≠ ⊤)
    (h2 : Integrable (fun x => χ x ^ 2) μ) (h4 : Integrable (fun x => χ x ^ 4) μ) (hχ : ∀ x ∉ D, χ x = 0) (m : ℝ) :
    ∫ x in D, (χ x ^ 2 - m) ^ 2 ∂μ = (∫ x, χ x ^ 4 ∂μ) - 2 * m * (∫ x, χ x ^ 2 ∂μ) + m ^ 2 * μ.real D := by
  have e2 : ∫ x in D, χ x ^ 2 ∂μ = ∫ x, χ x ^ 2 ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hχ x hx]
  have e4 : ∫ x in D, χ x ^ 4 ∂μ = ∫ x, χ x ^ 4 ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hχ x hx]
  have hc : IntegrableOn (fun _ => m ^ 2) D μ := integrableOn_const hDf
  have i2 : IntegrableOn (fun x => 2 * m * χ x ^ 2) D μ := (h2.const_mul (2 * m)).integrableOn
  have i4 : IntegrableOn (fun x => χ x ^ 4) D μ := h4.integrableOn
  have hpt : (fun x => (χ x ^ 2 - m) ^ 2) = fun x => χ x ^ 4 - 2 * m * χ x ^ 2 + m ^ 2 := by
    ext x; ring
  have i42 : IntegrableOn (fun x => χ x ^ 4 - 2 * m * χ x ^ 2) D μ := i4.sub i2
  rw [hpt, integral_add i42 hc, integral_sub i4 i2, integral_const_mul, e2, e4, setIntegral_const,
    smul_eq_mul]
  ring

/-- **`eff_tap ≤ 1`** for a taper vanishing off `D`, `0 < |D| < ∞`. -/
theorem effTap_le_one {χ : α → ℝ} {D : Set α} (hD : MeasurableSet D) (hDf : μ D ≠ ⊤) (hD0 : 0 < μ.real D)
    (h2 : Integrable (fun x => χ x ^ 2) μ) (h4 : Integrable (fun x => χ x ^ 4) μ) (hχ : ∀ x ∉ D, χ x = 0) :
    effTap μ χ D ≤ 1 := by
  set I2 := ∫ x, χ x ^ 2 ∂μ
  set I4 := ∫ x, χ x ^ 4 ∂μ
  set V := μ.real D
  have hdev := integral_sq_dev hD hDf h2 h4 hχ (I2 / V)
  have h0 : 0 ≤ ∫ x in D, (χ x ^ 2 - I2 / V) ^ 2 ∂μ := setIntegral_nonneg hD fun x _ => sq_nonneg _
  have key : I2 ^ 2 ≤ V * I4 := by
    have : I4 - 2 * (I2 / V) * I2 + (I2 / V) ^ 2 * V = I4 - I2 ^ 2 / V := by field_simp; ring
    rw [this] at hdev
    rw [hdev, sub_nonneg, div_le_iff₀ hD0] at h0
    linarith
  unfold effTap
  rcases (mul_nonneg hD0.le (integral_nonneg fun x => by positivity : (0:ℝ) ≤ I4)).lt_or_eq with hp | hz
  · rw [div_le_one hp]; exact key
  · rw [← hz, div_zero]; exact zero_le_one

/-- **`eff_tap = 1` only for a flat taper**: then `χ² = ∫χ²/|D|` a.e. on `D`. -/
theorem effTap_eq_one {χ : α → ℝ} {D : Set α} (hD : MeasurableSet D) (hDf : μ D ≠ ⊤) (hD0 : 0 < μ.real D)
    (h2 : Integrable (fun x => χ x ^ 2) μ) (h4 : Integrable (fun x => χ x ^ 4) μ) (hχ : ∀ x ∉ D, χ x = 0)
    (h1 : effTap μ χ D = 1) :
    ∀ᵐ x ∂(μ.restrict D), χ x ^ 2 = (∫ y, χ y ^ 2 ∂μ) / μ.real D := by
  set I2 := ∫ x, χ x ^ 2 ∂μ
  set I4 := ∫ x, χ x ^ 4 ∂μ
  set V := μ.real D
  have hp : V * I4 ≠ 0 := by
    intro h; unfold effTap at h1; rw [h, div_zero] at h1; exact zero_ne_one h1
  have hI : I4 = I2 ^ 2 / V := by
    unfold effTap at h1; rw [div_eq_one_iff_eq hp] at h1
    field_simp; linarith
  have hdev := integral_sq_dev hD hDf h2 h4 hχ (I2 / V)
  have hz : ∫ x in D, (χ x ^ 2 - I2 / V) ^ 2 ∂μ = 0 := by
    rw [hdev]; change I4 - 2 * (I2 / V) * I2 + (I2 / V) ^ 2 * V = 0
    rw [hI]; field_simp; ring
  have hint : Integrable (fun x => (χ x ^ 2 - I2 / V) ^ 2) (μ.restrict D) := by
    have hpt : (fun x => (χ x ^ 2 - I2 / V) ^ 2) = fun x => χ x ^ 4 - 2 * (I2 / V) * χ x ^ 2 + (I2 / V) ^ 2 := by
      ext x; ring
    rw [hpt]
    exact (h4.integrableOn.sub (h2.const_mul _).integrableOn).add (integrableOn_const hDf)
  have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).1 hz
  filter_upwards [this] with x hx
  simpa [sub_eq_zero] using hx

/-- **`κ_χ = L^d/(|D| eff_tap)`** (the companion's `kappaChi`; proof of `cor:closedform`). -/
theorem kappaChi_eq_effTap {d : ℕ} (χ : GaussianLean.Freq d → ℝ) (L : ℝ) (D : Set (GaussianLean.Freq d))
    (hD0 : 0 < volume.real D) (h2 : 0 < ∫ x, χ x ^ 2) (h4 : 0 < ∫ x, χ x ^ 4) :
    Microergodic.kappaChi χ L = L ^ d / (volume.real D * effTap volume χ D) := by
  unfold Microergodic.kappaChi effTap
  field_simp

end MLEJets.TaperEff
