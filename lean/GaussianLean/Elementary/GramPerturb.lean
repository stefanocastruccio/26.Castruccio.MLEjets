import Mathlib

/-!
# Perturbation of Gram integrals under envelope bounds

Uniform continuity of an integrated Gram matrix `∫ S_a S_b dν` under a perturbation of the integrands that is small
relative to square-integrable envelopes (the Cauchy–Schwarz step of a uniform local expansion of a Whittle-type
information).

* `abs_div_sub_le_of_le`: `|x/y - x₀| ≤ (|x - x₀| + |x₀||y - 1|)/c` for `y ≥ c > 0` (perturbation of a quotient
  `∂r/(1+r)` around `r = 0`).
* `abs_mul_sub_mul_le_env`: if `|S⁰_a| ≤ KM_a`, `|S_a - S⁰_a| ≤ δM_a` (same for `b`), then
  `|S_aS_b - S⁰_aS⁰_b| ≤ δ(2K+δ)/2 (M_a² + M_b²)`.
* `abs_integral_mul_sub_le_env`: the integrated form,
  `|∫S_aS_b - ∫S⁰_aS⁰_b| ≤ δ(2K+δ)/2 (∫M_a² + ∫M_b²)`.
* `eventually_entry_le_of_tendsto`: a matrix sequence tending to `0` is eventually entrywise `≤ ε`.
-/

namespace GaussianLean

open MeasureTheory

/-- Perturbation of a quotient: for `y ≥ c > 0`, `|x/y - x₀| ≤ (|x - x₀| + |x₀||y - 1|)/c`. -/
theorem abs_div_sub_le_of_le {x x0 y c : ℝ} (hc : 0 < c) (hy : c ≤ y) :
    |x / y - x0| ≤ (|x - x0| + |x0| * |y - 1|) / c := by
  have hy0 : 0 < y := hc.trans_le hy
  have e : x / y - x0 = ((x - x0) - x0 * (y - 1)) / y := by field_simp; ring
  rw [e, abs_div, abs_of_pos hy0]
  have hn : |(x - x0) - x0 * (y - 1)| ≤ |x - x0| + |x0| * |y - 1| := by
    rw [← abs_mul]; exact abs_sub _ _
  calc |(x - x0) - x0 * (y - 1)| / y ≤ (|x - x0| + |x0| * |y - 1|) / y := by gcongr
    _ ≤ (|x - x0| + |x0| * |y - 1|) / c := by gcongr

/-- Pointwise perturbation of a product under envelope bounds. -/
theorem abs_mul_sub_mul_le_env {Sa Sb S0a S0b Ma Mb K δ : ℝ} (hMa : 0 ≤ Ma) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) (h0a : |S0a| ≤ K * Ma) (h0b : |S0b| ≤ K * Mb) (hda : |Sa - S0a| ≤ δ * Ma)
    (hdb : |Sb - S0b| ≤ δ * Mb) :
    |Sa * Sb - S0a * S0b| ≤ δ * (2 * K + δ) / 2 * (Ma ^ 2 + Mb ^ 2) := by
  have hSb : |Sb| ≤ (K + δ) * Mb := by
    have : |Sb| ≤ |Sb - S0b| + |S0b| := by
      have := abs_add_le (Sb - S0b) S0b; simpa using this
    linarith
  have e : Sa * Sb - S0a * S0b = (Sa - S0a) * Sb + S0a * (Sb - S0b) := by ring
  have h1 : |(Sa - S0a) * Sb| ≤ δ * Ma * ((K + δ) * Mb) := by
    rw [abs_mul]; exact mul_le_mul hda hSb (abs_nonneg _) (mul_nonneg hδ hMa)
  have h2 : |S0a * (Sb - S0b)| ≤ K * Ma * (δ * Mb) := by
    rw [abs_mul]; exact mul_le_mul h0a hdb (abs_nonneg _) (mul_nonneg hK hMa)
  have h3 : Ma * Mb ≤ (Ma ^ 2 + Mb ^ 2) / 2 := by nlinarith [sq_nonneg (Ma - Mb)]
  have hc : 0 ≤ δ * (2 * K + δ) := by positivity
  rw [e]
  calc |(Sa - S0a) * Sb + S0a * (Sb - S0b)| ≤ |(Sa - S0a) * Sb| + |S0a * (Sb - S0b)| := abs_add_le _ _
    _ ≤ δ * (2 * K + δ) * (Ma * Mb) := by nlinarith
    _ ≤ δ * (2 * K + δ) * ((Ma ^ 2 + Mb ^ 2) / 2) := mul_le_mul_of_nonneg_left h3 hc
    _ = _ := by ring

/-- **Gram integrals under envelope perturbations**: if `|S⁰_a| ≤ KM_a`, `|S_a - S⁰_a| ≤ δM_a` a.e. (same for `b`), the
products `S_aS_b`, `S⁰_aS⁰_b` and `M_a²`, `M_b²` integrable, then `|∫S_aS_b - ∫S⁰_aS⁰_b| ≤ δ(2K+δ)/2 (∫M_a² + ∫M_b²)`. -/
theorem abs_integral_mul_sub_le_env {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {Sa Sb S0a S0b Ma Mb : α → ℝ} {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hi : Integrable (fun x => Sa x * Sb x) ν) (hi0 : Integrable (fun x => S0a x * S0b x) ν)
    (hia : Integrable (fun x => Ma x ^ 2) ν) (hib : Integrable (fun x => Mb x ^ 2) ν)
    (hpt : ∀ᵐ x ∂ν, 0 ≤ Ma x ∧ 0 ≤ Mb x ∧ |S0a x| ≤ K * Ma x ∧ |S0b x| ≤ K * Mb x ∧
      |Sa x - S0a x| ≤ δ * Ma x ∧ |Sb x - S0b x| ≤ δ * Mb x) :
    |∫ x, Sa x * Sb x ∂ν - ∫ x, S0a x * S0b x ∂ν| ≤
      δ * (2 * K + δ) / 2 * (∫ x, Ma x ^ 2 ∂ν + ∫ x, Mb x ^ 2 ∂ν) := by
  rw [← integral_sub hi hi0, ← integral_add hia hib, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
    ((hia.add hib).const_mul _) ?_)
  filter_upwards [hpt] with x ⟨h1, _, h3, h4, h5, h6⟩
  exact abs_mul_sub_mul_le_env h1 hK hδ h3 h4 h5 h6

/-- Entrywise smallness of a matrix sequence tending to `0`. -/
lemma eventually_entry_le_of_tendsto {q : ℕ} {X : ℕ → Matrix (Fin q) (Fin q) ℝ} (hX : Filter.Tendsto X Filter.atTop (nhds 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in Filter.atTop, ∀ i j, |X n i j| ≤ ε := by
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  have h1 : Filter.Tendsto (fun n => X n i j) Filter.atTop (nhds ((0 : Matrix (Fin q) (Fin q) ℝ) i j)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hX i) j
  rw [Matrix.zero_apply] at h1
  filter_upwards [Metric.tendsto_nhds.1 h1 ε hε] with n hn
  rw [Real.dist_eq, sub_zero] at hn; exact hn.le

end GaussianLean
