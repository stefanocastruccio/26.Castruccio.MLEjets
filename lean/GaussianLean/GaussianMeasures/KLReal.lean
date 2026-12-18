import Mathlib

/-!
# Kullback–Leibler divergence between two real Gaussian laws

`klDiv (gaussianReal m₁ v₁) (gaussianReal m₀ v₀) = ½ (v₁/v₀ - 1 - log (v₁/v₀) + (m₁ - m₀)²/v₀)` for nonzero variances.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

variable {m₀ m₁ : ℝ} {v₀ v₁ : ℝ≥0}

/-- The log-density ratio, explicitly. -/
noncomputable def gaussLogRatio (m₁ : ℝ) (v₁ : ℝ≥0) (m₀ : ℝ) (v₀ : ℝ≥0) (x : ℝ) : ℝ :=
  (1 / 2) * Real.log (v₀ / v₁) - (x - m₁) ^ 2 / (2 * v₁) + (x - m₀) ^ 2 / (2 * v₀)

lemma log_gaussianPDFReal_div (hv₁ : v₁ ≠ 0) (hv₀ : v₀ ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal m₁ v₁ x / gaussianPDFReal m₀ v₀ x) = gaussLogRatio m₁ v₁ m₀ v₀ x := by
  have h1 : (0 : ℝ) < v₁ := by positivity
  have h0 : (0 : ℝ) < v₀ := by positivity
  rw [Real.log_div (gaussianPDFReal_pos _ _ _ hv₁).ne' (gaussianPDFReal_pos _ _ _ hv₀).ne']
  simp only [gaussianPDFReal]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_inv, Real.log_inv, Real.log_sqrt (by positivity),
    Real.log_sqrt (by positivity)]
  unfold gaussLogRatio
  rw [Real.log_div h0.ne' h1.ne', Real.log_mul (by positivity) h1.ne', Real.log_mul (by positivity) h0.ne']
  ring

lemma llr_gaussianReal (hv₁ : v₁ ≠ 0) (hv₀ : v₀ ≠ 0) :
    llr (gaussianReal m₁ v₁) (gaussianReal m₀ v₀) =ᵐ[gaussianReal m₁ v₁] gaussLogRatio m₁ v₁ m₀ v₀ := by
  have hac : gaussianReal m₁ v₁ ≪ gaussianReal m₀ v₀ :=
    (gaussianReal_absolutelyContinuous m₁ hv₁).trans (gaussianReal_absolutelyContinuous' m₀ hv₀)
  have h := Measure.rnDeriv_eq_div (gaussianReal_absolutelyContinuous m₁ hv₁)
    (gaussianReal_absolutelyContinuous m₀ hv₀)
  have ac1 := gaussianReal_absolutelyContinuous m₁ hv₁
  filter_upwards [hac.ae_le h, ac1.ae_le (rnDeriv_gaussianReal m₁ v₁),
    ac1.ae_le (rnDeriv_gaussianReal m₀ v₀)]
    with x hx h1 h0
  rw [llr_def]
  simp only
  rw [hx, h1, h0, ENNReal.toReal_div]
  simp only [toReal_gaussianPDF]
  exact log_gaussianPDFReal_div hv₁ hv₀ x

lemma integrable_sq_sub_gaussianReal (c : ℝ) :
    Integrable (fun x => (x - c) ^ 2) (gaussianReal m₁ v₁) := by
  have h : MemLp (fun x : ℝ => x - c) 2 (gaussianReal m₁ v₁) :=
    (memLp_id_gaussianReal 2).sub (memLp_const c)
  exact h.integrable_sq

lemma integral_sq_sub_gaussianReal (c : ℝ) :
    ∫ x, (x - c) ^ 2 ∂gaussianReal m₁ v₁ = v₁ + (m₁ - c) ^ 2 := by
  have hint : Integrable (fun x : ℝ => x) (gaussianReal m₁ v₁) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  have hvar : ∫ x, (x - m₁) ^ 2 ∂gaussianReal m₁ v₁ = v₁ := by
    have := variance_eq_integral (X := id) (μ := gaussianReal m₁ v₁) measurable_id.aemeasurable
    simp only [id] at this
    rw [variance_id_gaussianReal, integral_id_gaussianReal] at this
    exact this.symm
  have hmean : ∫ x, (x - m₁) ∂gaussianReal m₁ v₁ = 0 := by
    rw [integral_sub hint (integrable_const _), integral_id_gaussianReal]; simp
  have e : (fun x => (x - c) ^ 2) =
      fun x => ((x - m₁) ^ 2 + 2 * (m₁ - c) * (x - m₁)) + (m₁ - c) ^ 2 := by funext x; ring
  have i1 : Integrable (fun x => (x - m₁) ^ 2) (gaussianReal m₁ v₁) := integrable_sq_sub_gaussianReal m₁
  have i2 : Integrable (fun x => 2 * (m₁ - c) * (x - m₁)) (gaussianReal m₁ v₁) :=
    (hint.sub (integrable_const _)).const_mul _
  have s1 := integral_add (μ := gaussianReal m₁ v₁) (i1.add i2) (integrable_const ((m₁ - c) ^ 2))
  have s2 := integral_add (μ := gaussianReal m₁ v₁) i1 i2
  simp only [Pi.add_apply] at s1 s2
  rw [e, s1, s2, integral_const_mul, hvar, hmean]
  simp

lemma integral_gaussLogRatio (hv₁ : v₁ ≠ 0) (hv₀ : v₀ ≠ 0) :
    Integrable (gaussLogRatio m₁ v₁ m₀ v₀) (gaussianReal m₁ v₁) ∧
    ∫ x, gaussLogRatio m₁ v₁ m₀ v₀ x ∂gaussianReal m₁ v₁ =
      (1 / 2) * ((v₁ : ℝ) / v₀ - 1 - Real.log ((v₁ : ℝ) / v₀) + (m₁ - m₀) ^ 2 / v₀) := by
  have h1 : (0 : ℝ) < v₁ := by positivity
  have h0 : (0 : ℝ) < v₀ := by positivity
  have i1 := (integrable_sq_sub_gaussianReal (m₁ := m₁) (v₁ := v₁) m₁).div_const (2 * (v₁ : ℝ))
  have i0 := (integrable_sq_sub_gaussianReal (m₁ := m₁) (v₁ := v₁) m₀).div_const (2 * (v₀ : ℝ))
  have ic := integrable_const (μ := gaussianReal m₁ v₁) ((1 / 2) * Real.log ((v₀ : ℝ) / v₁))
  have hI : Integrable (gaussLogRatio m₁ v₁ m₀ v₀) (gaussianReal m₁ v₁) := (ic.sub i1).add i0
  refine ⟨hI, ?_⟩
  have s1 := integral_add (μ := gaussianReal m₁ v₁) (ic.sub i1) i0
  have s2 := integral_sub (μ := gaussianReal m₁ v₁) ic i1
  simp only [Pi.add_apply, Pi.sub_apply] at s1 s2
  unfold gaussLogRatio
  rw [s1, s2, integral_div, integral_div, integral_sq_sub_gaussianReal, integral_sq_sub_gaussianReal]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [Real.log_div h0.ne' h1.ne', Real.log_div h1.ne' h0.ne']
  field_simp
  ring

theorem klDiv_gaussianReal (hv₁ : v₁ ≠ 0) (hv₀ : v₀ ≠ 0) :
    InformationTheory.klDiv (gaussianReal m₁ v₁) (gaussianReal m₀ v₀) =
      ENNReal.ofReal ((1 / 2) * ((v₁ : ℝ) / v₀ - 1 - Real.log ((v₁ : ℝ) / v₀) + (m₁ - m₀) ^ 2 / v₀)) := by
  have hac : gaussianReal m₁ v₁ ≪ gaussianReal m₀ v₀ :=
    (gaussianReal_absolutelyContinuous m₁ hv₁).trans (gaussianReal_absolutelyContinuous' m₀ hv₀)
  obtain ⟨hI, hval⟩ := integral_gaussLogRatio (m₁ := m₁) (m₀ := m₀) hv₁ hv₀
  have hllr := llr_gaussianReal (m₁ := m₁) (m₀ := m₀) hv₁ hv₀
  have hint : Integrable (llr (gaussianReal m₁ v₁) (gaussianReal m₀ v₀)) (gaussianReal m₁ v₁) :=
    hI.congr hllr.symm
  have hne := InformationTheory.klDiv_ne_top hac hint
  have hre := InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)
  rw [integral_congr_ae hllr, hval] at hre
  rw [← hre, ENNReal.ofReal_toReal hne]

end GaussianLean
