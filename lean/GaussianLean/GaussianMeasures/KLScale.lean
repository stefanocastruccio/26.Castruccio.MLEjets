import GaussianLean.GaussianMeasures.KLComparison

/-!
# Kullback–Leibler divergence between centred Gaussians with proportional covariances

* `klDiv_multivariateGaussian_smul`: `KL(N(0,cΣ) ‖ N(0,Σ)) = (n/2)(c - 1 - log c)` for `Σ ≻ 0`, `c > 0`;
* `klDiv_multivariateGaussian_exp_smul`: with `c = eᵗ`, `KL = (n/2)(eᵗ - 1 - t)`;
* `sq_le_sq_exp_sub_one`: `e^{-2T}t² ≤ (eᵗ - 1)²` for `|t| ≤ T`;
* `klDiv_multivariateGaussian_exp_smul_ge`: `KL(N(0,eᵗΣ) ‖ N(0,Σ)) ≥ κ_T (n/2) t²` for `|t| ≤ T`,
  `κ_T = e^{-2T}/(√(e^T)+1)²` (from the comparison `klDiv_multivariateGaussian_comparable`).

No `sorry`, no `axiom`.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped NNReal ENNReal

variable {n : ℕ}

/-- A congruence `B` whitening `Σ` puts `cΣ` on the diagonal `c`. -/
lemma whiten_smul {S B : Matrix (Fin n) (Fin n) ℝ} (hB0 : B * S * Bᵀ = 1) (c : ℝ) :
    B * (c • S) * Bᵀ = diagonal fun _ => c := by
  rw [Matrix.mul_smul, Matrix.smul_mul, hB0]
  ext i j
  by_cases h : i = j <;> simp [h, diagonal]

/-- **`KL(N(0,cΣ) ‖ N(0,Σ)) = (n/2)(c - 1 - log c)`.** -/
theorem klDiv_multivariateGaussian_smul (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) {c : ℝ} (hc : 0 < c) :
    (klDiv (multivariateGaussian 0 (c • S)) (multivariateGaussian 0 S)).toReal =
      (n / 2) * (c - 1 - Real.log c) := by
  obtain ⟨B, hB, hB0, -, -, -⟩ := exists_simultaneous_diag S S hS hS
  have h₁ : B * (c • S) * Bᵀ = diagonal fun _ => ((Real.toNNReal c : ℝ≥0) : ℝ) := by
    rw [whiten_smul hB0, Real.coe_toNNReal _ hc.le]
  rw [klDiv_multivariateGaussian S (c • S) B hS.posSemidef (hS.smul hc).posSemidef hB _
    (fun _ => by simpa using hc) hB0 h₁]
  simp [Real.coe_toNNReal _ hc.le]
  ring

/-- **`KL(N(0,eᵗΣ) ‖ N(0,Σ)) = (n/2)(eᵗ - 1 - t)`** (the scale family). -/
theorem klDiv_multivariateGaussian_exp_smul (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (t : ℝ) :
    (klDiv (multivariateGaussian 0 (Real.exp t • S)) (multivariateGaussian 0 S)).toReal =
      (n / 2) * (Real.exp t - 1 - t) := by
  rw [klDiv_multivariateGaussian_smul S hS (Real.exp_pos t), Real.log_exp]

/-- `e^{-2T}t² ≤ (eᵗ - 1)²` for `|t| ≤ T`. -/
lemma sq_le_sq_exp_sub_one {t T : ℝ} (ht : |t| ≤ T) : Real.exp (-2 * T) * t ^ 2 ≤ (Real.exp t - 1) ^ 2 := by
  have hT : -T ≤ t := by linarith [neg_abs_le t]
  have hT' : t ≤ T := (le_abs_self t).trans ht
  rcases le_total 0 t with h | h
  · have h1 : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    have h2 : Real.exp (-2 * T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg t])
    nlinarith [sq_nonneg t]
  · -- `1 - eᵗ = eᵗ(e^{-t} - 1) ≥ eᵗ(-t) ≥ e^{-T}(-t) ≥ 0`
    have h1 : -t ≤ Real.exp (-t) - 1 := by linarith [Real.add_one_le_exp (-t)]
    have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-T) ≤ Real.exp t := Real.exp_le_exp.2 hT
    have h3 : Real.exp (-T) * (-t) ≤ 1 - Real.exp t := by
      have hp := Real.exp_pos t
      calc Real.exp (-T) * (-t) ≤ Real.exp t * (-t) := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ ≤ Real.exp t * (Real.exp (-t) - 1) := mul_le_mul_of_nonneg_left h1 hp.le
        _ = 1 - Real.exp t := by rw [mul_sub, he, mul_one]
    have h4 : 0 ≤ Real.exp (-T) * (-t) := mul_nonneg (Real.exp_pos _).le (by linarith)
    have e2 : Real.exp (-2 * T) = Real.exp (-T) ^ 2 := by rw [← Real.exp_natCast_mul]; ring_nf
    rw [e2]
    nlinarith [mul_le_mul h3 h3 h4 (h4.trans h3)]

/-- **Quadratic lower bound on a compact range of scales**: for `|t| ≤ T`,
`KL(N(0,eᵗΣ) ‖ N(0,Σ)) ≥ κ_T (n/2) t²` with `κ_T = e^{-2T}/(√(e^T)+1)² > 0`. -/
theorem klDiv_multivariateGaussian_exp_smul_ge (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) {t T : ℝ}
    (ht : |t| ≤ T) :
    Real.exp (-2 * T) / (Real.sqrt (Real.exp T) + 1) ^ 2 * ((n / 2) * t ^ 2) ≤
      (klDiv (multivariateGaussian 0 (Real.exp t • S)) (multivariateGaussian 0 S)).toReal := by
  obtain ⟨B, hB, hB0, -, -, -⟩ := exists_simultaneous_diag S S hS hS
  have hT : -T ≤ t := by linarith [neg_abs_le t]
  have hT' : t ≤ T := (le_abs_self t).trans ht
  have hc := (klDiv_multivariateGaussian_comparable S (Real.exp t • S) B hS (hS.smul (Real.exp_pos t)) hB
    (fun _ => Real.exp t) (Real.exp_pos (-T)) (fun _ => ⟨Real.exp_le_exp.2 hT, Real.exp_le_exp.2 hT'⟩) hB0
    (whiten_smul hB0 _)).1
  refine le_trans ?_ hc
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hq := sq_le_sq_exp_sub_one ht
  have hd : 0 < (Real.sqrt (Real.exp T) + 1) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left hq hn]

end GaussianLean
