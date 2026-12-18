import AsymptoticStats.ChaosMoments
import GaussianLean.Densities.Likelihood

/-!
# Score and Fisher information of a Gaussian covariance model (`lem:lk-quad` of the MLE-jets paper)

For `Y ~ N(0,Σ)` and a symmetric direction `Σ'ₐ`, the score of `t ↦ log φ_{Σ + tΣ'ₐ}` at `t = 0` is
`sₐ(y) = ½(yᵀΣ⁻¹Σ'ₐΣ⁻¹y - tr(Σ⁻¹Σ'ₐ))` (`GaussianLean.lk_quad_score`, Jacobi's formula). Here:

* `gaussScore_mean`: `E sₐ = 0`;
* `deriv_log_mvGaussianPDFReal_sub`: the pathwise score, `d/dt[log φ_{Σ(t)}(y) - c]|_{t=0} = gaussScore Σ(0) Σ'(0) y`;
  `gaussScore_smul`: linearity in the direction;
* `gaussScore_info`: `E[sₐ s_b] = ½ tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)` (the information formula of `eq:lk-scorep`; in the whitened
  coordinates of `GaussianLean.lk_score_coords` it is `½tr((I+E)⁻¹Bₐ(I+E)⁻¹B_b)`);
* `chaos_moment_le`: for `X = YᵀMY - tr(MΣ)` (an element of the second Wiener chaos of `Y`, `M` symmetric) and
  `p > 0`, `E|X|ᵖ ≤ K(p)(E X²)^{p/2}`, with `E X² = 2tr(MΣMΣ)` (`integral_quadForm_mul`) and `K(p) = chaosConst p`
  (`lintegral_enorm_quadForm_sub_rpow_le`): the moment bound of `lem:lk-quad` (`[Janson 1997, Theorem 5.10]`)
  for the finite-dimensional second chaos.

No `sorry`, no `axiom`.
-/

namespace AsymptoticStats

open MeasureTheory ProbabilityTheory Matrix GaussianLean

variable {n : ℕ}

/-- The score in the direction `D`: `½(yᵀΣ⁻¹DΣ⁻¹y - tr(Σ⁻¹D))`. -/
noncomputable def gaussScore (Sig D : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * (quadForm (Sig⁻¹ * D * Sig⁻¹) y - (Sig⁻¹ * D).trace)

lemma symm_sandwich {Sig D : Matrix (Fin n) (Fin n) ℝ} (hS : Sig.PosDef) (hD : Dᵀ = D) :
    (Sig⁻¹ * D * Sig⁻¹)ᵀ = Sig⁻¹ * D * Sig⁻¹ := by
  have hSt : Sigᵀ = Sig := hS.isHermitian.eq
  have hit : (Sig⁻¹)ᵀ = Sig⁻¹ := by rw [transpose_nonsing_inv, hSt]
  rw [transpose_mul, transpose_mul, hit, hD, Matrix.mul_assoc]

lemma sandwich_mul_self {Sig D : Matrix (Fin n) (Fin n) ℝ} (hS : Sig.PosDef) :
    Sig⁻¹ * D * Sig⁻¹ * Sig = Sig⁻¹ * D := by
  have hdet : IsUnit Sig.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  rw [Matrix.mul_assoc (Sig⁻¹ * D), nonsing_inv_mul Sig hdet, Matrix.mul_one]

/-- The score is linear in the direction: `gaussScore Σ (c•D) y = c * gaussScore Σ D y`. -/
lemma gaussScore_smul (Sig D : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gaussScore Sig (c • D) y = c * gaussScore Sig D y := by
  simp only [gaussScore, Matrix.mul_smul, Matrix.smul_mul, quadForm_smul, trace_smul, smul_eq_mul]
  ring

lemma gaussScore_eq_div (Sig D : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gaussScore Sig D y = (quadForm (Sig⁻¹ * D * Sig⁻¹) y - (Sig⁻¹ * D).trace) / 2 := by
  rw [gaussScore]; ring

section PathScore

open GaussianLean.Density
open scoped Matrix.Norms.L2Operator

/-- **Pathwise Gaussian score**: if `t ↦ Σ(t)` has derivative `D` at `0` and `Σ(0)` is positive definite, then
`d/dt [log φ_{Σ(t)}(y) - c] = gaussScore Σ(0) D y` at `0`, for every `y` and constant `c`
(from `GaussianLean.hasDerivAt_log_mvGaussianPDFReal`). -/
lemma deriv_log_mvGaussianPDFReal_sub {Sig : ℝ → Matrix (Fin n) (Fin n) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hd : HasDerivAt Sig D 0) (hpos : (Sig 0).PosDef) (y : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    deriv (fun t => Real.log (mvGaussianPDFReal (Sig t) y) - c) 0 = gaussScore (Sig 0) D y := by
  have h := (hasDerivAt_log_mvGaussianPDFReal hd hpos y).sub_const c
  rw [h.deriv, gaussScore, quadForm]

end PathScore

/-- **The score has mean zero** under `N(0,Σ)`. -/
theorem gaussScore_mean {Sig D : Matrix (Fin n) (Fin n) ℝ} (hS : Sig.PosDef) (hD : Dᵀ = D) :
    ∫ y, gaussScore Sig D y ∂multivariateGaussian 0 Sig = 0 := by
  unfold gaussScore
  have h := integral_quadForm_sub Sig _ hS.posSemidef (symm_sandwich hS hD)
  rw [sandwich_mul_self hS] at h
  rw [integral_const_mul, h, mul_zero]

/-- **Fisher information** (`eq:lk-scorep`): `E[sₐ s_b] = ½ tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)` under `N(0,Σ)`. -/
theorem gaussScore_info {Sig Da Db : Matrix (Fin n) (Fin n) ℝ} (hS : Sig.PosDef) (ha : Daᵀ = Da)
    (hb : Dbᵀ = Db) :
    ∫ y, gaussScore Sig Da y * gaussScore Sig Db y ∂multivariateGaussian 0 Sig =
      (1 / 2) * (Sig⁻¹ * Da * Sig⁻¹ * Db).trace := by
  unfold gaussScore
  have e : ∀ y, (1 / 2 * (quadForm (Sig⁻¹ * Da * Sig⁻¹) y - (Sig⁻¹ * Da).trace)) *
      (1 / 2 * (quadForm (Sig⁻¹ * Db * Sig⁻¹) y - (Sig⁻¹ * Db).trace)) =
      (1 / 4) * ((quadForm (Sig⁻¹ * Da * Sig⁻¹) y - (Sig⁻¹ * Da * Sig⁻¹ * Sig).trace) *
        (quadForm (Sig⁻¹ * Db * Sig⁻¹) y - (Sig⁻¹ * Db * Sig⁻¹ * Sig).trace)) := fun y => by
    rw [sandwich_mul_self hS, sandwich_mul_self hS]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_quadForm_mul Sig _ _ hS.posSemidef (symm_sandwich hS ha) (symm_sandwich hS hb)]
  have : Sig⁻¹ * Da * Sig⁻¹ * Sig * (Sig⁻¹ * Db * Sig⁻¹) * Sig = Sig⁻¹ * Da * (Sig⁻¹ * Db) := by
    have hdet : IsUnit Sig.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
    have k : ∀ X : Matrix (Fin n) (Fin n) ℝ, X * Sig⁻¹ * Sig = X := fun X => by
      rw [Matrix.mul_assoc, nonsing_inv_mul Sig hdet, Matrix.mul_one]
    rw [k (Sig⁻¹ * Da), ← Matrix.mul_assoc (Sig⁻¹ * Da) (Sig⁻¹ * Db) Sig⁻¹, k]
  rw [show Sig⁻¹ * Da * Sig⁻¹ * Sig * (Sig⁻¹ * Db * Sig⁻¹) * Sig =
      Sig⁻¹ * Da * Sig⁻¹ * Sig * (Sig⁻¹ * Db * Sig⁻¹) * Sig from rfl, this]
  simp only [Matrix.mul_assoc]; ring

/-- **Moments of the second chaos** (`lem:lk-quad`, last sentence): for `X = YᵀMY - tr(MΣ)`, `M` symmetric, `p > 0`,
`E X² = 2tr(MΣMΣ)` and `E|X|ᵖ ≤ K(p)(E X²)^{p/2}`, `K(p) = chaosConst p`. -/
theorem chaos_moment_le {Sig M : Matrix (Fin n) (Fin n) ℝ} (hS : Sig.PosSemidef) (hM : Mᵀ = M) {p : ℝ}
    (hp : 0 < p) :
    ∫ y, (quadForm M y - (M * Sig).trace) ^ 2 ∂multivariateGaussian 0 Sig = 2 * (M * Sig * M * Sig).trace ∧
    ∫⁻ y, ‖quadForm M y - (M * Sig).trace‖ₑ ^ p ∂multivariateGaussian 0 Sig ≤
      ENNReal.ofReal (chaosConst p) *
        ENNReal.ofReal (Real.sqrt (∫ y, (quadForm M y - (M * Sig).trace) ^ 2 ∂multivariateGaussian 0 Sig)) ^ p := by
  have h2 : ∫ y, (quadForm M y - (M * Sig).trace) ^ 2 ∂multivariateGaussian 0 Sig = 2 * (M * Sig * M * Sig).trace := by
    simpa [sq] using integral_quadForm_mul Sig M M hS hM hM
  refine ⟨h2, ?_⟩
  rw [h2]
  exact lintegral_enorm_quadForm_sub_rpow_le Sig M hS hM hp

end AsymptoticStats
