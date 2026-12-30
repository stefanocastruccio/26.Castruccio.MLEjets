import AsymptoticStats.GaussianScore
import AsymptoticStats.MatrixExpansions
import GaussianLean.Densities.Likelihood

/-!
# Local asymptotic normality of whitened Gaussian experiments

Data `z ∈ ℝ^{m n}` (`EuclideanSpace ℝ (Fin (m n))`), base law `N(0, I) = multivariateGaussian 0 1`, `q` local parameters
`u : Fin q → ℝ`, and the law at `u` is `N(0, I + E n u)` for symmetric perturbations `E n u` (in applications
`E n 0 = 0`). Symmetric derivative matrices `D n a` give the linear part `G = gLin D n u = ∑ₐ uₐ D_a` and the remainder
`R = gRem E D n u = E n u - G`. The log-likelihood ratio is `gLogLik E n u z = log(φ_{I+E}(z)/φ_I(z))`
(`φ_S = mvGaussianPDFReal S`), which is a version of `log dN(0,I+E)/dN(0,I)` (`rnDeriv_gLogLik`).
The norm `‖·‖` on matrices is the spectral norm (`Matrix.Norms.L2Operator`, opened scoped in this file).

## Main results

* `gLogLik_sub_eq` (**pointwise decomposition**): if `I + E` is positive definite, with `N = E(I+E)⁻¹`,
  `gLogLik - (u ⬝ᵥ gScore - ½uᵀ gInfo u) = ½(zᵀ(N-G)z - tr(N-G)) - ½(log det(I+E) - tr N - ½tr E²) - ¼(tr E² - tr G²)`.
* `trace_gLin_mul_self_le`, `exists_trace_gLin_le`: `tr(G²) ≤ (∑ₐ uₐ²)(∑ₐ tr D_a²)`, hence bounded along bounded `u`.
* `convP_quadForm_sub`: `zᵀMₙz - tr Mₙ = o_P(1)` under `N(0,I)` if `Mₙ` is (eventually) symmetric and `tr(Mₙ²) → 0`
  (Chebyshev, `E(zᵀMz - tr M)² = 2 tr M²`).
* `convP_gLogLik_sub` (**LAN**): for bounded `uₙ`, if `‖E n uₙ‖ → 0`, `tr(R²) → 0` and `tr(D_a²) ≤ C`, then
  `gLogLik E n uₙ - (uₙ ⬝ᵥ gScore D n - ½ uₙᵀ gInfo D n uₙ) = o_P(1)` under `N(0,I)`.
* `gaussian_partA` (**part (a) packaged**): LAN for every bounded `u`, exact score moments and the score CLT in
  characteristic-function form along bounded `tₙ`, as one conjunction.
* `gLogLik_zero`: `gLogLik E n 0 = 0` when `E n 0 = 0`; `rnDeriv_gLogLik`: `gLogLik` is the log of the Radon–Nikodym
  derivative a.e.
-/

open MeasureTheory Filter ProbabilityTheory Matrix GaussianLean
open scoped Topology Matrix.Norms.L2Operator

namespace AsymptoticStats

variable {m : ℕ → ℕ} {q : ℕ}

/-! ### Definitions -/

/-- **Log-likelihood ratio** of the whitened Gaussian experiment: `log(φ_{I+E n u}(z)/φ_I(z))`, where
`φ_S = mvGaussianPDFReal S` is the density of `multivariateGaussian 0 S`. -/
noncomputable def gLogLik (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (u : Fin q → ℝ)
    (z : EuclideanSpace ℝ (Fin (m n))) : ℝ :=
  Real.log (Density.mvGaussianPDFReal (1 + E n u) z / Density.mvGaussianPDFReal 1 z)

/-- Linear part of the perturbation: `gLin D n u = ∑ₐ uₐ D_a` (so `gMat D n u = ½ gLin D n u`). -/
noncomputable def gLin (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (u : Fin q → ℝ) :
    Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  ∑ a, u a • D n a

/-- Remainder of the perturbation: `gRem E D n u = E n u - ∑ₐ uₐ D_a`. -/
noncomputable def gRem (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (u : Fin q → ℝ) :
    Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  E n u - gLin D n u

/-! ### Elementary facts -/

/-- A real matrix with `Aᵀ = A` is Hermitian. -/
lemma isHermitian_of_transpose_eq {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (h : Aᵀ = A) : A.IsHermitian :=
  isHermitian_iff_isSymm.2 h

/-- A real Hermitian matrix satisfies `Aᵀ = A`. -/
lemma transpose_eq_of_isHermitian {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (h : A.IsHermitian) : Aᵀ = A :=
  isHermitian_iff_isSymm.1 h

/-- `quadForm` is additive with respect to subtraction of matrices. -/
lemma quadForm_sub' {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    quadForm (A - B) x = quadForm A x - quadForm B x := by
  simp [quadForm, sub_mulVec, dotProduct_sub]

/-- `gMat D n u = ½ gLin D n u`. -/
lemma gMat_eq_smul_gLin (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (u : Fin q → ℝ) :
    gMat D n u = (1 / 2 : ℝ) • gLin D n u := rfl

/-- `gLin` is symmetric when the `D_a` are. -/
lemma gLin_transpose {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (n : ℕ) (u : Fin q → ℝ) : (gLin D n u)ᵀ = gLin D n u := by
  simp [gLin, transpose_sum, hD]

/-- `tr(G²) ≤ (∑ₐ uₐ²)(∑ₐ tr(D_a²))` for `G = gLin D n u` (Cauchy–Schwarz entrywise). -/
lemma trace_gLin_mul_self_le {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hD : ∀ n a, (D n a)ᵀ = D n a) (n : ℕ) (u : Fin q → ℝ) :
    (gLin D n u * gLin D n u).trace ≤ (∑ a, u a ^ 2) * ∑ a, (D n a * D n a).trace := by
  have h := trace_gMat_mul_self_le D hD n u
  rw [gMat_eq_smul_gLin, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul] at h
  linarith

/-- Along a bounded sequence `uₙ`, with `tr(D_a²) ≤ C`, `tr(Gₙ²)` is bounded, `Gₙ = gLin D n uₙ`. -/
lemma exists_trace_gLin_le {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hD : ∀ n a, (D n a)ᵀ = D n a) {u : ℕ → Fin q → ℝ} (hu : ∃ T, ∀ n, ‖u n‖ ≤ T)
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) :
    ∃ K, ∀ n, (gLin D n (u n) * gLin D n (u n)).trace ≤ K := by
  obtain ⟨T, hT⟩ := hu
  obtain ⟨C, hC⟩ := hC
  refine ⟨(q * T ^ 2) * (q * C), fun n => (trace_gLin_mul_self_le hD n (u n)).trans ?_⟩
  have hta : ∀ a, |u n a| ≤ T := fun a => (norm_le_pi_norm (u n) a).trans (hT n)
  have h1 : ∑ a, u n a ^ 2 ≤ q * T ^ 2 := by
    calc ∑ a, u n a ^ 2 ≤ ∑ _a : Fin q, T ^ 2 :=
          Finset.sum_le_sum fun a _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hta a) 2
      _ = q * T ^ 2 := by simp
  have h2 : ∑ a, (D n a * D n a).trace ≤ q * C := by
    calc ∑ a, (D n a * D n a).trace ≤ ∑ _a : Fin q, C := Finset.sum_le_sum fun a _ => hC n a
      _ = q * C := by simp
  have h3 : 0 ≤ ∑ a, (D n a * D n a).trace :=
    Finset.sum_nonneg fun a _ => trace_mul_self_nonneg (isHermitian_of_transpose_eq (hD n a))
  exact mul_le_mul h1 h2 h3 (by positivity)

/-! ### The log-likelihood ratio -/

/-- `gLogLik` is a version of the log of the Radon–Nikodym derivative `dN(0,I+E)/dN(0,I)`, when `I + E` is positive
definite. -/
theorem rnDeriv_gLogLik (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (u : Fin q → ℝ)
    (hpos : (1 + E n u).PosDef) :
    (fun z => ((multivariateGaussian 0 (1 + E n u)).rnDeriv (multivariateGaussian 0 1) z).toReal)
      =ᵐ[multivariateGaussian 0 1] fun z => Real.exp (gLogLik E n u z) := by
  filter_upwards [Density.rnDeriv_multivariateGaussian PosDef.one hpos] with z hz
  rw [hz, gLogLik, Real.exp_log (div_pos (Density.mvGaussianPDFReal_pos hpos z)
    (Density.mvGaussianPDFReal_pos PosDef.one z)), ENNReal.toReal_ofReal
    (div_pos (Density.mvGaussianPDFReal_pos hpos z) (Density.mvGaussianPDFReal_pos PosDef.one z)).le]

/-- `gLogLik E n 0 = 0` when `E n 0 = 0` (the base point). -/
@[simp] lemma gLogLik_zero {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hE0 : ∀ n, E n 0 = 0)
    (n : ℕ) (z : EuclideanSpace ℝ (Fin (m n))) : gLogLik E n 0 z = 0 := by
  rw [gLogLik, hE0, add_zero, div_self (Density.mvGaussianPDFReal_pos PosDef.one z).ne', Real.log_one]

/-- The log-likelihood ratio in whitened form: with `N = E(I+E)⁻¹`,
`gLogLik E n u z = ½(zᵀNz - tr N) - ½(log det(I+E) - tr N)` (from `log_mvGaussianPDFReal_ratio`, `S₀ = B = I`). -/
lemma gLogLik_eq (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (u : Fin q → ℝ)
    (hpos : (1 + E n u).PosDef) (z : EuclideanSpace ℝ (Fin (m n))) :
    gLogLik E n u z = (1 / 2) * (quadForm (E n u * (1 + E n u)⁻¹) z - (E n u * (1 + E n u)⁻¹).trace) -
      (1 / 2) * (Real.log (1 + E n u).det - (E n u * (1 + E n u)⁻¹).trace) := by
  have h := Density.log_mvGaussianPDFReal_ratio (S₀ := 1) (S₁ := 1 + E n u) (B := 1) PosDef.one hpos
    (by simp) z
  simp only [Matrix.one_mul, Matrix.mul_one, transpose_one, add_sub_cancel_left, Matrix.one_mulVec] at h
  exact h

/-- **Pointwise decomposition of the LAN remainder.** If `I + E` is positive definite, with `E = E n u`,
`N = E(I+E)⁻¹` and `G = gLin D n u`:
`gLogLik - (u ⬝ᵥ gScore - ½uᵀ gInfo u)
  = ½(zᵀ(N-G)z - tr(N-G)) - ½(log det(I+E) - tr N - ½tr(E²)) - ¼(tr(E²) - tr(G²))`. -/
theorem gLogLik_sub_eq (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (u : Fin q → ℝ)
    (hpos : (1 + E n u).PosDef) (z : EuclideanSpace ℝ (Fin (m n))) :
    gLogLik E n u z - (u ⬝ᵥ gScore D n z - (u ⬝ᵥ (gInfo D n *ᵥ u)) / 2) =
      (1 / 2) * (quadForm (E n u * (1 + E n u)⁻¹ - gLin D n u) z -
          (E n u * (1 + E n u)⁻¹ - gLin D n u).trace) -
        (1 / 2) * (Real.log (1 + E n u).det - (E n u * (1 + E n u)⁻¹).trace - (E n u * E n u).trace / 2) -
        (1 / 4) * ((E n u * E n u).trace - (gLin D n u * gLin D n u).trace) := by
  have hI : u ⬝ᵥ (gInfo D n *ᵥ u) = 2 * (gMat D n u * gMat D n u).trace := by
    rw [trace_gMat_mul_self]; ring
  rw [gLogLik_eq E n u hpos, dotProduct_gScore, hI, gMat_eq_smul_gLin, quadForm_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, quadForm_sub', trace_sub]
  ring

/-! ### Chebyshev for centred Gaussian quadratic forms -/

/-- **Centred Gaussian quadratic forms with vanishing Hilbert–Schmidt norm are `o_P(1)`**: if `Mₙ` is eventually
symmetric and `tr(Mₙ²) → 0`, then `zᵀMₙz - tr Mₙ = o_P(1)` under `N(0, I)` (Chebyshev, `E(zᵀMz - tr M)² = 2 tr M²`). -/
theorem convP_quadForm_sub {M : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hM : ∀ᶠ n in atTop, (M n)ᵀ = M n)
    (h : Tendsto (fun n => (M n * M n).trace) atTop (𝓝 0)) :
    ConvP (fun _ => multivariateGaussian 0 1) (fun n z => quadForm (M n) z - (M n).trace) := by
  refine ConvP.of_lintegral_sq (fun n => ((continuous_quadForm _).sub continuous_const).aemeasurable) ?_
  have hlim : Tendsto (fun n => ENNReal.ofReal (2 * (M n * M n).trace)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (h.const_mul 2)
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [hM] with n hn
  have hi := integrable_quadForm_mul 1 (M n) (M n) PosSemidef.one hn hn (M n * 1).trace (M n * 1).trace
  have he := integral_quadForm_mul 1 (M n) (M n) PosSemidef.one hn hn
  simp only [Matrix.mul_one] at hi he
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => mul_self_nonneg _)]
  simp_rw [sq]

/-! ### Local asymptotic normality -/

/-- **LAN for whitened Gaussian experiments.** Let the `D n a` and `E n v` be symmetric, `uₙ` bounded, and assume
(H1) `‖E n uₙ‖ → 0` (spectral norm), (H2) `tr(Rₙ²) → 0` for `Rₙ = gRem E D n uₙ = E n uₙ - ∑ₐ uₙₐ D_a`,
(H3) `tr(D_a²) ≤ C`. Then under `N(0, I)`,
`gLogLik E n uₙ = uₙ ⬝ᵥ gScore D n - ½ uₙᵀ gInfo D n uₙ + o_P(1)`. -/
theorem convP_gLogLik_sub {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) {u : ℕ → Fin q → ℝ} (hu : ∃ T, ∀ n, ‖u n‖ ≤ T)
    (h1 : Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) :
    ConvP (fun _ => multivariateGaussian 0 1)
      (fun n z => gLogLik E n (u n) z - (u n ⬝ᵥ gScore D n z - (u n ⬝ᵥ (gInfo D n *ᵥ u n)) / 2)) := by
  obtain ⟨K, hK⟩ := exists_trace_gLin_le hD hu hC
  set Ee : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => E n (u n) with hEe
  set G : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => gLin D n (u n) with hG
  set R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => gRem E D n (u n) with hR
  set Nn : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n => Ee n * (1 + Ee n)⁻¹ with hNn
  have hEh : ∀ n, (Ee n).IsHermitian := fun n => isHermitian_of_transpose_eq (hE n (u n))
  have hGh : ∀ n, (G n).IsHermitian := fun n => isHermitian_of_transpose_eq (gLin_transpose hD n (u n))
  have hRh : ∀ n, (R n).IsHermitian := fun n => (hEh n).sub (hGh n)
  have hGR : ∀ n, G n + R n = Ee n := fun n => add_sub_cancel _ _
  have hR0 : ∀ n, 0 ≤ (R n * R n).trace := fun n => trace_mul_self_nonneg (hRh n)
  have hG0 : ∀ n, 0 ≤ (G n * G n).trace := fun n => trace_mul_self_nonneg (hGh n)
  -- eventually `‖E‖ ≤ 1/2` and `tr(R²) ≤ 1`
  have hev1 : ∀ᶠ n in atTop, ‖Ee n‖ ≤ 1 / 2 :=
    ((tendsto_order.1 h1).2 _ (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h => h.le
  have hev2 : ∀ᶠ n in atTop, (R n * R n).trace ≤ 1 :=
    ((tendsto_order.1 h2).2 _ (by norm_num : (0 : ℝ) < 1)).mono fun _ h => h.le
  -- `tr(E²)` is eventually bounded by `2K + 2`
  have hE2 : ∀ᶠ n in atTop, (Ee n * Ee n).trace ≤ 2 * K + 2 := by
    filter_upwards [hev2] with n hn
    have := trace_add_mul_self_le (hGh n) (hRh n)
    rw [hGR n] at this
    linarith [hK n]
  -- first term: the centred quadratic form in `N - G`
  have hT1 : ConvP (fun _ => multivariateGaussian 0 1)
      (fun n z => (1 / 2) * (quadForm (Nn n - G n) z - (Nn n - G n).trace)) := by
    refine (convP_quadForm_sub ?_ ?_).const_mul (1 / 2)
    · filter_upwards [hev1] with n hn
      exact transpose_eq_of_isHermitian
        ((isHermitian_mul_inv_one_add (hEh n) (by linarith)).sub (hGh n))
    · have hb : Tendsto (fun n => 8 * ‖Ee n‖ ^ 2 * (2 * K + 2) + 2 * (R n * R n).trace) atTop (𝓝 0) := by
        have := ((h1.pow 2).const_mul 8).mul_const (2 * K + 2) |>.add (h2.const_mul 2)
        simpa using this
      refine squeeze_zero' ?_ ?_ hb
      · filter_upwards [hev1] with n hn
        exact trace_mul_self_nonneg ((isHermitian_mul_inv_one_add (hEh n) (by linarith)).sub (hGh n))
      · filter_upwards [hev1, hE2] with n hn hn2
        have hNh := isHermitian_mul_inv_one_add (hEh n) (by linarith)
        have hsplit : Nn n - G n = (Nn n - Ee n) + R n := (sub_add_sub_cancel _ _ _).symm
        rw [hsplit]
        have ha := trace_add_mul_self_le (hNh.sub (hEh n)) (hRh n)
        have hb := trace_sq_mul_inv_one_add_sub_le (hEh n) hn
        have hc : 4 * ‖Ee n‖ ^ 2 * (Ee n * Ee n).trace ≤ 4 * ‖Ee n‖ ^ 2 * (2 * K + 2) := by gcongr
        linarith
  -- second term: the log-determinant remainder (deterministic)
  have hT2 : Tendsto (fun n => (1 / 2) * (Real.log (1 + Ee n).det - (Nn n).trace - (Ee n * Ee n).trace / 2))
      atTop (𝓝 0) := by
    have hb : Tendsto (fun n => (1 / 2) * (2 * ‖Ee n‖ * (2 * K + 2))) atTop (𝓝 0) := by
      have := ((h1.const_mul 2).mul_const (2 * K + 2)).const_mul (1 / 2)
      simpa using this
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hev1, hE2] with n hn hn2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_log_det_sub_le (hEh n) hn
    have hc : 2 * ‖Ee n‖ * (Ee n * Ee n).trace ≤ 2 * ‖Ee n‖ * (2 * K + 2) := by gcongr
    linarith
  -- third term: `tr(E²) - tr(G²)` (deterministic)
  have hT3 : Tendsto (fun n => (1 / 4) * ((Ee n * Ee n).trace - (G n * G n).trace)) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => (1 / 4) * (2 * √K * √(R n * R n).trace + (R n * R n).trace))
        atTop (𝓝 0) := by
      have := (((h2.sqrt).const_mul (2 * √K)).add h2).const_mul (1 / 4)
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) hb
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have := abs_trace_add_mul_self_sub_le (hGh n) (hRh n)
    rw [hGR n] at this
    have hs : √(G n * G n).trace ≤ √K := Real.sqrt_le_sqrt (hK n)
    have hc : 2 * √(G n * G n).trace * √(R n * R n).trace ≤ 2 * √K * √(R n * R n).trace := by gcongr
    linarith
  have hsum := (hT1.sub (ConvP.of_tendsto hT2)).sub (ConvP.of_tendsto hT3)
  refine hsum.congr_abs ?_
  filter_upwards [hev1] with n hn
  refine ae_of_all _ fun z => ?_
  rw [gLogLik_sub_eq E D n (u n) (posDef_one_add (hEh n) (by linarith)) z]

/-! ### Part (a), packaged -/

/-- **Part (a) for whitened Gaussian experiments**, as one conjunction. Assume the `D n a` and `E n v` symmetric,
for every bounded `uₙ`: (H1) `‖E n uₙ‖ → 0` and (H2) `tr(Rₙ²) → 0`; (H3) `tr(D_a²) ≤ C`; and `‖D n a‖ → 0` for each
`a` (spectral norm). Then
1. (LAN) for every bounded `uₙ`, `gLogLik E n uₙ - (uₙ ⬝ᵥ gScore - ½uₙᵀ gInfo uₙ) = o_P(1)` under `N(0,I)`;
2. (score moments) `E gScore_a = 0` and `E[gScore_a gScore_b] = gInfo_ab` under `N(0,I)`;
3. (score CLT) for every bounded `tₙ`, `‖E exp(i tₙ ⬝ᵥ gScore) - exp(-½ tₙᵀ gInfo tₙ)‖ → 0`. -/
theorem gaussian_partA {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) :
    (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      ConvP (fun _ => multivariateGaussian 0 1)
        (fun n z => gLogLik E n (u n) z - (u n ⬝ᵥ gScore D n z - (u n ⬝ᵥ (gInfo D n *ᵥ u n)) / 2))) ∧
    (∀ n a b, ∫ z, gScore D n z a ∂multivariateGaussian 0 1 = 0 ∧
      ∫ z, gScore D n z a * gScore D n z b ∂multivariateGaussian 0 1 = gInfo D n a b) ∧
    (∀ t : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖t n‖ ≤ T) →
      Tendsto (fun n => ‖(∫ z, Complex.exp (Complex.I * ((t n ⬝ᵥ gScore D n z : ℝ) : ℂ))
          ∂multivariateGaussian 0 1) - Complex.exp (-((t n ⬝ᵥ (gInfo D n *ᵥ t n)) / 2 : ℝ))‖)
        atTop (𝓝 0)) :=
  ⟨fun u hu => convP_gLogLik_sub hD hE hu (h1 u hu) (h2 u hu) hC,
    fun n a b => ⟨integral_gScore D hD n a, integral_gScore_mul D hD n a b⟩,
    fun _ ht => tendsto_norm_integral_exp_gScore D hD hnorm hC ht⟩

end AsymptoticStats
