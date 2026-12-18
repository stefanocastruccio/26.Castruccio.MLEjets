import AsymptoticStats.QuadFormCLT
import AsymptoticStats.WeakConvergence
import AsymptoticStats.ProbLimits

/-!
# The score of a whitened Gaussian experiment

Data `z ~ N(0, I)` in `ℝ^{m n}` (`multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin (m n))`), `q` parameters, symmetric
matrices `D n a` (`a : Fin q`, the normalized derivatives of the whitened covariance). The **score** is
`gScore D n z a = ½(zᵀ D_a z - tr D_a)` and the **information** `gInfo D n a b = ½ tr(D_a D_b)`.

## Main results

* `integral_gScore`, `integral_gScore_mul`: exact score moments, `E gScore_a = 0` and
  `E[gScore_a gScore_b] = gInfo_ab` (from `integral_quadForm_mul` with `S = I`);
  `gInfo_transpose`, `gInfo_posSemidef`: `gInfo` is symmetric positive semidefinite.
* `trace_pow_four_le_opNorm_sq_mul`: for symmetric `A`, `tr(A⁴) ≤ ‖A‖² tr(A²)`, `‖A‖` the spectral norm
  (`Matrix.Norms.L2Operator`); `trace_sq_nonneg_of_symm`: `tr(A²) ≥ 0`.
* `tendsto_integral_exp_gScore`, `tendsto_norm_integral_exp_gScore`: **score CLT in characteristic-function form along
  bounded sequences** (the shape of `ScoreCLT` in `MLEJets.Skeleton.Tools`): if `‖D n a‖ → 0` (spectral norm) and
  `tr(D_a²) ≤ C`, then `E exp(i tₙ ⬝ᵥ gScore) - exp(-½ tₙᵀ gInfo tₙ) → 0` for every bounded `(tₙ)`.
* `tendstoInDistribution_gScore`, `tendstoInDistribution_gScore_id`, `tendstoInDistribution_gScore_comp`: if moreover
  `gInfo D n → Γ` (along the whole sequence, or along a strictly monotone `φ`), then the score, as a random vector in
  `EuclideanSpace ℝ (Fin q)`, converges in distribution to `multivariateGaussian 0 Γ`.

Proof of the CLT: `t ⬝ᵥ gScore = zᵀMz - tr M` with `M = gMat D n t = ½∑ₐ tₐ D_a` (`dotProduct_gScore`),
`tr(M²) = ½ tᵀ gInfo t` (`trace_gMat_mul_self`), `‖M‖ ≤ ½∑|tₐ|‖D_a‖ → 0` (`opNorm_gMat_le`), `tr(M²)` bounded
(`trace_gMat_mul_self_le`), hence `tr(M⁴) ≤ ‖M‖² tr(M²) → 0`, and `tendsto_charFun_quadForm` applies.
-/

open MeasureTheory Filter ProbabilityTheory Matrix GaussianLean Complex
open scoped Topology

namespace AsymptoticStats

section Fixed

variable {k : ℕ}

/-- `quadForm` of a finite sum of matrices. -/
lemma quadForm_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin k) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : quadForm (∑ i ∈ s, A i) x = ∑ i ∈ s, quadForm (A i) x := by
  simp [quadForm, sum_mulVec, dotProduct_sum]

/-- `tr(CᵀC) = ∑ᵢⱼ Cᵢⱼ²`. -/
lemma trace_transpose_mul_self_eq (C : Matrix (Fin k) (Fin k) ℝ) :
    (Cᵀ * C).trace = ∑ i, ∑ j, C i j ^ 2 := by
  simp only [trace, diag]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; simp [sq]

/-- For symmetric `A`, `tr(A²) = ∑ᵢⱼ Aᵢⱼ²`. -/
lemma trace_mul_self_eq_of_symm {A : Matrix (Fin k) (Fin k) ℝ} (hA : Aᵀ = A) :
    (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
  calc (A * A).trace = (Aᵀ * A).trace := by rw [hA]
    _ = _ := trace_transpose_mul_self_eq A

/-- For symmetric `A`, `tr(A²) ≥ 0`. -/
lemma trace_sq_nonneg_of_symm {A : Matrix (Fin k) (Fin k) ℝ} (hA : Aᵀ = A) : 0 ≤ (A ^ 2).trace := by
  rw [sq, trace_mul_self_eq_of_symm hA]; positivity

section OpNorm

open scoped Matrix.Norms.L2Operator

/-- `tr((AB)ᵀ(AB)) ≤ ‖A‖² tr(BᵀB)`, `‖A‖` the spectral norm (apply `‖Av‖ ≤ ‖A‖‖v‖` to the columns of `B`). -/
lemma trace_transpose_mul_le_opNorm (A B : Matrix (Fin k) (Fin k) ℝ) :
    ((A * B)ᵀ * (A * B)).trace ≤ ‖A‖ ^ 2 * (Bᵀ * B).trace := by
  rw [trace_transpose_mul_self_eq, trace_transpose_mul_self_eq, Finset.sum_comm,
    Finset.sum_comm (f := fun i j => B i j ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := A.l2_opNorm_mulVec (fun i => B i j)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  convert h2 using 3; rfl

/-- **Operator-norm bound for the fourth trace**: for symmetric `A`, `tr(A⁴) ≤ ‖A‖² tr(A²)`, `‖A‖` the spectral norm
(in eigenvalues: `∑λ⁴ ≤ max λ² ∑λ²`). -/
theorem trace_pow_four_le_opNorm_sq_mul {A : Matrix (Fin k) (Fin k) ℝ} (hA : Aᵀ = A) :
    (A ^ 4).trace ≤ ‖A‖ ^ 2 * (A ^ 2).trace := by
  have h := trace_transpose_mul_le_opNorm A A
  rw [transpose_mul, hA] at h
  have e4 : A ^ 4 = A * A * (A * A) := by simp [pow_succ, Matrix.mul_assoc]
  rw [e4, show A ^ 2 = A * A from sq A]; exact h

end OpNorm

end Fixed

/-! ### The whitened Gaussian experiment -/

variable {m : ℕ → ℕ} {q : ℕ}

/-- **Score** of the whitened Gaussian experiment `z ~ N(0, I)` in `ℝ^{m n}` with (normalized) covariance derivatives
`D n a`: `gScore D n z a = ½(zᵀ D_a z - tr D_a)`. -/
noncomputable def gScore (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (m n))) : Fin q → ℝ :=
  fun a => (quadForm (D n a) z - (D n a).trace) / 2

/-- **Information** of the whitened Gaussian experiment: `gInfo D n a b = ½ tr(D_a D_b)`. -/
noncomputable def gInfo (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) :
    Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => (D n a * D n b).trace / 2

/-- Entries of `gInfo`. -/
@[simp] lemma gInfo_apply (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (a b : Fin q) :
    gInfo D n a b = (D n a * D n b).trace / 2 := rfl

/-- The matrix of the linear combination `t ⬝ᵥ gScore`: `gMat D n t = ½ ∑ₐ tₐ D_a`. -/
noncomputable def gMat (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (t : Fin q → ℝ) :
    Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  (1 / 2 : ℝ) • ∑ a, t a • D n a

variable (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)

/-- The score is continuous. -/
lemma continuous_gScore (n : ℕ) : Continuous (gScore D n) :=
  continuous_pi fun _ => ((continuous_quadForm _).sub continuous_const).div_const 2

/-- `gMat` is symmetric when the `D_a` are. -/
lemma gMat_transpose (hD : ∀ n a, (D n a)ᵀ = D n a) (n : ℕ) (t : Fin q → ℝ) :
    (gMat D n t)ᵀ = gMat D n t := by
  simp [gMat, transpose_sum, hD]

/-- Linearity: `t ⬝ᵥ gScore D n z = zᵀ M z - tr M` with `M = gMat D n t = ½ ∑ₐ tₐ D_a`. -/
lemma dotProduct_gScore (n : ℕ) (t : Fin q → ℝ) (z : EuclideanSpace ℝ (Fin (m n))) :
    t ⬝ᵥ gScore D n z = quadForm (gMat D n t) z - (gMat D n t).trace := by
  simp only [gMat, quadForm_smul, quadForm_sum, trace_smul, trace_sum, smul_eq_mul, dotProduct, gScore,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- `tr(M²) = ½ tᵀ gInfo t` for `M = gMat D n t`. -/
lemma trace_gMat_mul_self (n : ℕ) (t : Fin q → ℝ) :
    (gMat D n t * gMat D n t).trace = t ⬝ᵥ (gInfo D n *ᵥ t) / 2 := by
  simp only [gMat, smul_mul_smul, Finset.sum_mul, Finset.mul_sum, trace_smul, trace_sum, smul_eq_mul,
    dotProduct, mulVec, gInfo_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [trace_mul_comm (D n b)]
  ring

/-- `gInfo` is symmetric. -/
lemma gInfo_transpose (n : ℕ) : (gInfo D n)ᵀ = gInfo D n := by
  ext a b; simp [trace_mul_comm (D n b)]

/-- `gInfo` is positive semidefinite: `tᵀ gInfo t = 2 tr(M²) ≥ 0`. -/
theorem gInfo_posSemidef (hD : ∀ n a, (D n a)ᵀ = D n a) (n : ℕ) : (gInfo D n).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, gInfo_transpose]
  · have h := trace_gMat_mul_self D n t
    rw [trace_mul_self_eq_of_symm (gMat_transpose D hD n t)] at h
    rw [star_trivial]
    have : 0 ≤ ∑ i, ∑ j, gMat D n t i j ^ 2 := by positivity
    linarith

/-- **Score has mean zero**: `∫ gScore D n z a dN(0,I) = 0`. -/
theorem integral_gScore (hD : ∀ n a, (D n a)ᵀ = D n a) (n : ℕ) (a : Fin q) :
    ∫ z, gScore D n z a ∂multivariateGaussian 0 1 = 0 := by
  have h := integral_quadForm_sub 1 (D n a) PosSemidef.one (hD n a)
  rw [Matrix.mul_one] at h
  simp only [gScore]
  rw [integral_div, h, zero_div]

/-- **Score covariance = information**: `∫ gScore_a gScore_b dN(0,I) = gInfo D n a b = ½ tr(D_a D_b)`. -/
theorem integral_gScore_mul (hD : ∀ n a, (D n a)ᵀ = D n a) (n : ℕ) (a b : Fin q) :
    ∫ z, gScore D n z a * gScore D n z b ∂multivariateGaussian 0 1 = gInfo D n a b := by
  have h := integral_quadForm_mul 1 (D n a) (D n b) PosSemidef.one (hD n a) (hD n b)
  simp only [Matrix.mul_one] at h
  have e : ∀ z, gScore D n z a * gScore D n z b =
      (quadForm (D n a) z - (D n a).trace) * (quadForm (D n b) z - (D n b).trace) / 4 := by
    intro z; simp only [gScore]; ring
  simp_rw [e]
  rw [integral_div, h, gInfo_apply]; ring

/-- `tr(M²) ≤ ¼ (∑ₐ tₐ²)(∑ₐ tr(D_a²))` for `M = gMat D n t` (Cauchy–Schwarz entrywise). -/
lemma trace_gMat_mul_self_le (hD : ∀ n a, (D n a)ᵀ = D n a) (n : ℕ) (t : Fin q → ℝ) :
    (gMat D n t * gMat D n t).trace ≤ (∑ a, t a ^ 2) / 4 * ∑ a, (D n a * D n a).trace := by
  rw [trace_mul_self_eq_of_symm (gMat_transpose D hD n t)]
  simp_rw [trace_mul_self_eq_of_symm (hD n _)]
  have he : ∀ i j, gMat D n t i j = (1 / 2) * ∑ a, t a * D n a i j := by
    intro i j; simp [gMat, Matrix.sum_apply]
  calc ∑ i, ∑ j, gMat D n t i j ^ 2
      ≤ ∑ i, ∑ j, (∑ a, t a ^ 2) / 4 * ∑ a, D n a i j ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [he, mul_pow]
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t (fun a => D n a i j)
        nlinarith
    _ = (∑ a, t a ^ 2) / 4 * ∑ a, ∑ i, ∑ j, D n a i j ^ 2 := by
        simp_rw [← Finset.mul_sum]
        congr 1
        exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

section OpNorm

open scoped Matrix.Norms.L2Operator

/-- Spectral norm of `gMat`: `‖½ ∑ₐ tₐ D_a‖ ≤ ½ ∑ₐ |tₐ| ‖D_a‖`. -/
lemma opNorm_gMat_le (n : ℕ) (t : Fin q → ℝ) : ‖gMat D n t‖ ≤ (1 / 2) * ∑ a, |t a| * ‖D n a‖ := by
  rw [gMat, norm_smul]
  have h : ‖∑ a, t a • D n a‖ ≤ ∑ a, |t a| * ‖D n a‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => by
      rw [norm_smul, Real.norm_eq_abs]))
  have h2 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [h2]; gcongr

/-- **Score CLT, characteristic-function form, along bounded sequences.** If the `D n a` are symmetric,
`‖D n a‖ → 0` in spectral norm for each `a` and `tr(D_a²) ≤ C`, then for every bounded `(tₙ)`,
`E exp(i tₙ ⬝ᵥ gScore) - exp(-½ tₙᵀ gInfo tₙ) → 0` under `N(0, I)`. -/
theorem tendsto_integral_exp_gScore (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) {t : ℕ → Fin q → ℝ} (ht : ∃ T, ∀ n, ‖t n‖ ≤ T) :
    Tendsto (fun n => (∫ z, cexp (I * ((t n ⬝ᵥ gScore D n z : ℝ) : ℂ)) ∂multivariateGaussian 0 1)
      - cexp (-((t n ⬝ᵥ (gInfo D n *ᵥ t n)) / 2 : ℝ))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨T, hT⟩ := ht
  set M := fun n => gMat D n (t n) with hM_def
  have hMs : ∀ n, (M n)ᵀ = M n := fun n => gMat_transpose D hD n (t n)
  have hta : ∀ n a, |t n a| ≤ T := fun n a => (norm_le_pi_norm (t n) a).trans (hT n)
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT 0)
  -- bounded `tr(M²)`
  set C' := (q * T ^ 2) / 4 * (q * C) with hC'
  have hM2 : ∀ n, (M n ^ 2).trace ≤ C' := by
    intro n
    rw [sq]
    refine (trace_gMat_mul_self_le D hD n (t n)).trans ?_
    have h1 : ∑ a, t n a ^ 2 ≤ q * T ^ 2 := by
      calc ∑ a, t n a ^ 2 ≤ ∑ _a : Fin q, T ^ 2 :=
            Finset.sum_le_sum fun a _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hta n a) 2
        _ = q * T ^ 2 := by simp
    have h2 : ∑ a, (D n a * D n a).trace ≤ q * C := by
      calc ∑ a, (D n a * D n a).trace ≤ ∑ _a : Fin q, C := Finset.sum_le_sum fun a _ => hC n a
        _ = q * C := by simp
    have h3 : 0 ≤ ∑ a, (D n a * D n a).trace :=
      Finset.sum_nonneg fun a _ => by rw [← sq]; exact trace_sq_nonneg_of_symm (hD n a)
    exact mul_le_mul (by linarith) h2 h3 (by positivity)
  -- `‖M‖ → 0`
  have hMn : Tendsto (fun n => ‖M n‖) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => (1 / 2 : ℝ) * ∑ a, T * ‖D n a‖) atTop (𝓝 0) := by
      have := (tendsto_finsetSum Finset.univ fun a _ => (hnorm a).const_mul T).const_mul (1 / 2 : ℝ)
      simpa using this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
    refine (opNorm_gMat_le D n (t n)).trans ?_
    gcongr with a
    exact hta n a
  -- `tr(M⁴) → 0`
  have hM4 : Tendsto (fun n => (M n ^ 4).trace) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => ‖M n‖ ^ 2 * C') atTop (𝓝 0) := by
      simpa using (hMn.pow 2).mul_const C'
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hb
    · have := trace_pow_four_nonneg 1 (M n) PosSemidef.one (hMs n)
      simpa using this
    · exact (trace_pow_four_le_opNorm_sq_mul (hMs n)).trans
        (mul_le_mul_of_nonneg_left (hM2 n) (by positivity))
  have key := tendsto_charFun_quadForm (fun n => (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ)) M
    (fun n => PosSemidef.one) hMs (C := C') (fun n => by simpa using hM2 n) (by simpa using hM4)
  simp only [Matrix.mul_one] at key
  refine key.congr fun n => ?_
  congr 1
  · rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [dotProduct_gScore, hM_def]
    push_cast; ring_nf
  · rw [sq, hM_def, trace_gMat_mul_self]

/-- `tendsto_integral_exp_gScore` in the exact shape of `ScoreCLT` of the MLE-jets skeleton (norm of the difference). -/
theorem tendsto_norm_integral_exp_gScore (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) {t : ℕ → Fin q → ℝ} (ht : ∃ T, ∀ n, ‖t n‖ ≤ T) :
    Tendsto (fun n => ‖(∫ z, cexp (I * ((t n ⬝ᵥ gScore D n z : ℝ) : ℂ)) ∂multivariateGaussian 0 1)
      - cexp (-((t n ⬝ᵥ (gInfo D n *ᵥ t n)) / 2 : ℝ))‖) atTop (𝓝 0) := by
  simpa using (tendsto_integral_exp_gScore D hD hnorm hC ht).norm

end OpNorm

/-! ### Convergence in distribution -/

/-- The score as a random vector in `EuclideanSpace ℝ (Fin q)` is measurable. -/
lemma measurable_toLp_gScore (n : ℕ) : Measurable fun z => WithLp.toLp 2 (gScore D n z) :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_gScore D n)).measurable

/-- Characteristic function of the score: `φ(u) = E exp(i u ⬝ᵥ gScore)` under `N(0, I)`. -/
lemma charFun_map_gScore (n : ℕ) (u : EuclideanSpace ℝ (Fin q)) :
    charFun ((multivariateGaussian 0 1).map fun z => WithLp.toLp 2 (gScore D n z)) u =
      ∫ z, cexp (I * ((u.ofLp ⬝ᵥ gScore D n z : ℝ) : ℂ)) ∂multivariateGaussian 0 1 := by
  rw [charFun_apply, integral_map (measurable_toLp_gScore D n).aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [PiLp.inner_apply, dotProduct, RCLike.inner_apply, conj_trivial]
  push_cast
  rw [mul_comm I]

/-- The limit information matrix is positive semidefinite. -/
lemma posSemidef_of_tendsto_gInfo (hD : ∀ n a, (D n a)ᵀ = D n a) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓ : Tendsto (gInfo D) atTop (𝓝 Γ)) : Γ.PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto hΓ (Eventually.of_forall (gInfo_posSemidef D hD))

/-- **Score CLT, convergence in distribution.** If the `D n a` are symmetric, `‖D n a‖ → 0` in spectral norm,
`tr(D_a²) ≤ C` and `gInfo D n → Γ`, then `gScore D n ⇒ N(0, Γ)` under `N(0, I)` (as random vectors in
`EuclideanSpace ℝ (Fin q)`; the limit is any `W` with law `multivariateGaussian 0 Γ`). -/
theorem tendstoInDistribution_gScore (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hnorm : ∀ a, Tendsto (fun n => (open scoped Matrix.Norms.L2Operator in ‖D n a‖)) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓ : Tendsto (gInfo D) atTop (𝓝 Γ))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → EuclideanSpace ℝ (Fin q)} (hW : HasLaw W (multivariateGaussian 0 Γ) P') :
    TendstoInDistribution (fun n z => WithLp.toLp 2 (gScore D n z)) atTop W
      (fun _ => multivariateGaussian 0 1) P' := by
  refine tendstoInDistribution_multivariateGaussian_of_charFun
    (fun n => (measurable_toLp_gScore D n).aemeasurable) hΓ (posSemidef_of_tendsto_gInfo D hD hΓ) hW
    fun u => ?_
  have h := tendsto_integral_exp_gScore D hD hnorm hC (t := fun _ => u.ofLp) ⟨‖u.ofLp‖, fun _ => le_rfl⟩
  refine h.congr fun n => ?_
  rw [charFun_map_gScore]

/-- `tendstoInDistribution_gScore` with the limit taken as the identity under `N(0, Γ)`. -/
theorem tendstoInDistribution_gScore_id (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hnorm : ∀ a, Tendsto (fun n => (open scoped Matrix.Norms.L2Operator in ‖D n a‖)) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓ : Tendsto (gInfo D) atTop (𝓝 Γ)) :
    TendstoInDistribution (fun n z => WithLp.toLp 2 (gScore D n z)) atTop id
      (fun _ => multivariateGaussian 0 1) (multivariateGaussian 0 Γ) :=
  tendstoInDistribution_gScore D hD hnorm hC hΓ HasLaw.id

/-- **Score CLT along a subsequence** (the form used in LAN): if `φ` is strictly monotone and
`gInfo D (φ k) → Γ`, then `gScore D (φ k) ⇒ N(0, Γ)` under `N(0, I)`. -/
theorem tendstoInDistribution_gScore_comp (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hnorm : ∀ a, Tendsto (fun n => (open scoped Matrix.Norms.L2Operator in ‖D n a‖)) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto (fun k => gInfo D (φ k)) atTop (𝓝 Γ))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → EuclideanSpace ℝ (Fin q)} (hW : HasLaw W (multivariateGaussian 0 Γ) P') :
    TendstoInDistribution (fun k (z : EuclideanSpace ℝ (Fin (m (φ k)))) => WithLp.toLp 2 (gScore D (φ k) z))
      atTop W (fun _ => multivariateGaussian 0 1) P' := by
  obtain ⟨C, hC⟩ := hC
  exact tendstoInDistribution_gScore (m := fun k => m (φ k)) (fun k => D (φ k)) (fun k => hD (φ k))
    (fun a => (hnorm a).comp hφ.tendsto_atTop) ⟨C, fun k a => hC (φ k) a⟩ hΓ hW

end AsymptoticStats
