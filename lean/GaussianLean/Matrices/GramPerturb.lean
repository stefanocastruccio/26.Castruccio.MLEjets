import GaussianLean.Matrices.SchurOpNorm
import GaussianLean.Matrices.RealComplexCovariance

/-!
# Perturbation of Gram matrices in the `ℓ²` operator norm, and positivity of real covariances

For vectors `w_k, w'_k, v_k, v'_k` in a complex inner product space (`k` in a finite type), write
`G(w,w') = (⟪w_k, w'_l⟫)_{kl}` for the (cross-)Gram matrix.

* `l2_opNorm_gram_sub_le`: if `‖∑ c_k (w_k - v_k)‖ ≤ η|c|`, `‖∑ c_k (w'_k - v'_k)‖ ≤ η'|c|`, `‖∑ c_k v_k‖ ≤ B|c|`,
  `‖∑ c_k v'_k‖ ≤ B'|c|`, then `‖G(w,w') - G(v,v')‖ ≤ ηB' + Bη' + ηη'` (from `l2_opNorm_gram_le`);
* `synth_le_of_gram`: `‖G(v,v) - I‖ ≤ e` gives `‖∑ c_k v_k‖ ≤ √(1+e)|c|`;
* `gram_perturb_signal`: the combination used for the signal part of `lem:nlsparse`: if the ideal vectors `q_k`,
  `q'_k` have `‖G(q,q) - I‖, ‖G(q',q') - I‖ ≤ e`, `‖G(q,q')‖ ≤ e'`, and the actual vectors are `η`-close in
  the synthesis sense, then `‖G(p,p) - I‖ ≤ e + δ`, `‖G(p,p')‖ ≤ e' + δ`, `δ = 2√(1+e)η + η²`, and the real block
  covariance (`realCov`) is within `e + e' + 2δ` of `I`;
* `opNorm_sub_one_le_of_entries`: Schur's test for `G - I`: diagonal errors `≤ e`, off-diagonal entries
  `≤ φ(k,l)` with `φ` symmetric and off-diagonal row sums `≤ r` give `‖G - I‖ ≤ e + r`;
* `realCov_posSemidef`: for `w_k ∈ ℂ^T`, `C_{kl} = ∑_j w_{kj} \bar w_{lj}`, `P_{kl} = ∑_j w_{kj} w_{lj}`, the real
  covariance `realCov C P` (`= 2·` the Gram matrix of `(Re w_k, Im w_k)`) is positive semidefinite; in
  inner-product form (`realCov_inner_posSemidef`), `C = (⟪w_k,w_l⟫)`, `P = (⟪w_k, \bar w_l⟫)`.
-/

namespace GaussianLean

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

variable {K : Type*} [Fintype K] [DecidableEq K]

set_option linter.unusedSectionVars false

section Perturb

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Entrywise: `G(w,w') - G(v,v') = G(w-v, w'-v') + G(w-v, v') + G(v, w'-v')`. -/
lemma gram_sub_eq (w w' v v' : K → H) :
    (Matrix.of fun k l => ⟪w k, w' l⟫_ℂ : Matrix K K ℂ) - Matrix.of (fun k l => ⟪v k, v' l⟫_ℂ) =
      Matrix.of (fun k l => ⟪(w - v) k, (w' - v') l⟫_ℂ) + Matrix.of (fun k l => ⟪(w - v) k, v' l⟫_ℂ) +
        Matrix.of (fun k l => ⟪v k, (w' - v') l⟫_ℂ) := by
  ext k l
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Pi.sub_apply, inner_sub_left,
    inner_sub_right]
  ring

/-- **Gram perturbation** in the `ℓ²` operator norm. -/
theorem l2_opNorm_gram_sub_le (w w' v v' : K → H) {η η' B B' : ℝ} (hη : 0 ≤ η) (hη' : 0 ≤ η')
    (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hw : ∀ c : K → ℂ, ‖∑ k, c k • (w k - v k)‖ ≤ η * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ K)‖)
    (hw' : ∀ c : K → ℂ, ‖∑ k, c k • (w' k - v' k)‖ ≤ η' * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ K)‖)
    (hv : ∀ c : K → ℂ, ‖∑ k, c k • v k‖ ≤ B * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ K)‖)
    (hv' : ∀ c : K → ℂ, ‖∑ k, c k • v' k‖ ≤ B' * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ K)‖) :
    ‖(Matrix.of fun k l => ⟪w k, w' l⟫_ℂ : Matrix K K ℂ) - Matrix.of (fun k l => ⟪v k, v' l⟫_ℂ)‖ ≤
      η * B' + B * η' + η * η' := by
  rw [gram_sub_eq]
  have hw0 : ∀ c : K → ℂ, ‖∑ k, c k • (w - v) k‖ ≤ η * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ K)‖ :=
    fun c => by simpa only [Pi.sub_apply] using hw c
  have hw0' : ∀ c : K → ℂ, ‖∑ k, c k • (w' - v') k‖ ≤ η' * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ K)‖ :=
    fun c => by simpa only [Pi.sub_apply] using hw' c
  have h1 := l2_opNorm_gram_le (w - v) (w' - v') hη hη' hw0 hw0'
  have h2 := l2_opNorm_gram_le (w - v) v' hη hB' hw0 hv'
  have h3 := l2_opNorm_gram_le v (w' - v') hB hη' hv hw0'
  have n1 := norm_add_le (Matrix.of (fun k l => ⟪(w - v) k, (w' - v') l⟫_ℂ) +
    Matrix.of (fun k l => ⟪(w - v) k, v' l⟫_ℂ)) (Matrix.of (fun k l => ⟪v k, (w' - v') l⟫_ℂ))
  have n2 := norm_add_le (Matrix.of (fun k l => ⟪(w - v) k, (w' - v') l⟫_ℂ))
    (Matrix.of (fun k l => ⟪(w - v) k, v' l⟫_ℂ))
  linarith

/-- `‖1‖ ≤ 1` in the `ℓ²` operator norm (Schur's test). -/
lemma l2_opNorm_one_le : ‖(1 : Matrix K K ℂ)‖ ≤ 1 := by
  refine l2_opNorm_le_of_sym_rowsum 1 (fun k l => if k = l then 1 else 0) zero_le_one
    (fun k l => ?_) (fun k l => ?_) (fun k => ?_)
  · by_cases h : k = l <;> simp [Matrix.one_apply, h]
  · by_cases h : k = l
    · simp [h]
    · simp [h, Ne.symm h]
  · simp

/-- **Synthesis bound from the Gram matrix**: `‖G(v,v) - I‖ ≤ e` gives `‖∑ c_k v_k‖ ≤ √(1+e)|c|`. -/
theorem synth_le_of_gram (v : K → H) {e : ℝ}
    (hG : ‖(Matrix.of fun k l => ⟪v k, v l⟫_ℂ : Matrix K K ℂ) - 1‖ ≤ e) (c : K → ℂ) :
    ‖∑ k, c k • v k‖ ≤ Real.sqrt (1 + e) * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ K)‖ := by
  set G : Matrix K K ℂ := Matrix.of fun k l => ⟪v k, v l⟫_ℂ
  have hGn : ‖G‖ ≤ 1 + e := by
    calc ‖G‖ = ‖(G - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖G - 1‖ + ‖(1 : Matrix K K ℂ)‖ := norm_add_le _ _
      _ ≤ e + 1 := add_le_add hG l2_opNorm_one_le
      _ = 1 + e := add_comm _ _
  set x : EuclideanSpace ℂ K := WithLp.toLp 2 c
  set u : H := ∑ k, c k • v k
  have hz : ∀ k, (G *ᵥ c) k = ⟪v k, u⟫_ℂ := by
    intro k
    simp only [G, u, Matrix.mulVec, dotProduct, Matrix.of_apply, inner_sum, inner_smul_right, mul_comm]
  have key : (‖u‖ ^ 2 : ℝ) = (⟪x, (WithLp.toLp 2 (G *ᵥ c) : EuclideanSpace ℂ K)⟫_ℂ).re := by
    have e1 : ⟪u, u⟫_ℂ = ∑ k, conj (c k) * ⟪v k, u⟫_ℂ := by
      calc ⟪u, u⟫_ℂ = ⟪∑ k, c k • v k, u⟫_ℂ := rfl
        _ = _ := by rw [sum_inner]; simp only [inner_smul_left]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), e1, PiLp.inner_apply]
    refine congrArg Complex.re (Finset.sum_congr rfl fun k _ => ?_)
    rw [← hz k]
    simp [x, RCLike.inner_apply, mul_comm]
  have h1 : ‖u‖ ^ 2 ≤ (1 + e) * ‖x‖ ^ 2 := by
    rw [key]
    calc _ ≤ ‖⟪x, (WithLp.toLp 2 (G *ᵥ c) : EuclideanSpace ℂ K)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖(WithLp.toLp 2 (G *ᵥ c) : EuclideanSpace ℂ K)‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖G‖ * ‖x‖) := mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec G c) (norm_nonneg _)
      _ ≤ ‖x‖ * ((1 + e) * ‖x‖) := by gcongr
      _ = (1 + e) * ‖x‖ ^ 2 := by ring
  have he : 0 ≤ 1 + e := le_trans (norm_nonneg _) hGn
  calc ‖u‖ = Real.sqrt (‖u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((1 + e) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (1 + e) * ‖x‖ := by rw [Real.sqrt_mul he, Real.sqrt_sq (norm_nonneg _)]

/-- **Gram perturbation for the sparse statistics** (signal part of `lem:nlsparse`): the ideal vectors `q, q'` have
near-identity Gram matrices and a small cross-Gram matrix; the actual vectors `p, p'` are `η`-close in the synthesis
sense. Then, with `δ = 2√(1+e)η + η²`, `‖G(p,p) - I‖ ≤ e + δ`, `‖G(p,p')‖ ≤ e' + δ` and the real block covariance is
within `e + e' + 2δ` of `I`. -/
theorem gram_perturb_signal (p p' q q' : K → H) {e e' η : ℝ} (hη : 0 ≤ η)
    (hq : ‖(Matrix.of fun k l => ⟪q k, q l⟫_ℂ : Matrix K K ℂ) - 1‖ ≤ e)
    (hq' : ‖(Matrix.of fun k l => ⟪q' k, q' l⟫_ℂ : Matrix K K ℂ) - 1‖ ≤ e)
    (hqq' : ‖(Matrix.of fun k l => ⟪q k, q' l⟫_ℂ : Matrix K K ℂ)‖ ≤ e')
    (hp : ∀ c : K → ℂ, ‖∑ k, c k • (p k - q k)‖ ≤ η * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ K)‖)
    (hp' : ∀ c : K → ℂ, ‖∑ k, c k • (p' k - q' k)‖ ≤ η * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ K)‖) :
    ‖(Matrix.of fun k l => ⟪p k, p l⟫_ℂ : Matrix K K ℂ) - 1‖ ≤ e + (2 * Real.sqrt (1 + e) * η + η ^ 2) ∧
      ‖(Matrix.of fun k l => ⟪p k, p' l⟫_ℂ : Matrix K K ℂ)‖ ≤ e' + (2 * Real.sqrt (1 + e) * η + η ^ 2) ∧
      ‖realCov (Matrix.of fun k l => ⟪p k, p l⟫_ℂ : Matrix K K ℂ) (Matrix.of fun k l => ⟪p k, p' l⟫_ℂ) - 1‖ ≤
        e + e' + 2 * (2 * Real.sqrt (1 + e) * η + η ^ 2) := by
  have hB := Real.sqrt_nonneg (1 + e)
  have h1 := l2_opNorm_gram_sub_le p p q q hη hη hB hB hp hp (synth_le_of_gram q hq) (synth_le_of_gram q hq)
  have h2 := l2_opNorm_gram_sub_le p p' q q' hη hη hB hB hp hp' (synth_le_of_gram q hq)
    (synth_le_of_gram q' hq')
  set Gp : Matrix K K ℂ := Matrix.of fun k l => ⟪p k, p l⟫_ℂ
  set Gq : Matrix K K ℂ := Matrix.of fun k l => ⟪q k, q l⟫_ℂ
  set Pp : Matrix K K ℂ := Matrix.of fun k l => ⟪p k, p' l⟫_ℂ
  set Pq : Matrix K K ℂ := Matrix.of fun k l => ⟪q k, q' l⟫_ℂ
  have hC : ‖Gp - 1‖ ≤ e + (2 * Real.sqrt (1 + e) * η + η ^ 2) := by
    calc ‖Gp - 1‖ = ‖(Gp - Gq) + (Gq - 1)‖ := by congr 1; abel
      _ ≤ ‖Gp - Gq‖ + ‖Gq - 1‖ := norm_add_le _ _
      _ ≤ _ := by nlinarith
  have hP : ‖Pp‖ ≤ e' + (2 * Real.sqrt (1 + e) * η + η ^ 2) := by
    calc ‖Pp‖ = ‖(Pp - Pq) + Pq‖ := by rw [sub_add_cancel]
      _ ≤ ‖Pp - Pq‖ + ‖Pq‖ := norm_add_le _ _
      _ ≤ _ := by nlinarith
  refine ⟨hC, hP, ?_⟩
  have := (far_real Gp Pp).1
  linarith

end Perturb

/-- **Schur's test for `G - I`**: diagonal errors `≤ e` and off-diagonal entries `≤ φ(k,l)`, `φ` symmetric with
off-diagonal row sums `≤ r`, give `‖G - I‖ ≤ e + r`. -/
theorem opNorm_sub_one_le_of_entries (G : Matrix K K ℂ) (φ : K → K → ℝ) {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (hdiag : ∀ k, ‖G k k - 1‖ ≤ e) (hoff : ∀ k l, k ≠ l → ‖G k l‖ ≤ φ k l) (hsym : ∀ k l, φ k l = φ l k)
    (hrow : ∀ k, ∑ l ∈ Finset.univ.erase k, φ k l ≤ r) : ‖G - 1‖ ≤ e + r := by
  refine l2_opNorm_le_of_sym_rowsum (G - 1) (fun k l => if k = l then e else φ k l) (by positivity)
    (fun k l => ?_) (fun k l => ?_) (fun k => ?_)
  · by_cases h : k = l
    · subst h; simpa [Matrix.one_apply] using hdiag k
    · simpa [Matrix.one_apply, h] using hoff k l h
  · by_cases h : k = l
    · simp [h]
    · simp [h, Ne.symm h, hsym k l]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [ite_true]
    have : ∑ l ∈ Finset.univ.erase k, (if k = l then e else φ k l) = ∑ l ∈ Finset.univ.erase k, φ k l :=
      Finset.sum_congr rfl fun l hl => by simp [Ne.symm (Finset.ne_of_mem_erase hl)]
    rw [this]; linarith [hrow k]

section RealCov

variable {T : Type*} [Fintype T]

/-- **`A^ε ≥ 0`**: for `w_k ∈ ℂ^T`, with `C_{kl} = ∑_j w_{kj} \bar w_{lj}` (`= E X_k \bar X_l` for `X_k = ∑_j w_{kj}ε_j`,
`ε` standard) and `P_{kl} = ∑_j w_{kj} w_{lj}` (`= E X_k X_l`), `realCov C P = 2 Bᵀ B` with `B` the real matrix of columns
`(Re w_k, Im w_k)`, hence positive semidefinite. -/
theorem realCov_posSemidef (w : K → T → ℂ) :
    (realCov (Matrix.of fun k l => ∑ j, w k j * conj (w l j) : Matrix K K ℂ)
      (Matrix.of fun k l => ∑ j, w k j * w l j)).PosSemidef := by
  let B : Matrix T (K ⊕ K) ℝ := Matrix.of fun j i => Sum.elim (fun k => (w k j).re) (fun k => (w k j).im) i
  have e : realCov (Matrix.of fun k l => ∑ j, w k j * conj (w l j) : Matrix K K ℂ)
      (Matrix.of fun k l => ∑ j, w k j * w l j) = (2 : ℝ) • (Bᴴ * B) := by
    ext (k | k) (l | l) <;>
      simp only [realCov, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, B, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, smul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Complex.re_sum,
        Complex.im_sum, Finset.mul_sum] <;>
      refine Finset.sum_congr rfl fun j _ => ?_ <;>
      simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring
  rw [e]
  exact (Matrix.posSemidef_conjTranspose_mul_self B).smul (by norm_num)

/-- `A^ε ≥ 0` in inner-product form: `C = (⟪w_k, w_l⟫)`, `P = (⟪w_k, w'_l⟫)` with `w'_l = \bar w_l` coordinatewise. -/
theorem realCov_inner_posSemidef (w w' : K → EuclideanSpace ℂ T) (hw' : ∀ l j, w' l j = conj (w l j)) :
    (realCov (Matrix.of fun k l => ⟪w k, w l⟫_ℂ : Matrix K K ℂ) (Matrix.of fun k l => ⟪w k, w' l⟫_ℂ)).PosSemidef := by
  have h := realCov_posSemidef (fun k j => conj (w k j))
  convert h using 2
  · ext k l
    simp only [Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, Complex.conj_conj]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · ext k l
    simp only [Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, hw']
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end RealCov

end GaussianLean
