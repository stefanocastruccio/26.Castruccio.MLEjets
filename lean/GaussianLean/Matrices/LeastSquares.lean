import Mathlib

/-!
# Least-squares algebra of the estimator (paper: Section `sec:estimator`, Remark `rem:finiteN`,
Theorem `thm:clt` normalization, proof of `thm:clt` Step 2, delta method of `cor:materall`)

Finite-dimensional facts behind the estimator `μ̂_N = H_N⁻¹ ∑_k a(k) Z_k`, `H_N = ∑_k a(k) a(k)ᵀ`:

* the paper's formula is the ordinary least-squares estimator `(AᵀA)⁻¹ Aᵀ Z` of the design `A` with rows `a(k)`;
  it satisfies the normal equations and minimizes the residual sum of squares (uniquely, for full column rank);
* exactness `μ̂ = μ` when `Z = A μ`, and linearity in the data;
* exact covariance (sandwich) `(AᵀA)⁻¹ Aᵀ Σ A (AᵀA)⁻¹` when `Cov(Z) = Σ`, stated with Mathlib's `covariance`;
* with `Σ = diag(κ w_k²)` this is `κ H⁻¹ (∑ w_k² a(k)a(k)ᵀ) H⁻¹` (Remark `rem:finiteN`), and with `w_k ≡ μ₀`
  it is `μ₀² κ H⁻¹`;
* normalization by `D^{1/2}`: `D^{1/2} H⁻¹ D^{1/2} = H̃⁻¹`, `H̃ = D^{-1/2} H D^{-1/2}`, and
  `∑_k u(k)² = tᵀ H̃⁻¹ t` for `u(k) = tᵀ D^{1/2} H⁻¹ a(k)` (proof of `thm:clt`, end of Step 2);
* the symmetrization identity of Step 2;
* delta method: the variance of the linearization `∇g(μ)·μ̂` is `∇ᵀ V ∇`.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GaussianLean

variable {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]

/-- The ordinary least-squares estimator `(AᵀA)⁻¹ Aᵀ y`. -/
noncomputable def lsEstimator (A : Matrix m p ℝ) (y : m → ℝ) : p → ℝ :=
  (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)

omit [DecidableEq p] in
/-- Full column rank (injective design) makes the Gram matrix `AᵀA` positive definite. -/
theorem gram_posDef_of_injective (A : Matrix m p ℝ) (hA : Function.Injective A.mulVec) :
    (Aᵀ * A).PosDef := by
  have hps : (Aᵀ * A).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self A
  rw [hps.posDef_iff_mulVec_injective]
  intro x y hxy
  have hx : (Aᵀ * A) *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have h1 : (A *ᵥ (x - y)) ⬝ᵥ (A *ᵥ (x - y)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hx, zero_dotProduct]
  have h2 : A *ᵥ (x - y) = 0 := dotProduct_self_eq_zero.mp h1
  rw [mulVec_sub, sub_eq_zero] at h2
  exact hA h2

theorem gram_isUnit_det_of_injective (A : Matrix m p ℝ) (hA : Function.Injective A.mulVec) :
    IsUnit (Aᵀ * A).det :=
  (gram_posDef_of_injective A hA).det_pos.ne'.isUnit

/-- Linearity: `lsEstimator A y = L y` with `L = (AᵀA)⁻¹ Aᵀ`. -/
theorem lsEstimator_eq_mulVec (A : Matrix m p ℝ) (y : m → ℝ) :
    lsEstimator A y = ((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ y := by
  simp [lsEstimator, mulVec_mulVec]

theorem lsEstimator_add (A : Matrix m p ℝ) (y z : m → ℝ) :
    lsEstimator A (y + z) = lsEstimator A y + lsEstimator A z := by
  simp [lsEstimator, mulVec_add]

theorem lsEstimator_smul (A : Matrix m p ℝ) (c : ℝ) (y : m → ℝ) :
    lsEstimator A (c • y) = c • lsEstimator A y := by
  simp [lsEstimator, mulVec_smul]

/-- Exactness: if the data follow the linear model exactly, `y = A μ`, the estimator returns `μ`. -/
theorem lsEstimator_exact (A : Matrix m p ℝ) (hA : IsUnit (Aᵀ * A).det) (μ : p → ℝ) :
    lsEstimator A (A *ᵥ μ) = μ := by
  rw [lsEstimator, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hA, one_mulVec]

/-- Normal equations: `Aᵀ (y - A μ̂) = 0`. -/
theorem lsEstimator_normal_eq (A : Matrix m p ℝ) (hA : IsUnit (Aᵀ * A).det) (y : m → ℝ) :
    Aᵀ *ᵥ (y - A *ᵥ lsEstimator A y) = 0 := by
  rw [mulVec_sub, lsEstimator, mulVec_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ hA, one_mulVec, sub_self]

/-- Least squares: `μ̂` minimizes the residual sum of squares, with the Pythagorean decomposition
`‖y - Aμ‖² = ‖y - Aμ̂‖² + ‖A(μ̂ - μ)‖²`. -/
theorem lsEstimator_rss (A : Matrix m p ℝ) (hA : IsUnit (Aᵀ * A).det) (y : m → ℝ) (μ : p → ℝ) :
    (y - A *ᵥ μ) ⬝ᵥ (y - A *ᵥ μ) =
      (y - A *ᵥ lsEstimator A y) ⬝ᵥ (y - A *ᵥ lsEstimator A y) +
        (A *ᵥ (lsEstimator A y - μ)) ⬝ᵥ (A *ᵥ (lsEstimator A y - μ)) := by
  set μh := lsEstimator A y
  set r := y - A *ᵥ μh
  have hr : Aᵀ *ᵥ r = 0 := lsEstimator_normal_eq A hA y
  have hcross : r ⬝ᵥ (A *ᵥ (μh - μ)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hr, zero_dotProduct]
  have hsplit : y - A *ᵥ μ = r + A *ᵥ (μh - μ) := by
    simp only [r, mulVec_sub]; abel
  rw [hsplit]
  simp only [add_dotProduct, dotProduct_add, hcross, dotProduct_comm (A *ᵥ (μh - μ)) r]
  ring

theorem lsEstimator_minimizes (A : Matrix m p ℝ) (hA : IsUnit (Aᵀ * A).det) (y : m → ℝ) (μ : p → ℝ) :
    (y - A *ᵥ lsEstimator A y) ⬝ᵥ (y - A *ᵥ lsEstimator A y) ≤ (y - A *ᵥ μ) ⬝ᵥ (y - A *ᵥ μ) := by
  rw [lsEstimator_rss A hA y μ]
  have : 0 ≤ (A *ᵥ (lsEstimator A y - μ)) ⬝ᵥ (A *ᵥ (lsEstimator A y - μ)) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

/-- Uniqueness of the minimizer for an injective (full column rank) design. -/
theorem lsEstimator_unique (A : Matrix m p ℝ) (hA : Function.Injective A.mulVec) (y : m → ℝ)
    (μ : p → ℝ) (h : (y - A *ᵥ μ) ⬝ᵥ (y - A *ᵥ μ) ≤
      (y - A *ᵥ lsEstimator A y) ⬝ᵥ (y - A *ᵥ lsEstimator A y)) : μ = lsEstimator A y := by
  have hdet : IsUnit (Aᵀ * A).det := (gram_posDef_of_injective A hA).det_pos.ne'.isUnit
  rw [lsEstimator_rss A hdet y μ] at h
  set v := A *ᵥ (lsEstimator A y - μ)
  have h0 : v ⬝ᵥ v = 0 := le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have hv : v = 0 := dotProduct_self_eq_zero.mp h0
  have : A *ᵥ lsEstimator A y = A *ᵥ μ := by
    have := hv; simp only [v, mulVec_sub, sub_eq_zero] at this; exact this
  exact (hA this).symm

/-! ### The paper's form `μ̂_N = H_N⁻¹ ∑_k a(k) Z_k` -/

/-- The design matrix with rows `a(k)`. -/
def design (a : m → p → ℝ) : Matrix m p ℝ := Matrix.of a

/-- The Gram matrix `H_N = ∑_k a(k) a(k)ᵀ`. -/
def gram (a : m → p → ℝ) : Matrix p p ℝ := ∑ k, vecMulVec (a k) (a k)

omit [Fintype p] [DecidableEq p] in
theorem gram_eq (a : m → p → ℝ) : gram a = (design a)ᵀ * design a := by
  ext i j
  simp [gram, design, Matrix.mul_apply, vecMulVec_apply, Matrix.sum_apply]

/-- The paper's estimator `H_N⁻¹ ∑_k a(k) Z_k` is the least-squares estimator of `Z` on the regressors `a(k)`. -/
theorem paper_estimator_eq_ls (a : m → p → ℝ) (Z : m → ℝ) :
    (gram a)⁻¹ *ᵥ (∑ k, Z k • a k) = lsEstimator (design a) Z := by
  rw [lsEstimator, ← gram_eq]
  congr 1
  ext i
  simp [design, mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- The regressors and response of the paper: `a_j(k) = B_j(k)/B_0(k)` and `Z_k = |X_k|²/B_0(k)`. If the
mean of `|X_k|²` is exactly `∑_j μ_j B_j(k)`, the mean of `Z_k` is exactly `∑_j μ_j a_j(k)`, so the estimator
applied to the means returns `μ` (the remainder `R̃_θ` aside). No sign condition on `B_0` is needed for this
algebraic identity (Lean's `x/0 = 0` convention; the paper has `B_0 > 0`). -/
theorem paper_estimator_exact (B : m → p → ℝ) (B0 : m → ℝ)
    (hA : IsUnit (gram fun k j => B k j / B0 k).det) (μ : p → ℝ) :
    (gram fun k j => B k j / B0 k)⁻¹ *ᵥ
        (∑ k, ((∑ j, μ j * B k j) / B0 k) • (fun j => B k j / B0 k)) = μ := by
  rw [paper_estimator_eq_ls]
  have : (fun k => (∑ j, μ j * B k j) / B0 k) = design (fun k j => B k j / B0 k) *ᵥ μ := by
    ext k; simp only [design, mulVec, dotProduct, Finset.sum_div, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  rw [gram_eq] at hA
  exact lsEstimator_exact _ hA μ

/-! ### Covariances -/

section Cov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- Covariance of linear images: if `Cov(Y_i, Y_j) = Σ_ij`, then `Cov((LY)_a, (LY)_b) = (L Σ Lᵀ)_ab`. -/
theorem covariance_mulVec {q : Type*} [Fintype q] (L : Matrix q m ℝ) (Y : m → Ω → ℝ)
    (hY : ∀ i, MemLp (Y i) 2 P) (a b : q) :
    cov[fun ω => (L *ᵥ fun i => Y i ω) a, fun ω => (L *ᵥ fun i => Y i ω) b; P] =
      (L * Matrix.of (fun i j => cov[Y i, Y j; P]) * Lᵀ) a b := by
  simp only [mulVec, dotProduct]
  rw [covariance_fun_sum_fun_sum (X := fun i ω => L a i * Y i ω) (Y := fun j ω => L b j * Y j ω)
    (fun i => (hY i).const_mul _) (fun j => (hY j).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, Matrix.mul_apply, Matrix.of_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Sandwich formula.** If the data `Z` have covariance matrix `Σ`, the least-squares estimator has covariance
`(AᵀA)⁻¹ Aᵀ Σ A (AᵀA)⁻¹`. -/
theorem covariance_lsEstimator (A : Matrix m p ℝ) (Y : m → Ω → ℝ) (hY : ∀ i, MemLp (Y i) 2 P)
    (Sig : Matrix m m ℝ) (hSig : ∀ i j, cov[Y i, Y j; P] = Sig i j) (a b : p) :
    cov[fun ω => lsEstimator A (fun i => Y i ω) a, fun ω => lsEstimator A (fun i => Y i ω) b; P] =
      ((Aᵀ * A)⁻¹ * Aᵀ * Sig * A * (Aᵀ * A)⁻¹) a b := by
  simp_rw [lsEstimator_eq_mulVec]
  rw [covariance_mulVec _ Y hY]
  have hS : Matrix.of (fun i j => cov[Y i, Y j; P]) = Sig := by ext i j; simp [hSig]
  have hsymm : ((Aᵀ * A)⁻¹)ᵀ = (Aᵀ * A)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [hS, transpose_mul, transpose_transpose, hsymm]
  simp only [Matrix.mul_assoc]

/-- Delta method: for a function `g` with derivative `g'` at `μ`, the linearization `g'(μ̂)` of `g(μ̂)` has
variance `∇ᵀ V ∇`, where `∇_j = g'(e_j)` is the gradient and `V` the covariance of `μ̂`. -/
theorem delta_method_variance (g : (p → ℝ) → ℝ) (g' : (p → ℝ) →L[ℝ] ℝ) (μ : p → ℝ)
    (_hg : HasFDerivAt g g' μ) (Mu : p → Ω → ℝ) (hMu : ∀ i, MemLp (Mu i) 2 P)
    (hmeas : ∀ i, AEMeasurable (Mu i) P) :
    Var[fun ω => g' (fun i => Mu i ω); P] =
      (fun j => g' (Pi.single j 1)) ⬝ᵥ
        (Matrix.of (fun i j => cov[Mu i, Mu j; P]) *ᵥ fun j => g' (Pi.single j 1)) := by
  have hlin : ∀ x : p → ℝ, g' x = ∑ j, x j * g' (Pi.single j 1) := by
    intro x
    conv_lhs => rw [show x = ∑ j, x j • Pi.single j (1:ℝ) by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul]
  have hf : (fun ω => g' (fun i => Mu i ω)) = fun ω => ((Matrix.of fun (_ : Unit) j =>
      g' (Pi.single j 1)) *ᵥ fun i => Mu i ω) () := by
    ext ω; rw [hlin]; simp [mulVec, dotProduct, mul_comm]
  have hmeas' : AEMeasurable (fun ω => g' (fun i => Mu i ω)) P := by
    rw [hf]; simp only [mulVec, dotProduct, Matrix.of_apply]
    exact Finset.aemeasurable_fun_sum _ fun j _ => (hmeas j).const_mul _
  rw [← covariance_self hmeas', hf, covariance_mulVec _ Mu hMu]
  simp only [Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, Matrix.of_apply,
    transpose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_comm (Mu j) (Mu i)]; ring

end Cov

/-! ### Remark `rem:finiteN`: the sandwich with heteroscedastic weights -/

/-- With `Σ = diag(κ w_k²)`, the sandwich is `κ H⁻¹ (∑_k w_k² a(k)a(k)ᵀ) H⁻¹`. -/
theorem sandwich_diag (a : m → p → ℝ) (κ : ℝ) (w : m → ℝ) [DecidableEq m] :
    (gram a)⁻¹ * (design a)ᵀ * diagonal (fun k => κ * w k ^ 2) * design a * (gram a)⁻¹ =
      κ • ((gram a)⁻¹ * (∑ k, w k ^ 2 • vecMulVec (a k) (a k)) * (gram a)⁻¹) := by
  have hmid : (design a)ᵀ * diagonal (fun k => κ * w k ^ 2) * design a =
      κ • ∑ k, w k ^ 2 • vecMulVec (a k) (a k) := by
    ext i j
    simp [design, Matrix.mul_apply, diagonal, vecMulVec_apply, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hre : (gram a)⁻¹ * (design a)ᵀ * diagonal (fun k => κ * w k ^ 2) * design a * (gram a)⁻¹ =
      (gram a)⁻¹ * ((design a)ᵀ * diagonal (fun k => κ * w k ^ 2) * design a) * (gram a)⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [hre, hmid, Matrix.mul_smul, Matrix.smul_mul]

/-- With constant weights `w_k ≡ μ₀` the sandwich reduces to `μ₀² κ H⁻¹`. -/
theorem sandwich_const (a : m → p → ℝ) (κ μ₀ : ℝ) (hA : IsUnit (gram a).det) :
    κ • ((gram a)⁻¹ * (∑ k : m, μ₀ ^ 2 • vecMulVec (a k) (a k)) * (gram a)⁻¹) =
      (μ₀ ^ 2 * κ) • (gram a)⁻¹ := by
  rw [← Finset.smul_sum, ← gram, Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hA,
    Matrix.one_mul, smul_smul, mul_comm]

/-! ### Normalization by `D_N^{1/2}` -/

/-- `D^{1/2} H⁻¹ D^{1/2} = (D^{-1/2} H D^{-1/2})⁻¹ = H̃⁻¹` for a positive diagonal `D`. -/
theorem normalized_inv (H : Matrix p p ℝ) (hH : IsUnit H.det) (d : p → ℝ) (hd : ∀ j, 0 < d j) :
    diagonal (fun j => Real.sqrt (d j)) * H⁻¹ * diagonal (fun j => Real.sqrt (d j)) =
      (diagonal (fun j => (Real.sqrt (d j))⁻¹) * H * diagonal (fun j => (Real.sqrt (d j))⁻¹))⁻¹ := by
  have hs : ∀ j, Real.sqrt (d j) ≠ 0 := fun j => (Real.sqrt_pos.mpr (hd j)).ne'
  have hDD : diagonal (fun j => (Real.sqrt (d j))⁻¹) * diagonal (fun j => Real.sqrt (d j)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j; simp [hs j]
  have hDD' : diagonal (fun j => Real.sqrt (d j)) * diagonal (fun j => (Real.sqrt (d j))⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j; simp [hs j]
  symm
  apply Matrix.inv_eq_left_inv
  calc diagonal (fun j => Real.sqrt (d j)) * H⁻¹ * diagonal (fun j => Real.sqrt (d j)) *
        (diagonal (fun j => (Real.sqrt (d j))⁻¹) * H * diagonal (fun j => (Real.sqrt (d j))⁻¹))
      = diagonal (fun j => Real.sqrt (d j)) * H⁻¹ *
          (diagonal (fun j => Real.sqrt (d j)) * diagonal (fun j => (Real.sqrt (d j))⁻¹)) * H *
          diagonal (fun j => (Real.sqrt (d j))⁻¹) := by simp only [Matrix.mul_assoc]
    _ = diagonal (fun j => Real.sqrt (d j)) * (H⁻¹ *
          (diagonal (fun j => Real.sqrt (d j)) * diagonal (fun j => (Real.sqrt (d j))⁻¹)) * H) *
          diagonal (fun j => (Real.sqrt (d j))⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hDD', Matrix.mul_one, nonsing_inv_mul _ hH, Matrix.mul_one, hDD']

/-- Proof of `thm:clt`, Step 2: with `u(k) = tᵀ D^{1/2} H⁻¹ a(k)`, `∑_k u(k)² = tᵀ D^{1/2} H⁻¹ D^{1/2} t`
(`= tᵀ H̃⁻¹ t` by `normalized_inv`). -/
theorem sum_u_sq (a : m → p → ℝ) (hA : IsUnit (gram a).det) (Dh : Matrix p p ℝ) (hD : Dhᵀ = Dh)
    (t : p → ℝ) :
    ∑ k, (t ⬝ᵥ ((Dh * (gram a)⁻¹) *ᵥ a k)) ^ 2 = t ⬝ᵥ ((Dh * (gram a)⁻¹ * Dh) *ᵥ t) := by
  set H := gram a
  have hHs : (H⁻¹)ᵀ = H⁻¹ := by
    rw [transpose_nonsing_inv]; congr 1; simp [H, gram, transpose_sum, transpose_vecMulVec]
  set v := H⁻¹ *ᵥ (Dh *ᵥ t)
  have hk : ∀ k, t ⬝ᵥ ((Dh * H⁻¹) *ᵥ a k) = v ⬝ᵥ a k := by
    intro k
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mul, hHs, hD, ← mulVec_mulVec]
  simp_rw [hk, sq]
  have hsum : ∑ k, (v ⬝ᵥ a k) * (v ⬝ᵥ a k) = v ⬝ᵥ (H *ᵥ v) := by
    simp only [H, gram, Matrix.sum_mulVec, dotProduct_sum, vecMulVec_mulVec, dotProduct_smul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_comm (a k) v]
  have hHv : H *ᵥ v = Dh *ᵥ t := by
    simp only [v, mulVec_mulVec]
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hA, Matrix.one_mul]
  rw [hsum, hHv, dotProduct_comm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec t Dh,
    ← mulVec_transpose, hD]

/-- The symmetrization identity of Step 2 (proof of `thm:clt`): for symmetric weights `r_{kℓ} = r_{ℓk}`,
`∑_{k,ℓ} u_k u_ℓ r_{kℓ} = ∑_k u_k² ∑_ℓ r_{kℓ} - ½ ∑_{k,ℓ} r_{kℓ} (u_k - u_ℓ)²`. -/
theorem symmetrization (u : m → ℝ) (r : m → m → ℝ) (hr : ∀ k l, r k l = r l k) :
    ∑ k, ∑ l, u k * u l * r k l =
      ∑ k, u k ^ 2 * ∑ l, r k l - (1 / 2) * ∑ k, ∑ l, r k l * (u k - u l) ^ 2 := by
  have h1 : ∑ k, ∑ l, r k l * u l ^ 2 = ∑ k, ∑ l, r k l * u k ^ 2 := by
    rw [Finset.sum_comm]; simp_rw [hr]
  have h2 : ∑ k, ∑ l, r k l * (u k - u l) ^ 2 =
      ∑ k, ∑ l, r k l * u k ^ 2 + ∑ k, ∑ l, r k l * u l ^ 2 - 2 * ∑ k, ∑ l, u k * u l * r k l := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have h3 : ∑ k, u k ^ 2 * ∑ l, r k l = ∑ k, ∑ l, r k l * u k ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [h2, h1, h3]; ring

end GaussianLean
