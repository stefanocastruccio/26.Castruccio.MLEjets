import AsymptoticStats.MatrixCalculus

/-!
# `C¹` within a set of the score-remainder fields `S⁻¹AS⁻¹ - D₀` and `½tr(S⁻¹AS⁻¹) - ½tr(S⁻¹A) + ℓ`

Matrix calculus (`AsymptoticStats.MatrixCalculus`) for the fields of the score remainder of (b) (paper, proof of (b):
`W_a(u) = (I+E_u)⁻¹B_a(u)(I+E_u)⁻¹`, "differentiating the three factors of `W_a`"). For matrix fields `S`, `A` on a
set `K` of a real normed space with entrywise derivatives `S'`, `A'` within `K`, `S` invertible on `K`:

## Main results

* `wDer`, `dirMat_wDer`: the derivative of `W = S⁻¹AS⁻¹`,
  `∂ᵥW = -S⁻¹ṠS⁻¹AS⁻¹ + S⁻¹ȦS⁻¹ - S⁻¹AS⁻¹ṠS⁻¹` (`Ṡ = dirMat S' v`, `Ȧ = dirMat A' v`);
  `matDerivWithin_W`.
* `cDer`, `hasFDerivWithinAt_scoreConst`: the derivative of `½tr W - ½tr(S⁻¹A) + ℓ`.
* `matC1On_score`: **`AsymptoticStats.MatC1On K`** for `(S⁻¹AS⁻¹ - D₀, ½tr W - ½tr(S⁻¹A) + ℓ)` when `S'`, `A'` are
  continuous on `K` and `S`, `A`, `Ṡ`, `Ȧ`, `D₀` are symmetric.

All class 1 (no `sorry`, no `axiom`).
-/

namespace AsymptoticStats

open Matrix Set Filter Topology
open AsymptoticStats (dirMat MatC1On)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- The derivative of `S⁻¹A` at the values `P = S w`, `Q = A w`. -/
noncomputable def ivaDer (P Q : Matrix (Fin k) (Fin k) ℝ) (S' A' : Fin k → Fin k → E →L[ℝ] ℝ) :
    Fin k → Fin k → E →L[ℝ] ℝ :=
  mulDer P⁻¹ Q (invDer P S') A'

/-- The derivative of `W = S⁻¹AS⁻¹` at the values `P = S w`, `Q = A w`. -/
noncomputable def wDer (P Q : Matrix (Fin k) (Fin k) ℝ) (S' A' : Fin k → Fin k → E →L[ℝ] ℝ) :
    Fin k → Fin k → E →L[ℝ] ℝ :=
  mulDer (P⁻¹ * Q) P⁻¹ (ivaDer P Q S' A') (invDer P S')

/-- `∂ᵥ(S⁻¹A) = -S⁻¹ṠS⁻¹A + S⁻¹Ȧ`. -/
lemma dirMat_ivaDer (P Q : Matrix (Fin k) (Fin k) ℝ) (S' A' : Fin k → Fin k → E →L[ℝ] ℝ) (v : E) :
    dirMat (ivaDer P Q S' A') v = P⁻¹ * dirMat A' v - P⁻¹ * dirMat S' v * P⁻¹ * Q := by
  rw [ivaDer, dirMat_mulDer, dirMat_invDer]
  simp only [Matrix.neg_mul]; abel

/-- `∂ᵥW = -S⁻¹ṠS⁻¹AS⁻¹ + S⁻¹ȦS⁻¹ - S⁻¹AS⁻¹ṠS⁻¹`. -/
lemma dirMat_wDer (P Q : Matrix (Fin k) (Fin k) ℝ) (S' A' : Fin k → Fin k → E →L[ℝ] ℝ) (v : E) :
    dirMat (wDer P Q S' A') v = P⁻¹ * dirMat A' v * P⁻¹ - P⁻¹ * dirMat S' v * P⁻¹ * Q * P⁻¹ -
      P⁻¹ * Q * (P⁻¹ * dirMat S' v * P⁻¹) := by
  rw [wDer, dirMat_mulDer, dirMat_invDer, dirMat_ivaDer]
  simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]; abel

variable {S A : E → Matrix (Fin k) (Fin k) ℝ} {K : Set E}

/-- **Derivative of `W = S⁻¹AS⁻¹` within `K`**. -/
theorem matDerivWithin_W {S' A' : Fin k → Fin k → E →L[ℝ] ℝ} {w : E} (hS : MatDerivWithin S S' K w)
    (hA : MatDerivWithin A A' K w) (hu : IsUnit (S w).det) :
    MatDerivWithin (fun x => (S x)⁻¹ * A x * (S x)⁻¹) (wDer (S w) (A w) S' A') K w :=
  ((hS.inv hu).mul hA).mul (hS.inv hu)

/-- **Derivative of `S⁻¹A` within `K`**. -/
theorem matDerivWithin_iva {S' A' : Fin k → Fin k → E →L[ℝ] ℝ} {w : E} (hS : MatDerivWithin S S' K w)
    (hA : MatDerivWithin A A' K w) (hu : IsUnit (S w).det) :
    MatDerivWithin (fun x => (S x)⁻¹ * A x) (ivaDer (S w) (A w) S' A') K w :=
  (hS.inv hu).mul hA

/-- The derivative of the scalar part `c = ½tr W - ½tr(S⁻¹A) + ℓ`. -/
noncomputable def cDer (P Q : Matrix (Fin k) (Fin k) ℝ) (S' A' : Fin k → Fin k → E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ) :
    E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • trDer 1 (wDer P Q S' A') - (1 / 2 : ℝ) • trDer 1 (ivaDer P Q S' A') + ℓ

/-- **Derivative of the scalar part within `K`**. -/
theorem hasFDerivWithinAt_scoreConst {S' A' : Fin k → Fin k → E →L[ℝ] ℝ} {w : E} (hS : MatDerivWithin S S' K w)
    (hA : MatDerivWithin A A' K w) (hu : IsUnit (S w).det) (ℓ : E →L[ℝ] ℝ) :
    HasFDerivWithinAt (fun x => (1 / 2) * ((S x)⁻¹ * A x * (S x)⁻¹).trace - (1 / 2) * ((S x)⁻¹ * A x).trace + ℓ x)
      (cDer (S w) (A w) S' A' ℓ) K w := by
  have h1 := (matDerivWithin_W hS hA hu).hasFDerivWithinAt_trace 1
  have h2 := (matDerivWithin_iva hS hA hu).hasFDerivWithinAt_trace 1
  simp only [Matrix.one_mul] at h1 h2
  exact ((h1.const_mul (1 / 2)).sub (h2.const_mul (1 / 2))).add ℓ.hasFDerivWithinAt

omit [NormedSpace ℝ E] in
/-- Entries of products of matrix fields with continuous entries are continuous. -/
lemma continuousOn_mul_entry {P Q : E → Matrix (Fin k) (Fin k) ℝ} (hP : ∀ a b, ContinuousOn (fun w => P w a b) K)
    (hQ : ∀ a b, ContinuousOn (fun w => Q w a b) K) (a b : Fin k) :
    ContinuousOn (fun w => (P w * Q w) a b) K := by
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun c _ => (hP a c).mul (hQ c b)

/-- A family of linear forms is symmetric (`A a b = A b a`) iff all its directional matrices are. -/
lemma symm_of_dirMat {A : Fin k → Fin k → E →L[ℝ] ℝ} (h : ∀ v, (dirMat A v)ᵀ = dirMat A v) (a b : Fin k) :
    A a b = A b a := by
  ext v
  have := congrFun (congrFun (h v) b) a
  simpa [dirMat] using this

/-- Directional matrices of a symmetric family are symmetric. -/
lemma dirMat_transpose_of_symm {A : Fin k → Fin k → E →L[ℝ] ℝ} (h : ∀ a b, A a b = A b a) (v : E) :
    (dirMat A v)ᵀ = dirMat A v := by
  ext a b; simp [dirMat, h b a]

variable {S' A' : E → Fin k → Fin k → E →L[ℝ] ℝ}

/-- **`C¹` within `K` of the score-remainder fields.** If `S`, `A` have entrywise derivatives `S' w`, `A' w` within
`K` at every `w ∈ K`, continuous on `K`, `S w` is invertible on `K`, and `S w`, `A w`, `S' w`, `A' w`, `D₀` are
symmetric, then `(S⁻¹AS⁻¹ - D₀, ½tr(S⁻¹AS⁻¹) - ½tr(S⁻¹A) + ℓ)` is `MatC1On K` with derivatives `wDer`, `cDer`. -/
theorem matC1On_score (hS : ∀ w ∈ K, MatDerivWithin S (S' w) K w) (hA : ∀ w ∈ K, MatDerivWithin A (A' w) K w)
    (hu : ∀ w ∈ K, IsUnit (S w).det) (hSc : ∀ a b, ContinuousOn (fun w => S' w a b) K)
    (hAc : ∀ a b, ContinuousOn (fun w => A' w a b) K) (hSs : ∀ w ∈ K, (S w)ᵀ = S w)
    (hAs : ∀ w ∈ K, (A w)ᵀ = A w) (hS's : ∀ w ∈ K, ∀ a b, S' w a b = S' w b a)
    (hA's : ∀ w ∈ K, ∀ a b, A' w a b = A' w b a) (D₀ : Matrix (Fin k) (Fin k) ℝ) (hD₀ : D₀ᵀ = D₀)
    (ℓ : E →L[ℝ] ℝ) :
    MatC1On K (fun x => (S x)⁻¹ * A x * (S x)⁻¹ - D₀) (fun w => wDer (S w) (A w) (S' w) (A' w))
      (fun x => (1 / 2) * ((S x)⁻¹ * A x * (S x)⁻¹).trace - (1 / 2) * ((S x)⁻¹ * A x).trace + ℓ x)
      (fun w => cDer (S w) (A w) (S' w) (A' w) ℓ) := by
  have hinv : ∀ a b, ContinuousOn (fun x => (S x)⁻¹ a b) K := continuousOn_inv_entry hS hu
  have hAe : ∀ a b, ContinuousOn (fun x => A x a b) K := continuousOn_entry hA
  have hid : ∀ a b, ContinuousOn (fun w => invDer (S w) (S' w) a b) K := continuousOn_invDer hS hu hSc
  have hiva : ∀ a b, ContinuousOn (fun w => ivaDer (S w) (A w) (S' w) (A' w) a b) K :=
    continuousOn_mulDer hinv hAe hid hAc
  have hW : ∀ a b, ContinuousOn (fun w => wDer (S w) (A w) (S' w) (A' w) a b) K :=
    continuousOn_mulDer (continuousOn_mul_entry hinv hAe) hinv hiva hid
  have hSi : ∀ w ∈ K, ((S w)⁻¹)ᵀ = (S w)⁻¹ := fun w hw => by rw [transpose_nonsing_inv, hSs w hw]
  refine
    { deriv_mat := fun a b w hw => ?_
      deriv_const := fun w hw => hasFDerivWithinAt_scoreConst (hS w hw) (hA w hw) (hu w hw) ℓ
      cont_mat := hW
      cont_const := ?_
      symm := fun w hw => ?_
      symm' := fun w hw => symm_of_dirMat fun v => ?_ }
  · simpa using ((matDerivWithin_W (hS w hw) (hA w hw) (hu w hw)) a b).sub_const (D₀ a b)
  · have h1 := continuousOn_trDer (G := fun _ => (1 : Matrix (Fin k) (Fin k) ℝ)) (fun _ _ => continuousOn_const) hW
    have h2 := continuousOn_trDer (G := fun _ => (1 : Matrix (Fin k) (Fin k) ℝ)) (fun _ _ => continuousOn_const)
      hiva
    exact ((h1.const_smul (1 / 2 : ℝ)).sub (h2.const_smul (1 / 2 : ℝ))).add continuousOn_const
  · rw [transpose_sub, hD₀]
    simp [Matrix.transpose_mul, hSi w hw, hAs w hw, Matrix.mul_assoc]
  · have hSd := dirMat_transpose_of_symm (hS's w hw) v
    have hAd := dirMat_transpose_of_symm (hA's w hw) v
    rw [dirMat_wDer]
    simp only [transpose_sub, Matrix.transpose_mul, hSi w hw, hAs w hw, hSd, hAd, Matrix.mul_assoc]
    abel
