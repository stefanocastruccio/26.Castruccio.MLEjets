import GaussianLean.Traces.TestVectors
import GaussianLean.Elementary.WeightedSquares
import GaussianLean.Matrices.QuadFormBounds

/-!
# Hilbert–Schmidt test vectors for any finite index type

Moved from `MLEJets.KLMain` and `MLEJets.PaperLemmas` (general part). Namespace `GaussianLean.R1` kept (declaration names
unchanged).
* vector facts (`0 ≤ x ⬝ᵥ x` is `GaussianLean.dotProduct_self_nonneg'`): `dot_sq_le` (Cauchy–Schwarz; `dot_sq_le'` is the same statement), `dot_add_le`;
* `trace_mul_sq_le_gen` (Cauchy–Schwarz for the trace inner product of symmetric matrices) and `trace_proj_test_ge_gen`
  (`tr(Π S Π S) ≥ g⁻¹ ∑ₖ ⟨S uₖ, uₖ⟩²`, the Hilbert–Schmidt test of `Traces/TestVectors.lean` for any finite index types);
* `hadamard_of_rowsum`, `hadamard_of_op`, `lower_full`: the Gram bound `g` of the test from row sums or from `‖G_U‖_op`;
* `trace_compress_sq`, `trace_compress_sq_nonneg`: `tr((Π S Π)²) = tr(Π S Π S) ≥ 0`;
* (namespace `GaussianLean`) `tv_generic_c` (the test with model values `s(k)` in place of `⟨S uₖ, uₖ⟩`), `kl_split` and
  `kl_split_lower` (exact split of `tr((Π(cI+G)Π)²)` and its lower bound).
-/

namespace GaussianLean.R1

open Matrix

set_option linter.unusedSectionVars false

/-! ## Elementary vector facts -/

section Vec

variable {ι : Type*} [Fintype ι]


/-- Cauchy–Schwarz for `⬝ᵥ`: `(x ⬝ᵥ y)² ≤ (x ⬝ᵥ x)(y ⬝ᵥ y)`. -/
lemma dot_sq_le (x y : ι → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

/-- Same as `dot_sq_le` (kept name). -/
lemma dot_sq_le' (x y : ι → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := dot_sq_le x y

/-- Triangle inequality in squared form: `|x| ≤ A`, `|y| ≤ B` give `|x + y|² ≤ (A + B)²`. -/
lemma dot_add_le {x y : ι → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : x ⬝ᵥ x ≤ A ^ 2) (hy : y ⬝ᵥ y ≤ B ^ 2) :
    (x + y) ⬝ᵥ (x + y) ≤ (A + B) ^ 2 := by
  have hcs := dot_sq_le' x y
  have hxy : x ⬝ᵥ y ≤ A * B := by
    by_contra h
    push Not at h
    have h0 : 0 ≤ A * B := mul_nonneg hA hB
    have : (A * B) ^ 2 < (x ⬝ᵥ y) ^ 2 := by nlinarith
    have : (x ⬝ᵥ x) * (y ⬝ᵥ y) ≤ A ^ 2 * B ^ 2 :=
      mul_le_mul hx hy (GaussianLean.dotProduct_self_nonneg' y) (sq_nonneg A)
    nlinarith
  have e : (x + y) ⬝ᵥ (x + y) = x ⬝ᵥ x + 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm y x]; ring
  rw [e]; nlinarith

end Vec

/-! ## `lem:lower` for arbitrary finite index types (generalizes `trace_proj_test_ge`, stated there for `Fin n`) -/

section HSGen

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]

/-- Cauchy–Schwarz for the trace inner product of symmetric matrices. -/
theorem trace_mul_sq_le_gen (X Y : Matrix ι ι ℝ) (hX : Xᵀ = X) (hY : Yᵀ = Y) :
    (X * Y).trace ^ 2 ≤ (X * X).trace * (Y * Y).trace := by
  have key : ∀ A B : Matrix ι ι ℝ, (Aᵀ * B).trace = ∑ p : ι × ι, A p.1 p.2 * B p.1 p.2 := by
    intro A B
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : ι × ι => X p.1 p.2) (fun p => Y p.1 p.2)
  have e1 := key X Y; have e2 := key X X; have e3 := key Y Y
  rw [hX] at e1 e2; rw [hY] at e3
  rw [e1, e2, e3]; simpa [sq] using h

/-- **`lem:lower`** (Hilbert–Schmidt test), any finite index types: `tr(Π S Π S) ≥ g⁻¹ ∑ₖ ⟨S uₖ, uₖ⟩²`. -/
theorem trace_proj_test_ge_gen (P S : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (hSt : Sᵀ = S)
    (u : K → ι → ℝ) (hu : ∀ k, P *ᵥ u k = u k) (g : ℝ) (hg0 : 0 < g)
    (hg : ∀ a : K → ℝ, ∑ k, ∑ l, a k * a l * (u k ⬝ᵥ u l) ^ 2 ≤ g * ∑ k, a k ^ 2) :
    (∑ k, (u k ⬝ᵥ S *ᵥ u k) ^ 2) / g ≤ (P * S * P * S).trace := by
  set c : K → ℝ := fun k => u k ⬝ᵥ S *ᵥ u k
  set M := P * S * P
  set B : Matrix ι ι ℝ := ∑ k, c k • vecMulVec (u k) (u k)
  have hMt : Mᵀ = M := by simp [M, Matrix.transpose_mul, hPt, hSt, Matrix.mul_assoc]
  have hBt : Bᵀ = B := by
    simp only [B, Matrix.transpose_sum, Matrix.transpose_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; ext i j; simp [vecMulVec, mul_comm]
  have hMB : (M * B).trace = ∑ k, c k ^ 2 := by
    simp only [B, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, mul_vecMulVec, trace_vecMulVec,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : M *ᵥ u k ⬝ᵥ u k = c k := by
      simp only [M, c, ← Matrix.mulVec_mulVec, hu]
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPt, hu]
    rw [this]; ring
  have hBB : (B * B).trace = ∑ k, ∑ l, c k * c l * (u k ⬝ᵥ u l) ^ 2 := by
    simp only [B, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, vecMulVec_mul_vecMulVec, trace_vecMulVec, smul_eq_mul, dotProduct_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dotProduct_comm (u l) (u k)]; ring
  have hMM : (M * M).trace = (P * S * P * S).trace := by
    have e1 : M * M = P * S * P * S * P := by
      simp only [M]
      rw [show P * S * P * (P * S * P) = P * S * (P * P) * S * P by simp only [Matrix.mul_assoc], hP]
    rw [e1, Matrix.trace_mul_comm (P * S * P * S) P,
      show P * (P * S * P * S) = (P * P) * S * P * S by simp only [Matrix.mul_assoc], hP]
  have cs := trace_mul_sq_le_gen M B hMt hBt
  rw [hMB, hBB, hMM] at cs
  have hgc := hg c
  have hnn : 0 ≤ (P * S * P * S).trace := by
    rw [← hMM]; simpa [hMt] using trace_transpose_mul_self_nonneg M
  set s := ∑ k, c k ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun k _ => sq_nonneg _
  rcases hs.lt_or_eq with hspos | hszero
  · rw [div_le_iff₀ hg0]
    have : s ^ 2 ≤ (P * S * P * S).trace * (g * s) := le_trans cs (mul_le_mul_of_nonneg_left hgc hnn)
    nlinarith
  · rw [← hszero]; simpa using hnn

end HSGen

/-! ## `lem:lower`: the two Gram bounds give the Hadamard-square bound -/

section Hadamard

variable {ι K : Type*} [Fintype ι] [Fintype K]

/-- **Row-sum bound** (`g ≥ max_k ∑_l ⟨U_k,U_l⟩²`): `∑_{k,l} a_k a_l ⟨U_k,U_l⟩² ≤ g ∑ a_k²`. -/
theorem hadamard_of_rowsum (U : K → ι → ℝ) (g : ℝ) (hrow : ∀ k, ∑ l, (U k ⬝ᵥ U l) ^ 2 ≤ g) (a : K → ℝ) :
    ∑ k, ∑ l, a k * a l * (U k ⬝ᵥ U l) ^ 2 ≤ g * ∑ k, a k ^ 2 := by
  set x : K → K → ℝ := fun k l => (U k ⬝ᵥ U l) ^ 2 with hx
  have hsym : ∀ k l, x k l = x l k := fun k l => by simp only [hx, dotProduct_comm]
  have hx0 : ∀ k l, 0 ≤ x k l := fun k l => sq_nonneg _
  have h1 : ∀ k l, a k * a l * x k l ≤ (a k ^ 2 * x k l + a l ^ 2 * x k l) / 2 := by
    intro k l; nlinarith [mul_nonneg (sq_nonneg (a k - a l)) (hx0 k l)]
  have hA : ∑ k, ∑ l, a k ^ 2 * x k l ≤ g * ∑ k, a k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hrow k) (sq_nonneg _)
  have hB : ∑ k, ∑ l, a l ^ 2 * x k l ≤ g * ∑ k, a k ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [hsym _ _]
    exact hA
  calc ∑ k, ∑ l, a k * a l * x k l ≤ ∑ k, ∑ l, (a k ^ 2 * x k l + a l ^ 2 * x k l) / 2 :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h1 k l
    _ = (∑ k, ∑ l, a k ^ 2 * x k l + ∑ k, ∑ l, a l ^ 2 * x k l) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ (g * ∑ k, a k ^ 2 + g * ∑ k, a k ^ 2) / 2 := by gcongr
    _ = g * ∑ k, a k ^ 2 := by ring

/-- **Operator-norm bound** (`g ≥ ‖G_U‖_op`, i.e. `|∑ c_k U_k|² ≤ g|c|²`) for unit vectors `U_k`:
`∑_{k,l} a_k a_l ⟨U_k,U_l⟩² ≤ g ∑ a_k²`. (The `i`-th row of `∑_k a_k U_k U_kᵀ` is `∑_k (a_k U_k(i)) U_k`.) -/
theorem hadamard_of_op (U : K → ι → ℝ) (hU : ∀ k, U k ⬝ᵥ U k = 1) (g : ℝ)
    (hop : ∀ c : K → ℝ, (∑ k, c k • U k) ⬝ᵥ (∑ k, c k • U k) ≤ g * ∑ k, c k ^ 2) (a : K → ℝ) :
    ∑ k, ∑ l, a k * a l * (U k ⬝ᵥ U l) ^ 2 ≤ g * ∑ k, a k ^ 2 := by
  set v : ι → ι → ℝ := fun i => ∑ k, (a k * U k i) • U k
  have e1 : ∀ i, v i ⬝ᵥ v i = ∑ k, ∑ l, (a k * U k i) * (a l * U l i) * (U k ⬝ᵥ U l) := by
    intro i
    simp only [v, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [dotProduct_comm (U l) (U k)]; ring
  have e2 : ∑ i, ∑ k, ∑ l, (a k * U k i) * (a l * U l i) * (U k ⬝ᵥ U l) =
      ∑ k, ∑ l, a k * a l * (U k ⬝ᵥ U l) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    calc ∑ i, (a k * U k i) * (a l * U l i) * (U k ⬝ᵥ U l)
        = a k * a l * (U k ⬝ᵥ U l) * ∑ i, U k i * U l i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = a k * a l * (U k ⬝ᵥ U l) ^ 2 := by
          rw [show ∑ i, U k i * U l i = U k ⬝ᵥ U l from rfl]; ring
  rw [← e2, ← Finset.sum_congr rfl fun i _ => e1 i]
  calc ∑ i, v i ⬝ᵥ v i ≤ ∑ i, g * ∑ k, (a k * U k i) ^ 2 := Finset.sum_le_sum fun i _ => hop _
    _ = g * ∑ k, a k ^ 2 * (U k ⬝ᵥ U k) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = g * ∑ k, a k ^ 2 := by simp [hU]

/-- **`lem:lower`, full form.** If `g ≥ min{A, B}` where `A` bounds `‖G_U‖_op` and `B ≥ max_k ∑_l ⟨U_k,U_l⟩²`, then the
Hadamard-square bound holds with `g`, so `tr(Π S Π S) ≥ g⁻¹ ∑_k ⟨S U_k, U_k⟩²` (`trace_proj_test_ge`). -/
theorem lower_full [DecidableEq ι] (P S : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (hSt : Sᵀ = S)
    (U : K → ι → ℝ) (hU : ∀ k, U k ⬝ᵥ U k = 1) (hV : ∀ k, P *ᵥ U k = U k) (A B g : ℝ) (hg0 : 0 < g)
    (hA : ∀ c : K → ℝ, (∑ k, c k • U k) ⬝ᵥ (∑ k, c k • U k) ≤ A * ∑ k, c k ^ 2)
    (hB : ∀ k, ∑ l, (U k ⬝ᵥ U l) ^ 2 ≤ B) (hg : min A B ≤ g) :
    (∑ k, (U k ⬝ᵥ S *ᵥ U k) ^ 2) / g ≤ (P * S * P * S).trace := by
  refine trace_proj_test_ge_gen P S hP hPt hSt U hV g hg0 fun a => ?_
  have hs : 0 ≤ ∑ k, a k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  rcases min_le_iff.mp hg with h | h
  · exact (hadamard_of_op U hU A hA a).trans (mul_le_mul_of_nonneg_right h hs)
  · exact (hadamard_of_rowsum U B hB a).trans (mul_le_mul_of_nonneg_right h hs)

end Hadamard

/-- `tr((Π S Π)²) = tr(Π S Π S)`. -/
lemma trace_compress_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (P S : Matrix ι ι ℝ) (hP : P * P = P) :
    (P * S * P * (P * S * P)).trace = (P * S * P * S).trace := by
  rw [show P * S * P * (P * S * P) = P * S * (P * P) * S * P by simp only [Matrix.mul_assoc], hP,
    Matrix.trace_mul_comm (P * S * P * S) P, show P * (P * S * P * S) = (P * P) * S * P * S by
      simp only [Matrix.mul_assoc], hP]

/-- `tr((Π S Π)²) ≥ 0`. -/
lemma trace_compress_sq_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (P S : Matrix ι ι ℝ) (hPt : Pᵀ = P)
    (hS : Sᵀ = S) : 0 ≤ (P * S * P * (P * S * P)).trace := by
  have h := trace_transpose_mul_self_nonneg (P * S * P)
  have : (P * S * P)ᵀ = P * S * P := by simp [Matrix.transpose_mul, hPt, hS, Matrix.mul_assoc]
  rwa [this] at h


end GaussianLean.R1

namespace GaussianLean

open Matrix

variable {n K : ℕ}

theorem tv_generic_c (P S : Matrix (Fin n) (Fin n) ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (hSt : Sᵀ = S)
    (u : Fin K → Fin n → ℝ) (hu : ∀ k, P *ᵥ u k = u k) (g : ℝ) (hg0 : 0 < g)
    (hg : ∀ a : Fin K → ℝ, ∑ k, ∑ l, a k * a l * (u k ⬝ᵥ u l) ^ 2 ≤ g * ∑ k, a k ^ 2)
    (sv : Fin K → ℝ) (η : ℝ) (hη : 0 < η) :
    ((1 - η) * ∑ k, sv k ^ 2 - (∑ k, (u k ⬝ᵥ S *ᵥ u k - sv k) ^ 2) / η) / g ≤ (P * S * P * S).trace := by
  refine le_trans ?_ (trace_proj_test_ge P S hP hPt hSt u hu g hg0 hg)
  apply div_le_div_of_nonneg_right _ hg0.le
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have := sq_add_ge (sv k) (u k ⬝ᵥ S *ᵥ u k - sv k) η hη
  rw [show sv k + (u k ⬝ᵥ S *ᵥ u k - sv k) = u k ⬝ᵥ S *ᵥ u k by ring] at this
  linarith

/-- Exact split: `tr((Π(cI+G)Π)²) = c² tr Π + 2c tr(ΠG) + tr(ΠGΠG)`. -/
theorem kl_split (P G : Matrix (Fin n) (Fin n) ℝ) (hP : P * P = P) (c : ℝ) :
    (P * (c • 1 + G) * P * (P * (c • 1 + G) * P)).trace =
      c ^ 2 * P.trace + 2 * c * (P * G).trace + (P * G * P * G).trace := by
  have hE : P * (c • 1 + G) * P = c • P + P * G * P := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hP]
  rw [hE]
  have h1 : (P * G * P * P).trace = (P * G).trace := by
    rw [Matrix.mul_assoc, hP, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP]
  have h2 : (P * (P * G * P)).trace = (P * G).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP]
  have h3 : (P * G * P * (P * G * P)).trace = (P * G * P * G).trace := by
    rw [show P * G * P * (P * G * P) = P * G * (P * P) * G * P by simp only [Matrix.mul_assoc], hP,
      Matrix.trace_mul_comm (P * G * P * G) P, show P * (P * G * P * G) = (P * P) * G * P * G by
        simp only [Matrix.mul_assoc], hP]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, hP, h1, h2, h3]
  ring

/-- Lower bound: with `n' = tr Π > 0`, `tr(E²) ≥ ½ n' c² + tr(ΠGΠG) - 2 (tr(ΠG))² / n'`. -/
theorem kl_split_lower (P G : Matrix (Fin n) (Fin n) ℝ) (hP : P * P = P) (c : ℝ) (hn : 0 < P.trace) :
    (1 / 2) * P.trace * c ^ 2 + (P * G * P * G).trace - 2 * (P * G).trace ^ 2 / P.trace ≤
      (P * (c • 1 + G) * P * (P * (c • 1 + G) * P)).trace := by
  rw [kl_split P G hP c]
  have key : -(1 / 2) * P.trace * c ^ 2 - 2 * (P * G).trace ^ 2 / P.trace ≤ 2 * c * (P * G).trace := by
    have e : -(1 / 2) * P.trace * c ^ 2 - 2 * (P * G).trace ^ 2 / P.trace - 2 * c * (P * G).trace =
        -(P.trace * c + 2 * (P * G).trace) ^ 2 / (2 * P.trace) := by
      field_simp; ring
    have : -(P.trace * c + 2 * (P * G).trace) ^ 2 / (2 * P.trace) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (P.trace * c + 2 * (P * G).trace)]) (by linarith)
    linarith
  nlinarith

end GaussianLean
