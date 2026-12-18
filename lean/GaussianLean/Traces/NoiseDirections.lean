import Mathlib
import GaussianLean.Matrices.QuadFormBounds

/-!
# Noise directions of the identifiability lemma (`lem:kl-main`(c)), matrix form

In the paper `V` is the closed span of the observation functionals in `L²(μ) ⊕ ℝⁿ`-type block structure, `Π` the orthogonal
projection onto it, `P₁ = 1 ⊕ 0` the projection onto the field block, and `R_p = r_p ⊕ r_n` the multiplication operator of the
perturbation, so that `E_p` is the compression `Π R_p Π` and `tr(E_p²) = tr((Π R_p Π)²)`. Everything enters through the finite-rank
operators `Π`, `Π P₁ Π`, `Π R_p Π`, so the statement is proved in matrix form: `Π`, `P₁` orthogonal projections on `ℝ^ι`,
`G = P₁ G P₁` symmetric (the field part `r_p ⊕ 0`), `R = G + r (1 - P₁)` (the noise part `0 ⊕ r_n`). Then, with `n = tr Π`,
`N = tr(Π P₁ Π)` and `∫ r_p² dμ = ‖(r_p ⊕ 0) Π‖²_HS = tr(Π G² Π)`, for `δ ∈ (0, 1/4]`

  `tr((Π R Π)²) ≥ ¼ r² (n - N/δ) - δ tr(Π G² Π)`.

The proof follows the paper: the spectral subspace of `Π(1 - P₁)Π` for eigenvalues `≥ 1 - δ` lies in the range of `Π`, has
dimension `≥ n - N/δ`, and on each unit eigenvector `w` in it `⟨R w, w⟩² ≥ ¼ r² - δ ‖G w‖²`.
-/

namespace GaussianLean

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

/-- Trace in an orthonormal basis given by the columns of `U` with `U Uᵀ = 1`. -/
lemma trace_eq_sum_cols (U Y : Matrix ι ι ℝ) (hU : U * Uᵀ = 1) :
    Y.trace = ∑ i, (fun k => U k i) ⬝ᵥ (Y *ᵥ fun k => U k i) := by
  have h1 : Y.trace = (Uᵀ * Y * U).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [h1]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Cauchy–Schwarz for the dot product. -/
lemma dotProduct_sq_le (x y : ι → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

/-- `x ⬝ (A y) = (Aᵀ x) ⬝ y`. -/
lemma dotProduct_mulVec_eq (A : Matrix ι ι ℝ) (x y : ι → ℝ) : x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- For an orthogonal projection `P`, `x ⬝ P x = ‖P x‖² ≥ 0`. -/
lemma dot_proj_eq (P : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (x : ι → ℝ) :
    x ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
  rw [dotProduct_mulVec_eq P (P *ᵥ x) x, hPt, Matrix.mulVec_mulVec, hP, dotProduct_comm]

/-- For symmetric `P`, `x ⬝ P y = P x ⬝ y`. -/
lemma dot_symm (P : Matrix ι ι ℝ) (hPt : Pᵀ = P) (x y : ι → ℝ) : x ⬝ᵥ (P *ᵥ y) = (P *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec_eq, hPt]

/-- **`lem:kl-main`(c), noise directions, matrix form.** `Π`, `P₁` orthogonal projections, `G = P₁ G P₁` symmetric,
`R = G + r(1 - P₁)`, `0 < δ ≤ 1/4`. Then `tr((ΠRΠ)²) ≥ ¼ r² (tr Π - tr(Π P₁ Π)/δ) - δ tr(Π G² Π)`. -/
theorem kl_main_noise (Pi P₁ G : Matrix ι ι ℝ) (r δ : ℝ)
    (hPi : Pi * Pi = Pi) (hPit : Piᵀ = Pi) (hP₁ : P₁ * P₁ = P₁) (hP₁t : P₁ᵀ = P₁)
    (hGt : Gᵀ = G) (hG : P₁ * G * P₁ = G) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    1 / 4 * r ^ 2 * (Pi.trace - (Pi * P₁ * Pi).trace / δ) - δ * (Pi * (G * G) * Pi).trace ≤
      ((Pi * (G + r • (1 - P₁)) * Pi) * (Pi * (G + r • (1 - P₁)) * Pi)).trace := by
  -- basic consequences of `G = P₁ G P₁`
  have hP₁G : P₁ * G = G := by rw [← hG, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP₁]
  have hGP₁ : G * P₁ = G := by rw [← hG, Matrix.mul_assoc, hP₁]
  set Q : Matrix ι ι ℝ := 1 - P₁ with hQ
  set B : Matrix ι ι ℝ := Pi * Q * Pi with hBdef
  set A : Matrix ι ι ℝ := Pi * P₁ * Pi with hAdef
  set R : Matrix ι ι ℝ := G + r • Q with hR
  set X : Matrix ι ι ℝ := Pi * R * Pi with hX
  have hQt : Qᵀ = Q := by simp [hQ, hP₁t]
  have hBt : Bᵀ = B := by simp [hBdef, Matrix.transpose_mul, hPit, hQt, Matrix.mul_assoc]
  have hRt : Rᵀ = R := by simp [hR, hGt, hQt]
  have hXt : Xᵀ = X := by simp [hX, Matrix.transpose_mul, hPit, hRt, Matrix.mul_assoc]
  have hAB : A + B = Pi * Pi := by
    simp only [hAdef, hBdef, hQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; abel
  have hPiB : Pi * B = B := by simp only [hBdef, ← Matrix.mul_assoc, hPi]
  -- eigen-decomposition of `B`
  have hBh : B.IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hBt]
  set U : Matrix ι ι ℝ := (hBh.eigenvectorUnitary : Matrix ι ι ℝ) with hUdef
  have hUmem := hBh.eigenvectorUnitary.2
  have hUU : U * Uᵀ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp hUmem
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hUtU : Uᵀ * U = 1 := mul_eq_one_comm.mp hUU
  set c : ι → ι → ℝ := fun i k => U k i with hc
  set μ : ι → ℝ := hBh.eigenvalues with hμ
  have hcB : ∀ i, B *ᵥ c i = μ i • c i := by
    intro i
    have := hBh.mulVec_eigenvectorBasis i
    have e : c i = ⇑(hBh.eigenvectorBasis i) := by
      funext k; simp [hc, hUdef]
    rw [e]; simpa using this
  have hcc : ∀ i, c i ⬝ᵥ c i = 1 := by
    intro i
    have := congrFun (congrFun hUtU i) i
    simpa [Matrix.mul_apply, dotProduct, hc] using this
  have htr : ∀ Y : Matrix ι ι ℝ, Y.trace = ∑ i, c i ⬝ᵥ (Y *ᵥ c i) := fun Y => trace_eq_sum_cols U Y hUU
  -- quantities in the eigenbasis
  set p : ι → ℝ := fun i => c i ⬝ᵥ (Pi *ᵥ c i) with hp
  set a : ι → ℝ := fun i => c i ⬝ᵥ (A *ᵥ c i) with ha
  have hμeq : ∀ i, μ i = c i ⬝ᵥ (B *ᵥ c i) := by
    intro i; rw [hcB, dotProduct_smul, hcc, smul_eq_mul, mul_one]
  have hpa : ∀ i, p i = a i + μ i := by
    intro i
    have : Pi *ᵥ c i = A *ᵥ c i + B *ᵥ c i := by
      rw [← Matrix.add_mulVec, hAB, hPi]
    simp only [hp, ha, this, dotProduct_add, hμeq]
  have ha0 : ∀ i, 0 ≤ a i := by
    intro i
    have : a i = (P₁ *ᵥ (Pi *ᵥ c i)) ⬝ᵥ (P₁ *ᵥ (Pi *ᵥ c i)) := by
      simp only [ha, hAdef]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_symm Pi hPit (c i) (P₁ *ᵥ (Pi *ᵥ c i)),
        ← dot_proj_eq P₁ hP₁ hP₁t]
    rw [this]; exact dotProduct_self_nonneg' _
  have hp0 : ∀ i, 0 ≤ p i := by
    intro i; simp only [hp]; rw [dot_proj_eq Pi hPi hPit]; exact dotProduct_self_nonneg' _
  -- eigenvectors with nonzero eigenvalue lie in the range of `Π`
  have hrange : ∀ i, 0 < μ i → Pi *ᵥ c i = c i := by
    intro i hi
    have h := congrArg (fun v => Pi *ᵥ v) (hcB i)
    simp only [Matrix.mulVec_mulVec, hPiB, Matrix.mulVec_smul] at h
    rw [hcB] at h
    have := congrArg (fun v => (μ i)⁻¹ • v) h
    simp only [smul_smul, inv_mul_cancel₀ hi.ne', one_smul] at this
    exact this.symm
  have hp1 : ∀ i, 0 < μ i → p i = 1 := by
    intro i hi; simp only [hp]; rw [hrange i hi, hcc]
  -- the counting step: `δ (n - #S) ≤ N`
  set S : Finset ι := Finset.univ.filter fun i => 1 - δ ≤ μ i with hS
  have hn : Pi.trace = ∑ i, p i := htr Pi
  have hN : A.trace = ∑ i, a i := htr A
  have hcount : δ * (Pi.trace - S.card) ≤ A.trace := by
    have e1 : Pi.trace - S.card = ∑ i ∈ Finset.univ.filter (fun i => ¬ (1 - δ ≤ μ i)), p i := by
      rw [hn, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 1 - δ ≤ μ i)]
      have : ∑ i ∈ S, p i = S.card := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        refine Finset.sum_congr rfl fun i hi => ?_
        have : 1 - δ ≤ μ i := (Finset.mem_filter.mp hi).2
        exact hp1 i (by linarith)
      rw [this]; ring
    rw [e1, Finset.mul_sum, hN]
    calc ∑ i ∈ Finset.univ.filter (fun i => ¬ (1 - δ ≤ μ i)), δ * p i
        ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ (1 - δ ≤ μ i)), a i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hlt : μ i < 1 - δ := lt_of_not_ge (Finset.mem_filter.mp hi).2
          rcases lt_or_ge 0 (μ i) with hpos | hnp
          · have := hpa i; rw [hp1 i hpos] at this ⊢; linarith
          · have := hpa i; nlinarith [hp0 i, ha0 i]
      _ ≤ ∑ i, a i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => ha0 i)
  have hcard : Pi.trace - A.trace / δ ≤ S.card := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hδ0]; linarith
  -- the test-vector step on each eigenvector of `S`
  have hvec : ∀ i ∈ S, 1 / 4 * r ^ 2 - δ * ((G *ᵥ (Pi *ᵥ c i)) ⬝ᵥ (G *ᵥ (Pi *ᵥ c i))) ≤
      (c i ⬝ᵥ (X *ᵥ c i)) ^ 2 := by
    intro i hi
    have hμi : 1 - δ ≤ μ i := (Finset.mem_filter.mp hi).2
    have hpos : 0 < μ i := by linarith
    have hw := hrange i hpos
    set w := c i
    have hXw : w ⬝ᵥ (X *ᵥ w) = w ⬝ᵥ (R *ᵥ w) := by
      simp only [hX, ← Matrix.mulVec_mulVec, hw]
      rw [dot_symm Pi hPit w (R *ᵥ w), hw]
    have hQw : w ⬝ᵥ (Q *ᵥ w) = μ i := by
      rw [hμeq i]
      show _ = w ⬝ᵥ (B *ᵥ w)
      rw [hBdef, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw, dot_symm Pi hPit w (Q *ᵥ w), hw]
    have hP₁w : w ⬝ᵥ (P₁ *ᵥ w) = 1 - μ i := by
      have : w ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w - w ⬝ᵥ (P₁ *ᵥ w) := by
        simp [hQ, Matrix.sub_mulVec, dotProduct_sub]
      rw [hcc] at this; linarith
    have hRw : w ⬝ᵥ (R *ᵥ w) = w ⬝ᵥ (G *ᵥ w) + r * μ i := by
      simp only [hR, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, hQw, smul_eq_mul]
    -- `(w ⬝ G w)² ≤ ‖P₁ w‖² ‖G w‖² ≤ δ ‖G w‖²`
    have hGw : (w ⬝ᵥ (G *ᵥ w)) ^ 2 ≤ δ * ((G *ᵥ w) ⬝ᵥ (G *ᵥ w)) := by
      have e : w ⬝ᵥ (G *ᵥ w) = (P₁ *ᵥ w) ⬝ᵥ (G *ᵥ w) := by
        conv_lhs => rw [← hP₁G]
        rw [← Matrix.mulVec_mulVec, dot_symm P₁ hP₁t w (G *ᵥ w)]
      have e2 : (P₁ *ᵥ w) ⬝ᵥ (P₁ *ᵥ w) = 1 - μ i := by rw [← dot_proj_eq P₁ hP₁ hP₁t, hP₁w]
      have cs := dotProduct_sq_le (P₁ *ᵥ w) (G *ᵥ w)
      rw [← e, e2] at cs
      have := dotProduct_self_nonneg' (G *ᵥ w)
      nlinarith
    rw [hXw, hRw, hw]
    have hμ2 : 9 / 16 ≤ μ i ^ 2 := by nlinarith
    have hr2 := sq_nonneg r
    set y := w ⬝ᵥ (G *ᵥ w)
    nlinarith [sq_nonneg (r * μ i + 2 * y)]
  -- `tr(X²) ≥ ∑_{i∈S} ⟨X cᵢ, cᵢ⟩²`
  have hXX : ∑ i ∈ S, (c i ⬝ᵥ (X *ᵥ c i)) ^ 2 ≤ (X * X).trace := by
    rw [htr (X * X)]
    calc ∑ i ∈ S, (c i ⬝ᵥ (X *ᵥ c i)) ^ 2 ≤ ∑ i, (c i ⬝ᵥ (X *ᵥ c i)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
      _ ≤ ∑ i, c i ⬝ᵥ ((X * X) *ᵥ c i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have cs := dotProduct_sq_le (c i) (X *ᵥ c i)
          rw [hcc, one_mul] at cs
          rw [← Matrix.mulVec_mulVec (c i) X X, dot_symm X hXt (c i) (X *ᵥ c i)]; exact cs
  -- `∑_{i∈S} ‖G Π cᵢ‖² ≤ tr(Π G² Π)`
  have hGG : ∑ i ∈ S, (G *ᵥ (Pi *ᵥ c i)) ⬝ᵥ (G *ᵥ (Pi *ᵥ c i)) ≤ (Pi * (G * G) * Pi).trace := by
    rw [htr]
    calc ∑ i ∈ S, (G *ᵥ (Pi *ᵥ c i)) ⬝ᵥ (G *ᵥ (Pi *ᵥ c i))
        ≤ ∑ i, (G *ᵥ (Pi *ᵥ c i)) ⬝ᵥ (G *ᵥ (Pi *ᵥ c i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => dotProduct_self_nonneg' _)
      _ = ∑ i, c i ⬝ᵥ ((Pi * (G * G) * Pi) *ᵥ c i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            dot_symm Pi hPit (c i) (G *ᵥ (G *ᵥ (Pi *ᵥ c i))), dot_symm G hGt (Pi *ᵥ c i) (G *ᵥ (Pi *ᵥ c i))]
  -- assemble
  have hsum := Finset.sum_le_sum hvec
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have h1 : 1 / 4 * r ^ 2 * (Pi.trace - A.trace / δ) ≤ (S.card : ℝ) * (1 / 4 * r ^ 2) := by
    nlinarith [sq_nonneg r]
  have h2 : δ * ∑ i ∈ S, (G *ᵥ (Pi *ᵥ c i)) ⬝ᵥ (G *ᵥ (Pi *ᵥ c i)) ≤ δ * (Pi * (G * G) * Pi).trace :=
    mul_le_mul_of_nonneg_left hGG hδ0.le
  linarith

/-- **`lem:kl-main`(c) in block form.** On `ℝ^α ⊕ ℝ^β` (field block `α`, noise block `β`), with `P₁ = 1 ⊕ 0`,
`R_p = r_p ⊕ r_n I` (`r_p` a symmetric matrix, the field part of the perturbation), for `0 < δ ≤ 1/4`:
`tr((Π R_p Π)²) ≥ ¼ r_n² (tr Π - tr(Π P₁ Π)/δ) - δ tr(Π (r_p² ⊕ 0) Π)`. Here `N = tr(Π P₁ Π) = μ(ℝ^d)` and
`tr(Π (r_p² ⊕ 0) Π) = ‖(r_p ⊕ 0)Π‖²_HS = ∫ r_p² dμ`. -/
theorem kl_main_noise_blocks {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Pi : Matrix (α ⊕ β) (α ⊕ β) ℝ) (rp : Matrix α α ℝ) (rn δ : ℝ)
    (hPi : Pi * Pi = Pi) (hPit : Piᵀ = Pi) (hrp : rpᵀ = rp) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    1 / 4 * rn ^ 2 * (Pi.trace - (Pi * Matrix.fromBlocks 1 0 0 0 * Pi).trace / δ) -
        δ * (Pi * Matrix.fromBlocks (rp * rp) 0 0 0 * Pi).trace ≤
      ((Pi * Matrix.fromBlocks rp 0 0 (rn • 1) * Pi) * (Pi * Matrix.fromBlocks rp 0 0 (rn • 1) * Pi)).trace := by
  set P₁ : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks 1 0 0 0
  set G : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks rp 0 0 0
  have hP₁ : P₁ * P₁ = P₁ := by simp [P₁, Matrix.fromBlocks_multiply]
  have hP₁t : P₁ᵀ = P₁ := by simp [P₁, Matrix.fromBlocks_transpose]
  have hGt : Gᵀ = G := by simp [G, Matrix.fromBlocks_transpose, hrp]
  have hG : P₁ * G * P₁ = G := by simp [P₁, G, Matrix.fromBlocks_multiply]
  have hR : G + rn • (1 - P₁) = Matrix.fromBlocks rp 0 0 (rn • 1) := by
    ext (i | i) (j | j) <;> simp [G, P₁, Matrix.one_apply]
  have hGG : G * G = Matrix.fromBlocks (rp * rp) 0 0 0 := by simp [G, Matrix.fromBlocks_multiply]
  have := kl_main_noise Pi P₁ G rn δ hPi hPit hP₁ hP₁t hGt hG hδ0 hδ
  rw [hR, hGG] at this
  exact this

end GaussianLean
