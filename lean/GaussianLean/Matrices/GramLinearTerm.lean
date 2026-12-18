import GaussianLean.Matrices.EfficientInfo

/-!
# A vector plus a well-conditioned combination: absorbing a small linear term

In a real inner product space, let `u` be a vector and `w_i` (`i` in a finite type) vectors whose Gram matrix is
bounded below, `‖∑ x_i w_i‖² ≥ 2c|x|²`, and nearly orthogonal to `u`, `|⟪u, w_i⟫| ≤ ε_i‖u‖`. Then
`‖u + ∑ x_i w_i‖² ≥ (1 - |ε|²/c)‖u‖² + c|x|²` for every `x` (`norm_add_sum_sq_ge`).

This is the step *Efficient information* of `gd-thm:lower` (mlejets, `notes/design/lower.tex`): with `u = s_J`,
`w_j = s_j/b_j(K)` in `L²({1 ≤ |ω| ≤ K})` and `x_j = v_jb_j(K)`, `∫s_v² ≥ (1 - o(1))∫s_J² + c₁|x|²`.
-/

namespace GaussianLean

open Matrix
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι]

/-- **Absorbing a small linear term.** If `‖∑ x_i w_i‖² ≥ 2c|x|²` for all `x` (`c > 0`) and
`|⟪u, w_i⟫| ≤ ε_i‖u‖`, then `‖u + ∑ x_i w_i‖² ≥ (1 - |ε|²/c)‖u‖² + c|x|²`. -/
theorem norm_add_sum_sq_ge (u : H) (w : ι → H) {c : ℝ} (hc : 0 < c) (ε : ι → ℝ)
    (hG : ∀ x : ι → ℝ, 2 * c * (x ⬝ᵥ x) ≤ ‖∑ i, x i • w i‖ ^ 2)
    (hε : ∀ i, |⟪u, w i⟫_ℝ| ≤ ε i * ‖u‖) (x : ι → ℝ) :
    (1 - (ε ⬝ᵥ ε) / c) * ‖u‖ ^ 2 + c * (x ⬝ᵥ x) ≤ ‖u + ∑ i, x i • w i‖ ^ 2 := by
  have hexp := norm_add_sq_real u (∑ i, x i • w i)
  have hin : ⟪u, ∑ i, x i • w i⟫_ℝ = ∑ i, x i * ⟪u, w i⟫_ℝ := by
    rw [inner_sum]; simp [inner_smul_right]
  -- `t = ∑|x_i|ε_i‖u‖ ≥ -⟪u, ∑ x_i w_i⟫`
  set a : ι → ℝ := fun i => |x i|
  set e : ι → ℝ := fun i => ε i * ‖u‖
  have hlin : -(a ⬝ᵥ e) ≤ ⟪u, ∑ i, x i • w i⟫_ℝ := by
    rw [hin, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hε i
    have h2 : |x i * ⟪u, w i⟫_ℝ| ≤ |x i| * (ε i * ‖u‖) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    simp only [a, e]
    linarith [neg_abs_le (x i * ⟪u, w i⟫_ℝ)]
  have haa : a ⬝ᵥ a = x ⬝ᵥ x := by
    simp only [a, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [← sq, ← sq, sq_abs]
  have hee : e ⬝ᵥ e = (ε ⬝ᵥ ε) * ‖u‖ ^ 2 := by
    simp only [e, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hg : 0 ≤ e ⬝ᵥ e := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hq := GaussianLean.R1.quad_lower (t := a ⬝ᵥ e) (g := e ⬝ᵥ e) (s := x ⬝ᵥ x) hc hs hg
    (by rw [← haa, mul_comm]; exact GaussianLean.R1.dot_sq_le a e)
  have hGx := hG x
  have e1 : (1 - (ε ⬝ᵥ ε) / c) * ‖u‖ ^ 2 = ‖u‖ ^ 2 - (e ⬝ᵥ e) / c := by rw [hee]; ring
  rw [e1]
  nlinarith

end GaussianLean
