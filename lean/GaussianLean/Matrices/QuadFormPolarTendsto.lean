/-
Convergence of a sequence of symmetric matrices from convergence of its quadratic forms (polarisation).
-/
import Mathlib

open Filter Topology Matrix

namespace GaussianLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `eₐᵀ M e_b = M a b`. -/
lemma single_dot_mulVec_single (M : Matrix ι ι ℝ) (a b : ι) :
    Pi.single a (1 : ℝ) ⬝ᵥ M *ᵥ Pi.single b 1 = M a b := by
  simp

/-- Polarisation identity for a symmetric matrix:
`2 M a b = q(eₐ + e_b) - q(eₐ) - q(e_b)`, `q(u) = uᵀ M u`. -/
lemma polar_entry (M : Matrix ι ι ℝ) (hM : M.IsSymm) (a b : ι) :
    2 * M a b = (Pi.single a 1 + Pi.single b 1) ⬝ᵥ M *ᵥ (Pi.single a 1 + Pi.single b 1)
      - Pi.single a (1 : ℝ) ⬝ᵥ M *ᵥ Pi.single a 1 - Pi.single b (1 : ℝ) ⬝ᵥ M *ᵥ Pi.single b 1 := by
  have hs : M b a = M a b := by
    have := congrFun (congrFun hM a) b
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_dot_mulVec_single, hs]
  ring

/-- If the quadratic forms of symmetric matrices `Mₙ` converge to those of a symmetric `Γ` in every direction,
then `Mₙ → Γ` entrywise. -/
theorem tendsto_entries_of_quadForm (M : ℕ → Matrix ι ι ℝ) (Γ : Matrix ι ι ℝ) (hM : ∀ n, (M n).IsSymm)
    (hΓ : Γ.IsSymm)
    (h : ∀ u : ι → ℝ, Tendsto (fun n => u ⬝ᵥ M n *ᵥ u) atTop (𝓝 (u ⬝ᵥ Γ *ᵥ u))) (a b : ι) :
    Tendsto (fun n => M n a b) atTop (𝓝 (Γ a b)) := by
  have key : Tendsto (fun n => 2 * M n a b) atTop (𝓝 (2 * Γ a b)) := by
    simp_rw [polar_entry _ (hM _) a b, polar_entry Γ hΓ a b]
    exact ((h _).sub (h _)).sub (h _)
  have := key.const_mul (1 / 2 : ℝ)
  simpa [← mul_assoc] using this

end GaussianLean
