import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# `C²` on an open set from first and second partial-derivative fields

`GaussianLean.contDiffOn_two_of_partials`: on an open `S ⊆ ℝ^q`, if `g` has derivative `∑ₐ g₁(t)ₐ·projₐ`, each
`g₁(·)ₐ` has derivative `∑_b g₂(t)ₐ_b·proj_b`, and the `g₂(·)ₐ_b` are continuous on `S`, then `g` is `C²` on `S`
(the form "`θ ↦ f_θ(ω)` is `C²`" of Assumption B from its partial-derivative fields).
-/

namespace GaussianLean

open ContinuousLinearMap

variable {q : ℕ}

/-- `C¹` on an open set from a derivative field `∑ₐ k(t)ₐ·projₐ` with continuous `k`. -/
theorem contDiffOn_one_of_partials {S : Set (Fin q → ℝ)} (hS : IsOpen S) {g : (Fin q → ℝ) → ℝ}
    {g1 : (Fin q → ℝ) → Fin q → ℝ}
    (h1 : ∀ t ∈ S, HasFDerivAt g (∑ a, g1 t a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a) t)
    (h2 : ∀ a, ContinuousOn (fun t => g1 t a) S) : ContDiffOn ℝ 1 g S := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hS]
  refine ⟨fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr (f := fun t => ∑ a, g1 t a • ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin q => ℝ) a) ?_ fun t ht => (h1 t ht).fderiv
  exact continuousOn_finsetSum _ fun a _ => (h2 a).smul continuousOn_const

/-- **`C²` from partial-derivative fields** on an open set of `ℝ^q`. -/
theorem contDiffOn_two_of_partials {S : Set (Fin q → ℝ)} (hS : IsOpen S) {g : (Fin q → ℝ) → ℝ}
    {g1 : (Fin q → ℝ) → Fin q → ℝ} {g2 : (Fin q → ℝ) → Fin q → Fin q → ℝ}
    (h1 : ∀ t ∈ S, HasFDerivAt g (∑ a, g1 t a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a) t)
    (h2 : ∀ t ∈ S, ∀ a, HasFDerivAt (fun s => g1 s a)
      (∑ b, g2 t a b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) b) t)
    (h3 : ∀ a b, ContinuousOn (fun t => g2 t a b) S) : ContDiffOn ℝ 2 g S := by
  have hk : ∀ a, ContDiffOn ℝ 1 (fun s => g1 s a) S := fun a =>
    contDiffOn_one_of_partials hS (fun t ht => h2 t ht a) (h3 a)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hS]
  refine ⟨fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContDiffOn.congr (f := fun t => ∑ a, g1 t a • ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin q => ℝ) a) ?_ fun t ht => (h1 t ht).fderiv
  exact ContDiffOn.sum fun a _ => (hk a).smul contDiffOn_const

end GaussianLean
