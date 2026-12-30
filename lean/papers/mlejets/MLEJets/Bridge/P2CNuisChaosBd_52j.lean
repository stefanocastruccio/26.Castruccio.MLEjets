import MLEJets.Bridge.P2CNuisChaosC1_52j
import MLEJets.NlBetaAffUpSmooth

/-!
# Hilbert–Schmidt bounds of the chaos derivative over a nuisance set

`supp/tool_lik.tex` l.300–316 (Step 2 of `thm:lk-main`(d): `tr(∂N)² ≤ C` on `𝒰ₙ × H`). With the Loewner bracket
`c Σ₀ ≤ Σₙ(u,η) ≤ C Σ₀` (as `affModelK_KH_52c` derives on the near region uniformly over `a(η) ∈ [a₋,a₊]`), the
directional derivative `S⁻¹(Σ₀^{-1/2}AΣ₀^{-1/2})S⁻¹` of the chaos matrix satisfies
`tr(·)² ≤ c⁻⁴ tr(Σ₀⁻¹AΣ₀⁻¹A)` (generic, `trace_sandwich_sq_le_gen` with `Q = I`).

* **`R52j.trace_St_sandwich_le_52j`** (generic, any covariance data).
* **`R52j.trace_dirMat_chaosDer_le_52j`** (generic): the bound for `dirMat (chaosDer_52j …)` of the reparametrized data.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R52j

open MeasureTheory Filter Topology Set Matrix
open AsymptoticStats (dirMat MatC1On MatDerivWithin)

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The whitened covariance satisfies the quadratic bracket of `Σₙ(u,η)` against `Σ₀`. -/
lemma St_quad_bracket_52j (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) {c C₁ : ℝ}
    (hbr : ∀ x : Fin (m n) → ℝ, c * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)) ≤ x ⬝ᵥ (C.Sig n u η *ᵥ x) ∧
      x ⬝ᵥ (C.Sig n u η *ᵥ x) ≤ C₁ * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x))) (x : Fin (m n) → ℝ) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((1 + C.Ef n u η) *ᵥ x) ∧ x ⬝ᵥ ((1 + C.Ef n u η) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x) := by
  set W := C.wh n C.η₀
  have hEf : 1 + C.Ef n u η = W * C.Sig n u η * Wᵀ := by simp [CovData.Ef, W]
  have hq : ∀ S : Matrix (Fin (m n)) (Fin (m n)) ℝ, x ⬝ᵥ ((W * S * Wᵀ) *ᵥ x) = (Wᵀ *ᵥ x) ⬝ᵥ (S *ᵥ (Wᵀ *ᵥ x)) :=
    fun S => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have h1 : x ⬝ᵥ x = (Wᵀ *ᵥ x) ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ (Wᵀ *ᵥ x)) := by
    rw [← hq, C.wh_whiten n C.η₀, Matrix.one_mulVec]
  rw [hEf, hq, h1]
  exact hbr (Wᵀ *ᵥ x)

/-- **The sandwich bound under a Loewner bracket**: `tr((S⁻¹BS⁻¹)²) ≤ c⁻⁴tr(Σ₀⁻¹AΣ₀⁻¹A)`, `S = Σ₀^{-1/2}Σₙ(u,η)Σ₀^{-1/2}`,
`B = Σ₀^{-1/2}AΣ₀^{-1/2}`, `A` symmetric. -/
theorem trace_St_sandwich_le_52j (C : CovData m q N) (n : ℕ) (u : Fin q → ℝ) (η : N) {c C₁ : ℝ} (hc : 0 < c)
    (hbr : ∀ x : Fin (m n) → ℝ, c * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)) ≤ x ⬝ᵥ (C.Sig n u η *ᵥ x) ∧
      x ⬝ᵥ (C.Sig n u η *ᵥ x) ≤ C₁ * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)))
    {A : Matrix (Fin (m n)) (Fin (m n)) ℝ} (hA : Aᵀ = A) :
    (((C.St n u η)⁻¹ * (C.wh n C.η₀ * A * (C.wh n C.η₀)ᵀ) * (C.St n u η)⁻¹) *
        ((C.St n u η)⁻¹ * (C.wh n C.η₀ * A * (C.wh n C.η₀)ᵀ) * (C.St n u η)⁻¹)).trace ≤
      c⁻¹ ^ 4 * ((C.Sig n 0 C.η₀)⁻¹ * A * (C.Sig n 0 C.η₀)⁻¹ * A).trace := by
  set W := C.wh n C.η₀
  have hE : (C.Ef n u η).IsHermitian := by
    have h := C.St_symm n u η
    rw [C.St_eq] at h
    have : (C.Ef n u η)ᵀ = C.Ef n u η := by
      have h2 := congrArg (fun X => X - 1) h
      simpa [Matrix.transpose_add] using h2
    exact this
  have hsp : ∀ i, c ≤ 1 + hE.eigenvalues i := fun i =>
    (GaussianLean.eigenvalues_one_add_mem_of_quad' hE (St_quad_bracket_52j C n u η hbr) i).1
  have hQ : IsOrth (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) := ⟨by simp, by simp⟩
  have hB : (W * A * Wᵀ)ᵀ = W * A * Wᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]
  have hS : C.St n u η = cj 1 (1 + C.Ef n u η) := by
    rw [C.St_eq]; simp [cj]
  have h1 := trace_sandwich_sq_le_gen hQ hE hB hc hsp hS
  have hcj : cj (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) (W * A * Wᵀ) = W * A * Wᵀ := by simp [cj]
  rw [hcj, hs2_of_symm hB] at h1
  rw [GaussianLean.trace_whiten₂ (C.wh_whiten n C.η₀)]
  exact h1

/-- **The derivative bound for the chaos matrix of the reparametrized data**: under the bracket at `(u, ψ p)`,
`tr(dirMat(∂N)(v))² ≤ c⁻⁴ tr(Σ₀⁻¹(dirMat D v)Σ₀⁻¹(dirMat D v))` when `dirMat D v` is symmetric. -/
theorem trace_dirMat_chaosDer_le_52j (C : CovData m q N) (ψ : P → N) {p₀ : P} (hψ : ψ p₀ = C.η₀) (n : ℕ)
    (D : (Fin q → ℝ) × P → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ) (z v : (Fin q → ℝ) × P)
    {c C₁ : ℝ} (hc : 0 < c)
    (hbr : ∀ x : Fin (m n) → ℝ, c * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)) ≤ x ⬝ᵥ (C.Sig n z.1 (ψ z.2) *ᵥ x) ∧
      x ⬝ᵥ (C.Sig n z.1 (ψ z.2) *ᵥ x) ≤ C₁ * (x ⬝ᵥ (C.Sig n 0 C.η₀ *ᵥ x)))
    (hDs : (dirMat (D z) v)ᵀ = dirMat (D z) v) :
    (dirMat (chaosDer_52j C ψ p₀ n D z) v * dirMat (chaosDer_52j C ψ p₀ n D z) v).trace ≤
      c⁻¹ ^ 4 * ((C.Sig n 0 C.η₀)⁻¹ * dirMat (D z) v * (C.Sig n 0 C.η₀)⁻¹ * dirMat (D z) v).trace := by
  rw [dirMat_chaosDer_52j]
  have hSt : (C.comp ψ p₀).St n z.1 z.2 = C.St n z.1 (ψ z.2) := by
    rw [comp_St_eq_52j C ψ hψ]; rfl
  rw [hSt]
  exact trace_St_sandwich_le_52j C n z.1 (ψ z.2) hc hbr hDs

end MLEJets.Bridge.R52j
