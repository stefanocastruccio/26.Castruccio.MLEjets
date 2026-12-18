import MLEJets.Bridge.ConditionsA
import GaussianLean.Matrices.L2Compression

/-!
# The `L²(C_h)` whitened representation (fix option (A) for `P3FoldSample`)

The paper (`sec:lk-setting`, `lem:pc-local`) whitens `Σₙ(u)` inside `L²(C_h)`: `V ≅ ℝ^m` is spanned by an orthonormal
family `φ₁,…,φ_m` (the whitened design), `Σ₀^{-1/2}Σ_uΣ₀^{-1/2} = I + ΠR_uΠ`, and `μ = Π(ω,ω)dω`. A finite `FinRep`
with fixed nodes cannot do this exactly (round 28c), so `P3FoldSample` is not provable there. `L2Rep` is the exact
representation: frequencies range over a measure space `(X, νₙ)` (for Part 3, `X = ℝ^d × Fin 2`, `νₙ = dω|_{C_h} ⊗ #`
for the cosine/sine parts), `Eₙ(u) = (∫ r_u φᵢφₗ dνₙ)ᵢₗ`, and the weight of (F3) is the density `Π(ω,ω) = ∑ᵢφᵢ(ω)²`
(`chrW`), so the Christoffel bound `μ ≤ C₀ dω` is pointwise (`chrW_le_of_unit`), with no sampling inequality.

Here: the structure, the whitening predicate, and the bounded-case matrix facts used by `lk_verify_bounded`:
symmetry, `‖Eₙ(u)‖ ≤ sup|r_u|`, the spectrum of `I + Eₙ(u)` in the range of `1 + r_u` (F1), and the Bessel bounds
`tr(Dₐ²) ≤ ∫(∂ₐr)²Π dν`, `tr Dₐ = ∫ ∂ₐr Π dν` (F3, exact). The plan to finish the switch is in `HANDOFF.md`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean.L2Compression
open scoped Matrix.Norms.L2Operator

/-- **`L²` whitened representation** (the paper's `V ⊂ L²(C_h)`): an orthonormal family `φ n` in `L²(νₙ)`, symbols
`r n u η : X → ℝ` with `r_{0,η₀} = 0`, first/second `u`-derivatives, envelopes `M`, radius `ρ`. The weight of (F3)
is not a field: it is `chrW (φ n)`. -/
structure L2Rep (q : ℕ) (N : Type*) (m : ℕ → ℕ) (X : Type*) [MeasurableSpace X] where
  ν : ℕ → Measure X
  φ : ∀ n, Fin (m n) → X → ℝ
  ortho : ∀ n, L2Ortho (ν n) (φ n)
  η₀ : N
  r : ℕ → (Fin q → ℝ) → N → X → ℝ
  r_zero : ∀ n x, r n 0 η₀ x = 0
  Dr : ℕ → (Fin q → ℝ) → N → X → ((Fin q → ℝ) →L[ℝ] ℝ)
  D2r : ℕ → Fin q → (Fin q → ℝ) → N → X → ((Fin q → ℝ) →L[ℝ] ℝ)
  M : ℕ → Fin q → X → ℝ
  ρ : ℕ → X → ℝ

namespace L2Rep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-- `Eₙ(u,η) = ΠR_{u,η}Π` in the coordinates `φ`. -/
noncomputable def Eη (n : ℕ) (u : Fin q → ℝ) (η : N) : Matrix (Fin (m n)) (Fin (m n)) ℝ := l2Mat (R.ν n) (R.φ n) (R.r n u η)

/-- `Eₙ(u) = Eₙ(u,η₀)`. -/
noncomputable def E (n : ℕ) (u : Fin q → ℝ) : Matrix (Fin (m n)) (Fin (m n)) ℝ := R.Eη n u R.η₀

/-- `∂_{u_a} r_{u,η}`. -/
noncomputable def dr (n : ℕ) (a : Fin q) (u : Fin q → ℝ) (η : N) : X → ℝ := fun x => R.Dr n u η x (Pi.single a 1)

/-- `Dₙₐ = Π(∂ₐR_{0,η₀})Π`. -/
noncomputable def D (n : ℕ) (a : Fin q) : Matrix (Fin (m n)) (Fin (m n)) ℝ := l2Mat (R.ν n) (R.φ n) (R.dr n a 0 R.η₀)

/-- `Σ` is whitened by `W` with the `L²` representation `R` (as `FinRep.WhitensCov`). -/
def WhitensCov (Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop :=
  ∀ n, IsUnit (W n).det ∧ W n * (W n)ᵀ = Sig n 0 R.η₀ ∧
    ∀ u η, (W n)⁻¹ * Sig n u η * ((W n)⁻¹)ᵀ = 1 + R.Eη n u η

lemma E_zero (n : ℕ) : R.E n 0 = 0 := by
  ext i l; simp [E, Eη, l2Mat, R.r_zero]

lemma Eη_symm (n : ℕ) (u : Fin q → ℝ) (η : N) : (R.Eη n u η)ᵀ = R.Eη n u η := l2Mat_transpose _ _

lemma D_symm (n : ℕ) (a : Fin q) : (R.D n a)ᵀ = R.D n a := l2Mat_transpose _ _

/-- **(F1), bounded case**: `c ≤ 1 + r_{u,η} ≤ C` a.e. ⇒ spectrum of `I + Eₙ(u,η)` in `[c,C]`. -/
theorem eigen_of_range {n : ℕ} {u : Fin q → ℝ} {η : N} {B c C : ℝ} (hb : BddSymb (R.ν n) (R.r n u η) B)
    (hr : ∀ᵐ x ∂R.ν n, c ≤ 1 + R.r n u η x ∧ 1 + R.r n u η x ≤ C) (i : Fin (m n)) :
    c ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i ∧
      1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i ≤ C :=
  eigen_l2Mat_of_range (R.ortho n) hb hr i

/-- `‖Eₙ(u,η)‖ ≤ ‖r_{u,η}‖_∞` (restricted norm `σ ≤ sup`). -/
theorem norm_Eη_le {n : ℕ} {u : Fin q → ℝ} {η : N} {B : ℝ} (hB : 0 ≤ B) (hb : BddSymb (R.ν n) (R.r n u η) B) :
    ‖R.Eη n u η‖ ≤ B :=
  norm_l2Mat_le (R.ortho n) hb hB

/-- `‖Dₙₐ‖ ≤ ‖∂ₐr‖_∞` (input of (F2)). -/
theorem norm_D_le {n : ℕ} {a : Fin q} {B : ℝ} (hB : 0 ≤ B) (hb : BddSymb (R.ν n) (R.dr n a 0 R.η₀) B) :
    ‖R.D n a‖ ≤ B :=
  norm_l2Mat_le (R.ortho n) hb hB

/-- **(F3), Bessel, exact form**: `tr(Dₙₐ²) ≤ ∫(∂ₐr)²Π(ω,ω) dν`. -/
theorem trace_D_sq_le {n : ℕ} {a : Fin q} {B : ℝ} (hb : BddSymb (R.ν n) (R.dr n a 0 R.η₀) B) :
    (R.D n a * R.D n a).trace ≤ ∫ x, R.dr n a 0 R.η₀ x ^ 2 * chrW (R.φ n) x ∂R.ν n :=
  trace_sq_l2Mat_le (R.ortho n) hb

/-- `tr Dₙₐ = ∫ ∂ₐr Π(ω,ω) dν`. -/
theorem trace_D {n : ℕ} {a : Fin q} {B : ℝ} (hb : BddSymb (R.ν n) (R.dr n a 0 R.η₀) B) :
    (R.D n a).trace = ∫ x, R.dr n a 0 R.η₀ x * chrW (R.φ n) x ∂R.ν n :=
  trace_l2Mat (R.ortho n) hb

/-- **The Christoffel bound of (V1), pointwise** (replaces `P3GridRep.mu_le` / `P3FoldSample`): if every
unit-norm element of `V` has value at most `κ(x)` in square at `x`, then `Π(x,x) ≤ κ(x)`. -/
theorem chrW_le {n : ℕ} (x : X) {κ : ℝ}
    (h : ∀ c : Fin (m n) → ℝ, ∑ i, c i ^ 2 ≤ 1 → lin (R.φ n) c x ^ 2 ≤ κ) : chrW (R.φ n) x ≤ κ :=
  chrW_le_of_unit _ x h

end L2Rep

end MLEJets.Bridge
