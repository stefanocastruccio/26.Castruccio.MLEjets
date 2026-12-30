import MLEJets.Bridge.L2Rep
import MLEJets.Bridge.P3InfoABClosed
import GaussianLean.Matrices.L2CosSin

/-!
# The concrete `L²(C_h)` representation for Part 3 (FinRep fix, option (A), step 0)

For the folded covariance data `C : P3FoldCov` (`Σₙ(u,η) = Σ[F n u η · 1_{C_h}]`) and any `W n` with
`W Wᵀ = Σₙ(0,η₀)`, `P3FoldCov.l2Rep` is the paper's whitened representation `V ⊂ L²(C_h)`:
`X = E × Fin 2`, `νₙ = (Lebesgue on C_h) ⊗ count`, `φᵢ = f_{0,h}^{1/2} (cos, sin)`-trigonometric polynomials with
coefficients `W⁻ᵀeᵢ`, symbol `r_u = F_u/F_0 − 1`. Proved: orthonormality (a field), `l2Rep_whitens`
(`W⁻¹Σₙ(u,η)W⁻ᵀ = 1 + Eₙ(u,η)`), and the pointwise Christoffel reduction `l2Rep_chrW_le` (a bound on
`F_0(ω)|p(ω)|²` over unit-norm trigonometric polynomials bounds `Π(x,x)`). For the model of Assumptions A–B the
side conditions (`F_0 > 0`, measurable) are discharged (`P3FoldModelAB.l2Rep`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma specCov_indicator_Ch {N : ℕ} (x : Fin N → E) (h : ℝ) (F : E → ℝ) :
    specCov volume x ((Ch h : Set E).indicator F) = specCov (volume.restrict (Ch h)) x F := by
  ext j k
  simp only [specCov, of_apply]
  rw [← integral_indicator (measurableSet_Ch h)]
  congr 1; funext ω
  by_cases hω : ω ∈ (Ch h : Set E) <;> simp [Set.indicator, hω]

namespace P3FoldCov

variable (C : P3FoldCov q r d)

/-- **The concrete `L²(C_h)` representation** of the folded covariance data. -/
noncomputable def l2Rep (W : ∀ n, Matrix (Fin (C.N n)) (Fin (C.N n)) ℝ)
    (hpos : ∀ n ω, 0 < C.F n 0 C.η0 ω) (hmeas : ∀ n, Measurable (C.F n 0 C.η0))
    (hW : ∀ n, IsUnit (W n).det) (hWW : ∀ n, W n * (W n)ᵀ = C.Sig n 0 C.η0)
    (Dr : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → E × Fin 2 → ℝ) (ρ : ℕ → E × Fin 2 → ℝ) :
    L2Rep q (P3Vec r) C.N (E × Fin 2) where
  ν n := csMeas (volume.restrict (Ch (C.h n)))
  φ n := csBasis (C.F n 0 C.η0) (C.x n) (W n)⁻¹
  ortho n := by
    refine l2Ortho_csBasis (fun ω => (hpos n ω).le) (hmeas n) (C.F_int n 0 C.η0) _ _ ?_
    rw [← specCov_indicator_Ch, ← P3FoldCov.Sig, ← hWW n, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hW n),
      Matrix.one_mul, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (hW n), Matrix.transpose_one]
  η₀ := C.η0
  r n u η p := C.F n (WithLp.toLp 2 u) η p.1 / C.F n 0 C.η0 p.1 - 1
  r_zero n p := by
    simp only [WithLp.toLp_zero]
    rw [div_self (hpos n p.1).ne', sub_self]
  Dr := Dr
  D2r := D2r
  M := Me
  ρ := ρ

/-- **Whitening**: `W⁻¹Σₙ(u,η)W⁻ᵀ = 1 + Eₙ(u,η)` for the `L²(C_h)` representation. -/
theorem l2Rep_whitens {C : P3FoldCov q r d} {W : ∀ n, Matrix (Fin (C.N n)) (Fin (C.N n)) ℝ}
    {hpos : ∀ n ω, 0 < C.F n 0 C.η0 ω} {hmeas : ∀ n, Measurable (C.F n 0 C.η0)}
    {hW : ∀ n, IsUnit (W n).det} {hWW : ∀ n, W n * (W n)ᵀ = C.Sig n 0 C.η0}
    {Dr : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {Me : ℕ → Fin q → E × Fin 2 → ℝ} {ρ : ℕ → E × Fin 2 → ℝ} :
    (C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).WhitensCov (fun n u η => C.Sig n (WithLp.toLp 2 u) η) W := by
  intro n
  refine ⟨hW n, ?_, fun u η => ?_⟩
  · show W n * (W n)ᵀ = C.Sig n (WithLp.toLp 2 0) C.η0
    rw [WithLp.toLp_zero]; exact hWW n
  have hWW' : W n * (W n)ᵀ = specCov (volume.restrict (Ch (C.h n))) (C.x n) (C.F n 0 C.η0) := by
    rw [hWW n, P3FoldCov.Sig, specCov_indicator_Ch]
  show (W n)⁻¹ * specCov volume (C.x n) ((Ch (C.h n) : Set E).indicator (C.F n (WithLp.toLp 2 u) η)) *
    ((W n)⁻¹)ᵀ = 1 + l2Mat _ _ _
  rw [specCov_indicator_Ch]
  exact whiten_csBasis (hpos n) (hmeas n) (C.F_int n 0 C.η0) _ _ (hW n) hWW' (C.F_int n _ η)

/-- **Christoffel bound, pointwise reduction**: if every trigonometric polynomial on the design with
`∫_{C_h} F₀|p|² ≤ 1` has `F₀(ω)|p(ω)|² ≤ κ`, then `Π(x,x) ≤ κ` at `x = (ω,ε)`. -/
theorem l2Rep_chrW_le {C : P3FoldCov q r d} {W : ∀ n, Matrix (Fin (C.N n)) (Fin (C.N n)) ℝ}
    {hpos : ∀ n ω, 0 < C.F n 0 C.η0 ω} {hmeas : ∀ n, Measurable (C.F n 0 C.η0)}
    {hW : ∀ n, IsUnit (W n).det} {hWW : ∀ n, W n * (W n)ᵀ = C.Sig n 0 C.η0}
    {Dr : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {Me : ℕ → Fin q → E × Fin 2 → ℝ} {ρ : ℕ → E × Fin 2 → ℝ} (n : ℕ) (ω : E) (ε : Fin 2) {κ : ℝ}
    (h : ∀ a : Fin (C.N n) → ℝ,
      ∫ ω' in Ch (C.h n), C.F n 0 C.η0 ω' *
        ‖∑ s, (a s : ℂ) * Complex.exp ((⟪C.x n s, ω'⟫_ℝ : ℂ) * Complex.I)‖ ^ 2 ≤ 1 →
        C.F n 0 C.η0 ω * ‖∑ s, (a s : ℂ) * Complex.exp ((⟪C.x n s, ω⟫_ℝ : ℂ) * Complex.I)‖ ^ 2 ≤ κ) :
    chrW ((C.l2Rep W hpos hmeas hW hWW Dr D2r Me ρ).φ n) (ω, ε) ≤ κ := by
  have hB : (W n)⁻¹ * specCov (volume.restrict (Ch (C.h n))) (C.x n) (C.F n 0 C.η0) * ((W n)⁻¹)ᵀ = 1 := by
    rw [← specCov_indicator_Ch, ← P3FoldCov.Sig, ← hWW n, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hW n),
      Matrix.one_mul, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (hW n), Matrix.transpose_one]
  exact chrW_csBasis_le (fun ω => (hpos n ω).le) (hmeas n) (C.F_int n 0 C.η0) _ _ hB ω ε h

end P3FoldCov

namespace P3FoldModelAB

variable (M : P3FoldModelAB q r d)

lemma F_zero_pos (n : ℕ) (ω : E) : 0 < M.toFoldCov.F n 0 M.toFoldCov.η0 ω := by
  show 0 < foldE (M.h n) (M.fθ (M.ptS n 0 M.η0)) ω
  rw [M.ptS_zero_eta0]
  have hb := M.sup_bounds M.mem0
  exact foldSum_pos (mul_pos M.hAB.c_pos (rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _))
    hb.1 hb.2 M.hAB.s_gt (M.hh n) _

lemma F_zero_meas (n : ℕ) : Measurable (M.toFoldCov.F n 0 M.toFoldCov.η0) := by
  show Measurable (foldE (M.h n) (M.fθ (M.ptS n 0 M.η0)))
  rw [M.ptS_zero_eta0]
  exact foldE_meas (M.fθ_meas _ M.mem0) _

/-- **The `L²(C_h)` representation of the model of Assumptions A–B** (side conditions discharged). -/
noncomputable def l2Rep (W : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (hW : ∀ n, IsUnit (W n).det) (hWW : ∀ n, W n * (W n)ᵀ = M.toFoldCov.Sig n 0 M.toFoldCov.η0)
    (Dr : ℕ → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ))
    (D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin q → E × Fin 2 → ℝ) (ρ : ℕ → E × Fin 2 → ℝ) :
    L2Rep q (P3Vec r) M.N (E × Fin 2) :=
  M.toFoldCov.l2Rep W M.F_zero_pos M.F_zero_meas hW hWW Dr D2r Me ρ

end P3FoldModelAB

end MLEJets.Bridge
