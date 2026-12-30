import MLEJets.GridTaper.CompanionCompleteJ0
import GaussianLean.Tapers.TaperParseval

/-!
# Companion `thm:grid`(a), `J = 0`: Parseval on the dual lattice (hypothesis (H2))

`∑_{m∈ℤ^d} |ĉ((2π/L)m)/ĉ(0)|² = κ_χ = L^d ∫χ⁴/(∫χ²)²` (companion paper, `proofs.tex`, proof of `thm:clt`,
Step 2, item 3: "by Parseval on the torus"). This is the `HasSum (rhoT D) (kappaChi D.χ D.L)` hypothesis of
`thm_grid_a_J0_L`. It follows from the library's `hasSum_norm_chat_sq`.
-/

open MeasureTheory Filter GaussianLean GaussianLean.TaperGrid GaussianLean.Taper
open scoped Real Topology

noncomputable section

namespace Microergodic.GridModelPaper

variable {d : ℕ} {D : GridDesign d 0} {f : Freq d → ℝ} {μ : Fin 1 → ℝ} {e : Fin 1 → Freq d → ℝ}
  {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- **(H2)**: `∑_m ρ̃(m) = κ_χ`, where `ρ̃(m) = |ĉ(-λ_m)/ĉ(0)|²`. -/
theorem hasSum_rhoT : HasSum (rhoT D) (kappaChi D.χ D.L) := by
  obtain ⟨a, ha⟩ := M.design.chi_cube
  have h := hasSum_norm_chat_sq M.isTaper M.design.L_pos (a := fun i => a i) ha
  have h2 := ((Equiv.neg (Fin d → ℤ)).hasSum_iff.2 h).div_const ((∫ x, D.χ x ^ 2) ^ 2)
  unfold kappaChi
  convert h2 using 1
  funext m
  simp only [rhoT, Function.comp_apply, Equiv.neg_apply, chat_zero, norm_div, div_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  rfl

end Microergodic.GridModelPaper
