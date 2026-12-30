import MLEJets.Bridge.RepMatEntry
import MLEJets.Bridge.P3OneStepL2

/-!
# `NuisCondEigen` at a nuisance value from the matrix conclusions of the `L²` representation

`thm:lk-main`(b) at `η* ≠ η₀` (`supp/part3.tex`, `thm:onestep`, `prop:uniform` with a nuisance) needs
`NuisCondEigen C η*` for the covariance data `C` (input of `L2Rep.scoreUnifHS`). In the paper these are the
(c)-conditions of `sec:lk-hyp` at `η*`, which the `L²` route proves as the matrix record `RepMatConcl` (conditions
(c1)–(c3), spectrum, `tr E_{0,η}²`) for a representation at `η₀`, plus the (a)-conditions (`RepMatConcl` with `H = ∅`)
for a representation at `η*` itself.

* `CovData.nuisCondEigen_of_repMat`: `NuisCondEigen C η` from `RepMatConcl E D Eη B H` (`η ∈ H`) with the whitening
  equations of `Σ(·,η₀)` at `0`, of `Σ(0,η)`, `Σ'(η₀)`, `Σ'(η)` in the coordinates `V` of `η₀`, and the (a)-part at `η`
  (`RepMatConcl E' D' Eη' B' ∅` with a whitening `V'` of `Σ(·,η)`); generic in the covariance data (`lanCond_of_rep_rm`,
  `nuisConds_of_rep_rm` with `Bw = Σ(0,η₀)^{-1/2}`, `Bη = Σ(0,η)^{-1/2}`, `W = C.W`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ}

/-- **`NuisCondEigen` at `η` from the `L²` matrix conclusions** (`thm:lk-main`(c) inputs at `η`). -/
theorem CovData.nuisCondEigen_of_repMat (C : CovData m q N)
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {Eη : ∀ n, N → Matrix (Fin (m n)) (Fin (m n)) ℝ} {B : ∀ n, Fin q → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {H : Set N} (hR : RepMatConcl E D Eη B H) {η : N} (hη : η ∈ H)
    (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hV : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = C.Sig n 0 C.η₀)
    (hrepη : ∀ n, (V n)⁻¹ * C.Sig n 0 η * ((V n)⁻¹)ᵀ = 1 + Eη n η)
    (hrepD : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * C.dSig n C.η₀ a * ((V n)⁻¹)ᵀ = D n a)
    (hrepB : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * C.dSig n η a * ((V n)⁻¹)ᵀ = B n a η)
    {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {Eη' : ∀ n, N → Matrix (Fin (m n)) (Fin (m n)) ℝ} {B' : ∀ n, Fin q → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hR' : RepMatConcl E' D' Eη' B' ∅) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hV' : ∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = C.Sig n 0 η)
    (hrep' : ∀ n u, (V' n)⁻¹ * C.Sig n u η * ((V' n)⁻¹)ᵀ = 1 + E' n u)
    (hrepD' : ∀ᶠ n in atTop, ∀ a, (V' n)⁻¹ * C.dSig n η a * ((V' n)⁻¹)ᵀ = D' n a) :
    NuisCondEigen C η := by
  obtain ⟨hlan, hnD⟩ := lanCond_of_rep_rm hR' (fun n u => C.Sig n u η) (fun n a => C.dSig n η a) V'
    (fun n => C.wh n η) hV' hrep' hrepD' (fun n => C.wh_whiten n η)
  obtain ⟨-, hspec, htrF, htrM, hshift, hΔ⟩ := nuisConds_of_rep_rm hR hη (fun n => C.Sig n 0 C.η₀)
    (fun n => C.Sig n 0 η) (fun n a => C.dSig n C.η₀ a) (fun n a => C.dSig n η a) V
    (fun n => C.wh n C.η₀) (fun n => C.wh n η) hV hrepη hrepD hrepB (fun n => C.wh_whiten n C.η₀)
    (fun n => C.wh_whiten n η) (fun n => C.W n η) (fun n a => C.Dw n η a) (fun n a => C.Dw n C.η₀ a)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hl : LANCond (fun n u => C.Ew n η u) (fun n a => C.Dw n η a) := hlan
  exact ⟨hl, hspec, htrF, htrM, hshift, hΔ, hnD⟩

end MLEJets.Bridge
