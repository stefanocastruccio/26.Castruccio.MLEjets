import MLEJets.Bridge.L2ScoreUnifL4
import MLEJets.Bridge.P3OneStepL2
import MLEJets.Bridge.RepMatEntry

/-!
# (c) at the base point from an `L²` representation with unbounded envelopes

The score part of `thm:lk-main`(b) at `η* = η₀` (`L2Rep.scoreUnifHS_L4`) takes `NuisCondEigen C R.η₀`. At the base
point it follows from (H1)–(H3) and `‖Dₐ‖ → 0` (`nuisCondEigen_base`), which the representation gives under
`LocalM` and `RegL4` (`L2Rep.repMatConcl_L4` with `H = ∅`, `lanCond_of_rep_rm`, the derivative link of
`L2Rep.scoreMatRep_L4`).

* **`L2Rep.nuisCondEigen_base_L4`** (general).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.DeriveScoreHS

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]

/-- **`NuisCondEigen` at the base point from the `L²` representation, unbounded envelopes.** -/
theorem L2Rep.nuisCondEigen_base_L4 {R : L2Rep q N m X} {C : CovData m q N}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hd : C.IsDeriv) (hW : R.WhitensAt C.Sig V) (hη : R.η₀ = C.η₀)
    (hL : R.LocalM) (hR : R.RegL4) : NuisCondEigen C R.η₀ := by
  have hRM : RepMatConcl R.E R.D R.Eeta R.Beta (∅ : Set N) :=
    R.repMatConcl_L4 (w := fun _ => 0) (C₀ := 0) (d := 0) hL hR (fun η h => h.elim)
  have hSM := R.scoreMatRep_L4 hd hW hL hR
  have hV : ∀ n, IsUnit (V n).det ∧ V n * (V n)ᵀ = C.Sig n 0 C.η₀ := fun n => by
    have := (hW n).2.1; rw [hη] at this; exact ⟨(hW n).1, this⟩
  have hrep : ∀ n u, (V n)⁻¹ * C.Sig n u C.η₀ * ((V n)⁻¹)ᵀ = 1 + R.E n u := fun n u => by
    have := (hW n).2.2 u; rw [hη] at this; exact this
  have hrepD : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * C.dSig n C.η₀ a * ((V n)⁻¹)ᵀ = R.D n a := by
    filter_upwards [hSM.dSig] with n hn a
    rw [← hη, hn a]
    have hu := (hW n).1
    have h2 : (V n)ᵀ * ((V n)⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
    calc (V n)⁻¹ * (V n * R.D n a * (V n)ᵀ) * ((V n)⁻¹)ᵀ
        = ((V n)⁻¹ * V n) * R.D n a * ((V n)ᵀ * ((V n)⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = R.D n a := by rw [Matrix.nonsing_inv_mul _ hu, h2, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨hlan, hnD⟩ := lanCond_of_rep_rm hRM (fun n u => C.Sig n u C.η₀) (fun n a => C.dSig n C.η₀ a) V
    (fun n => C.wh n C.η₀) hV hrep hrepD (fun n => C.wh_whiten n C.η₀)
  rw [hη]
  exact nuisCondEigen_base C hlan hnD

end MLEJets.Bridge
