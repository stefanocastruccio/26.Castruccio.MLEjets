import MLEJets.Bridge.L2NuisBaseL4
import MLEJets.Bridge.L2RemlContr

/-!
# `lem:remlfin`'s matrix condition from an `L²` representation with unbounded envelopes

`remlOpCond_of_l2` uses bounded envelopes (`Reg`) for the derivative link `V⁻¹Σ'ₐV⁻ᵀ = Dₙₐ`. With `RegL4` the link
is the `dSig` field of `L2Rep.scoreMatRep_L4`:

* `remlOpCond_of_l2_L4`: `RemlOpCond C` from `WhitensCov`, `IsDeriv`, `LocalM`, `RegL4`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.DeriveScoreHS
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]

/-- **`RemlOpCond` from the `L²` hypotheses, unbounded envelopes** (as `remlOpCond_of_l2`). -/
theorem remlOpCond_of_l2_L4 {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (hd : C.IsDeriv) (hL : R.LocalM) (hR : R.RegL4) :
    MLEJets.RemlFin.RemlOpCond C := by
  have hSM := R.scoreMatRep_L4 hd (L2Rep.whitensAt_of_whitensCov hW) hL hR
  have hrep : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * C.dSig n C.η₀ a * ((V n)⁻¹)ᵀ = R.D n a := by
    filter_upwards [hSM.dSig] with n hn a
    rw [← hη, hn a]
    have hu := (hW n).1
    have h2 : (V n)ᵀ * ((V n)⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
    calc (V n)⁻¹ * (V n * R.D n a * (V n)ᵀ) * ((V n)⁻¹)ᵀ
        = ((V n)⁻¹ * V n) * R.D n a * ((V n)ᵀ * ((V n)⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = R.D n a := by rw [Matrix.nonsing_inv_mul _ hu, h2, Matrix.one_mul, Matrix.mul_one]
  refine ⟨fun n => ∑ a, ‖R.D n a‖, ?_, ?_⟩
  · simpa using tendsto_finsetSum Finset.univ fun a _ => R.tendsto_norm_D hL.1 a
  · filter_upwards [hrep] with n hn
    have hV := (hW n).1
    refine ⟨(V n)ᵀ, by rwa [det_transpose], ?_, fun a => ?_⟩
    · rw [transpose_transpose, ← hη, (hW n).2.1]
    · have e : AsymptoticStats.Contrast.whiten (V n)ᵀ (C.dSig n C.η₀ a) = R.D n a := by
        rw [AsymptoticStats.Contrast.whiten, transpose_nonsing_inv, transpose_transpose,
          show ((V n)ᵀ)⁻¹ = ((V n)⁻¹)ᵀ from (transpose_nonsing_inv _).symm]
        exact hn a
      rw [e]
      exact Finset.single_le_sum (f := fun a => ‖R.D n a‖) (fun a _ => norm_nonneg _) (Finset.mem_univ a)

end MLEJets.Bridge
