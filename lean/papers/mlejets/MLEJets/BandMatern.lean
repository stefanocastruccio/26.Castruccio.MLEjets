import Mathlib
import GaussianLean.Lattice.LatticeBand

/-!
# `lem:bandmatern`: band condition for the Matérn family

(MLE-jets paper, `supp/part3.tex`, Lemma "Band condition for the Matérn family", just before
`ex:globalmatern`.)

Paper: for `d ≥ 1`, `[β₋, β₊] ⊂ (d/2, ∞)`, `β₀ ∈ [β₋, β₊]`, `A = {w ∈ ℝ^d : π/4 ≤ |w| ≤ π/2}`,
`Ψ_b(w) = ∑_{q∈ℤ^d}|w + 2πq|^{-2b}` and `φ_β = log(Ψ_β/Ψ_{β₀})`, there is `c > 0` with
`G(β) := inf_{a∈ℝ} ∫_A min{(φ_β(w) - a)², 1} dw ≥ c min{(β - β₀)², 1}` for all `β ∈ [β₋, β₊]`.

Lean: `Ψ_b = GaussianLean.latPowSum b` (Euclidean norm on `Freq d = EuclideanSpace ℝ (Fin d)`,
`2πq = latticePt d (2π) q`), `A = GaussianLean.bandAnnulus d`, `dw` Lebesgue measure; the infimum is
`⨅ a : ℝ` (a real infimum of a family bounded below by `0`). The statement is the paper's, with no extra
hypothesis. Fully verified (class 1); the general result is `GaussianLean.latPowSum_band`.
-/

namespace MLEJets

open GaussianLean MeasureTheory Set
open scoped Real

/-- **`lem:bandmatern`** (class 1). -/
theorem lem_bandmatern {d : ℕ} (hd : 1 ≤ d) {βm βp β₀ : ℝ} (hβm : (d : ℝ) / 2 < βm)
    (hβ₀ : β₀ ∈ Icc βm βp) :
    ∃ c > 0, ∀ β ∈ Icc βm βp, c * min ((β - β₀) ^ 2) 1 ≤
      ⨅ a : ℝ, ∫ w in bandAnnulus d,
        min ((Real.log (latPowSum β w / latPowSum β₀ w) - a) ^ 2) 1 :=
  latPowSum_band hd hβm hβ₀

end MLEJets
