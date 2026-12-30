import MLEJets.GridTaper.ClosedformA2Decouple
import MLEJets.Bridge.ComposePart3Info
import MLEJets.GridEnvelopes
import GaussianLean.Elementary.PiLpTransfer

/-!
# `cor:closedform` (a2): `whMat` is the Whittle information of Part III (`thm:main2`)

The Whittle information of Part III at `θ₀` is `J_h = c_D/2 ∫_{C_h} s sᵀ` with `s_a = (∂_af)_h/f_h` on the cube
`C_h = [-π/h, π/h]^d ⊆ ℝ^d` (`P3FoldModelAB.Jmat`, built from `p3Sym`, `foldSum`, `gridCube`). For the linear jet
model `f = ∑μ_ab_a`, `∂_af = b_a`; with `c_D = |D|/(2π)^d`:

* **`whMat_eq_p3`**: `whMat D f V N i k = (V/(2π)^d)/2 ∫_{gridCube h 0} p3Sym h f̃ b̃ N i · p3Sym h f̃ b̃ N k`,
  `f̃ = f ∘ toLp`, `b̃_a = b_a ∘ toLp` — entry by entry the formula of `Jmat` (transfer `EuclideanSpace` ↔ `ℝ^d`,
  measure preserving).

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set GaussianLean.Poisson MLEJets.Bridge

namespace MLEJets.ClosedformA2W

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ}

lemma foldE_toLp (h : ℝ) (g : Freq d → ℝ) (x : Fin d → ℝ) :
    foldE h g (WithLp.toLp 2 x) = foldSum h (fun y => g (WithLp.toLp 2 y)) x := by
  unfold foldE foldSum
  congr 1

lemma whSym_toLp (N : ℕ) (i : Fin (J + 1)) (x : Fin d → ℝ) :
    whSym D f i N (WithLp.toLp 2 x) =
      p3Sym D.h (fun y => f (WithLp.toLp 2 y)) (fun a y => D.b a (WithLp.toLp 2 y)) N i x := by
  simp only [whSym, p3Sym, foldE_toLp]

lemma whCell_eq_preimage {h : ℝ} (hh : 0 < h) :
    whCell (d := d) h = (WithLp.ofLp ⁻¹' MLEJets.gridCube (d := d) h 0 : Set (Freq d)) := by
  ext ω
  simp only [whCell, Set.mem_ofPred_eq, mem_preimage]
  rw [MLEJets.mem_gridCube (by rw [sub_zero, one_mul]; positivity), sub_zero, one_mul]

/-- **`whMat` is the Part III Whittle information formula** (`Jmat`, `c_D = V/(2π)^d`, `∂_af = b_a`). -/
theorem whMat_eq_p3 (hh : ∀ N, 0 < D.h N) (V : ℝ) (N : ℕ) (i k : Fin (J + 1)) :
    whMat D f V N i k = V / (2 * π) ^ d / 2 * ∫ x in MLEJets.gridCube (d := d) (D.h N) 0,
      p3Sym D.h (fun y => f (WithLp.toLp 2 y)) (fun a y => D.b a (WithLp.toLp 2 y)) N i x *
      p3Sym D.h (fun y => f (WithLp.toLp 2 y)) (fun a y => D.b a (WithLp.toLp 2 y)) N k x := by
  rw [whMat, ← MLEJets.PcLower.setIntegral_ofLp, ← whCell_eq_preimage (hh N)]
  simp only [← whSym_toLp, WithLp.toLp_ofLp]
  ring

end MLEJets.ClosedformA2W
