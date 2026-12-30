import GaussianLean.Tapers.GridEqForm
import GaussianLean.Traces.GramBessel

/-!
# The folded grid covariance is the dot-product covariance matrix

`specCov_grid_eq_covMat`: on the grid `x_i = h m_i` (Euclidean points `h • zE m_i`), the folded spectral covariance
`specCov volume x (1_{C_h} g_h)` (the form of `Σₙ` in the folded models, `P3FoldCov`) equals the covariance matrix
`covMat volume B (h m_i) g = (∫_{ℝ^d} g(ω) cos(ω·(t_i - t_j)) dω)_{ij}` with the dot product `B` (the form used by
`eq:form`, `covMat_grid_quad_gridVec`, and the far-region blocks). Class 1 (folding, `covMat_grid_entry_re`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.TaperGrid
open MeasureTheory Set Matrix GaussianLean.Poisson
open scoped Real RealInnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem specCov_grid_eq_covMat (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) {n : ℕ} {h : ℝ} (hh : 0 < h)
    (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j) (m : Fin n → Fin d → ℤ) {g : (Fin d → ℝ) → ℝ} (hg : FoldDens h g) :
    specCov volume (fun i => h • zE (m i)) ((Ch h : Set E).indicator (foldE h g)) =
      covMat volume B (fun i => h • intVec (m i)) g := by
  ext i j
  rw [covMat_grid_entry_re B hh hBdot m hg i j]
  simp only [specCov, Matrix.of_apply]
  rw [← integral_indicator (measurableSet_Ch h)]
  congr 1; ext ω
  by_cases hω : ω ∈ (Ch h : Set E)
  · rw [indicator_of_mem hω, indicator_of_mem hω, mul_comm]
    congr 2
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [zE, intVec, mul_comm]
    left; ring
  · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]

end GaussianLean.TaperGrid
