import GaussianLean.Tapers.CubeExponentials
import GaussianLean.Poisson.Euclidean
import GaussianLean.Lattice.PSeries
import GaussianLean.Lattice.FoldingEuclid

/-!
# Grid geometry in `ℝ^d`

A bounded set lies in a cube (`exists_cube_superset`); `|∂D| = 0` gives `|D̄| = |D|`
(`volume_closure_eq_of_frontier`); lattice points `latticePt d a k = a • zE k` (`latticePt_eq_smul_zE`) and
injectivity of `k ↦ a • zE k` for `a ≠ 0` (`smul_zE_injective`); the folding of an even function is even
(`foldSum_neg_of_even`, `foldE_neg_of_even`).
-/

namespace GaussianLean

open MeasureTheory GaussianLean.Taper GaussianLean.Poisson

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma exists_cube_superset {D : Set E} (hD : Bornology.IsBounded D) :
    ∃ a0 : Fin d → ℝ, ∃ L : ℝ, 0 < L ∧ D ⊆ cube a0 L := by
  obtain ⟨R, hR⟩ := hD.subset_closedBall 0
  refine ⟨fun _ => -(|R| + 1), 2 * (|R| + 1), by positivity, fun x hx i => ?_⟩
  have hn : ‖x‖ ≤ R := by simpa using hR hx
  have hi : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  have := le_abs_self R
  rw [abs_le] at hi
  constructor <;> linarith [hi.1, hi.2]

lemma volume_closure_eq_of_frontier {D : Set E} (hf : volume (frontier D) = 0) :
    volume (closure D) = volume D := by
  refine le_antisymm ?_ (measure_mono subset_closure)
  calc volume (closure D) = volume (D ∪ frontier D) := by rw [closure_eq_self_union_frontier]
    _ ≤ volume D + volume (frontier D) := measure_union_le _ _
    _ = volume D := by rw [hf, add_zero]

lemma latticePt_eq_smul_zE (a : ℝ) (k : Fin d → ℤ) : latticePt d a k = a • zE k := by
  ext i; simp [latticePt, zE, zvec]

lemma smul_zE_injective {a : ℝ} (ha : a ≠ 0) : Function.Injective fun k : Fin d → ℤ => a • zE k := by
  intro k k' hk
  have h1 : zE k = zE k' := smul_right_injective _ ha hk
  funext i
  have h2 := congrArg (fun x : E => x i) h1
  simpa [zE, zvec] using h2

/-- The folding of an even function is even. -/
lemma foldSum_neg_of_even {h : ℝ} {g : (Fin d → ℝ) → ℝ} (hg : ∀ η, g (-η) = g η) (ω : Fin d → ℝ) :
    foldSum h g (-ω) = foldSum h g ω := by
  unfold foldSum
  rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  congr 1; funext k
  have hk : intVec (-k) = -intVec k := by funext i; simp [intVec]
  rw [← hg]; congr 1
  simp only [Equiv.neg_apply, hk, smul_neg]; abel

lemma foldE_neg_of_even {h : ℝ} {g : (Fin d → ℝ) → ℝ} (hg : ∀ η, g (-η) = g η) (ω : E) :
    foldE h g (-ω) = foldE h g ω := by
  unfold foldE; rw [WithLp.ofLp_neg]; exact foldSum_neg_of_even hg _

end GaussianLean
