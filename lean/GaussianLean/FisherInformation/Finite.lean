import Mathlib
import GaussianLean.HilbertSchmidt.Operators
/-!
# Fisher information of path observations VII: finite-dimensional informations increase to `½‖𝒜‖²_HS`
(paper: `setting.tex`, Section `sec:fisher`: `𝓘_∞` is "the infinite-dimensional analogue of the Gaussian information
`½ tr(C⁻¹ĊC⁻¹Ċ)`"; the paper does not prove that `𝓘_∞` is a limit of finite-dimensional informations)

Let `𝒜` be a bounded operator on a real Hilbert space and `(u_i)` an orthonormal sequence (in the application:
whitened coordinates `u_i = 𝓒^{1/2}φ_i` of the path, e.g. Karhunen–Loève coordinates, which are i.i.d. `N(0,1)`
under `P_θ` and whose covariance matrix under `P_{θ+tΔ}` has derivative `Σ̇_ij = ⟪𝒜 u_i, u_j⟫` at `t = 0`).
The Gaussian information of the first `n` coordinates is `½ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` with `Σ = I`, i.e.
`finiteInfo 𝒜 u n = ½ ∑_{i,j<n} ⟪𝒜 u_i, u_j⟫²`. We prove:
* `finiteInfo_mono`: it is nondecreasing in `n`;
* `finiteInfo_le`: `finiteInfo 𝒜 u n ≤ ½ ‖𝒜‖²_HS` for every orthonormal sequence;
* `tendsto_finiteInfo`: if `(u_i)` is a Hilbert basis, `finiteInfo 𝒜 u n ↑ ½ ‖𝒜‖²_HS` (in `[0, ∞]`).
So `𝓘_∞ = ½‖𝒜‖²_HS` is the supremum (and the limit along any Hilbert basis) of the informations of finitely many
whitened coordinates.
-/

open Filter Topology Finset
open scoped ENNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace GaussianLean

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Gaussian information `½ tr(Σ̇²)` of the first `n` whitened coordinates, `Σ̇_ij = ⟪𝒜 u_i, u_j⟫`. -/
def finiteInfo (A : H →L[ℝ] H) (u : ℕ → H) (n : ℕ) : ℝ :=
  (1 / 2) * ∑ i ∈ range n, ∑ j ∈ range n, ⟪A (u i), u j⟫_ℝ ^ 2

lemma finiteInfo_nonneg (A : H →L[ℝ] H) (u : ℕ → H) (n : ℕ) : 0 ≤ finiteInfo A u n := by
  unfold finiteInfo; positivity

/-- The informations increase with the number of coordinates. -/
theorem finiteInfo_mono (A : H →L[ℝ] H) (u : ℕ → H) : Monotone (finiteInfo A u) := by
  intro m n hmn
  unfold finiteInfo
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ i ∈ range m, ∑ j ∈ range m, ⟪A (u i), u j⟫_ℝ ^ 2
      ≤ ∑ i ∈ range m, ∑ j ∈ range n, ⟪A (u i), u j⟫_ℝ ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (range_mono hmn) fun _ _ _ => sq_nonneg _
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, ⟪A (u i), u j⟫_ℝ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (range_mono hmn) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- `2 · finiteInfo` as a sum over the square `range n × range n` in `[0, ∞]`. -/
lemma ofReal_two_mul_finiteInfo (A : H →L[ℝ] H) (u : ℕ → H) (n : ℕ) :
    ENNReal.ofReal (2 * finiteInfo A u n) =
      ∑ p ∈ range n ×ˢ range n, ‖⟪u p.2, A (u p.1)⟫_ℝ‖ₑ ^ 2 := by
  unfold finiteInfo
  rw [show 2 * (1 / 2 * ∑ i ∈ range n, ∑ j ∈ range n, ⟪A (u i), u j⟫_ℝ ^ 2) =
      ∑ i ∈ range n, ∑ j ∈ range n, ⟪A (u i), u j⟫_ℝ ^ 2 by ring, sum_product,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _]
  refine sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- For an orthonormal sequence, `∑_{(i,j) ∈ s} ⟪u_j, 𝒜 u_i⟫² ≤ ‖𝒜‖²_HS` for every finite set `s` of pairs. -/
lemma sum_pairs_le_hsNormSq (A : H →L[ℝ] H) {u : ℕ → H} (hu : Orthonormal ℝ u) (n : ℕ) :
    ∑ p ∈ range n ×ˢ range n, ‖⟪u p.2, A (u p.1)⟫_ℝ‖ₑ ^ 2 ≤ hsNormSq A := by
  rw [sum_product]
  have h1 : ∀ i, ∑ j ∈ range n, ‖⟪u j, A (u i)⟫_ℝ‖ₑ ^ 2 ≤ ‖A (u i)‖ₑ ^ 2 := by
    intro i
    calc ∑ j ∈ range n, ‖⟪u j, A (u i)⟫_ℝ‖ₑ ^ 2 ≤ ∑' j, ‖⟪u j, A (u i)⟫_ℝ‖ₑ ^ 2 :=
          ENNReal.sum_le_tsum _
      _ ≤ ‖A (u i)‖ₑ ^ 2 := by simpa using tsum_enorm_inner_sq_le_of_orthonormal hu (A (u i))
  calc ∑ i ∈ range n, ∑ j ∈ range n, ‖⟪u j, A (u i)⟫_ℝ‖ₑ ^ 2 ≤ ∑ i ∈ range n, ‖A (u i)‖ₑ ^ 2 :=
        sum_le_sum fun i _ => h1 i
    _ ≤ ∑ i ∈ range n, ∑' j, ‖⟪u i, ContinuousLinearMap.adjoint A (stdHilbertBasis ℝ H j)⟫_ℝ‖ₑ ^ 2 := by
        refine sum_le_sum fun i _ => le_of_eq ?_
        rw [← (stdHilbertBasis ℝ H).tsum_eNorm_inner_sq (A (u i))]
        refine tsum_congr fun j => ?_
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    _ = ∑' j, ∑ i ∈ range n, ‖⟪u i, ContinuousLinearMap.adjoint A (stdHilbertBasis ℝ H j)⟫_ℝ‖ₑ ^ 2 :=
        (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ ≤ ∑' j, ‖ContinuousLinearMap.adjoint A (stdHilbertBasis ℝ H j)‖ₑ ^ 2 :=
        ENNReal.tsum_le_tsum fun j => (ENNReal.sum_le_tsum _).trans
          (by simpa using tsum_enorm_inner_sq_le_of_orthonormal hu _)
    _ = hsNormSq A := by
        rw [← hsNormSq_adjoint A, hsNormSq_eq (stdHilbertBasis ℝ H)]

/-- **The information of finitely many whitened coordinates is at most `½ ‖𝒜‖²_HS`.** -/
theorem finiteInfo_le (A : H →L[ℝ] H) {u : ℕ → H} (hu : Orthonormal ℝ u) (n : ℕ) :
    ENNReal.ofReal (finiteInfo A u n) ≤ 2⁻¹ * hsNormSq A := by
  have h := (ofReal_two_mul_finiteInfo A u n).symm ▸ sum_pairs_le_hsNormSq A hu n
  rw [ENNReal.ofReal_mul (by norm_num)] at h
  have h2 : (ENNReal.ofReal 2) = 2 := by simp
  rw [h2] at h
  calc ENNReal.ofReal (finiteInfo A u n) = 2⁻¹ * (2 * ENNReal.ofReal (finiteInfo A u n)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2⁻¹ * hsNormSq A := by gcongr

/-- **The informations of the first `n` coordinates of a Hilbert basis increase to `½ ‖𝒜‖²_HS`.** -/
theorem tendsto_finiteInfo (A : H →L[ℝ] H) (b : HilbertBasis ℕ ℝ H) :
    Tendsto (fun n => ENNReal.ofReal (finiteInfo A b n)) atTop (𝓝 (2⁻¹ * hsNormSq A)) := by
  -- `‖𝒜‖²_HS` as a sum over pairs
  have hHS : hsNormSq A = ∑' p : ℕ × ℕ, ‖⟪b p.2, A (b p.1)⟫_ℝ‖ₑ ^ 2 := by
    rw [hsNormSq_eq b, ENNReal.tsum_prod (f := fun i j => ‖⟪b j, A (b i)⟫_ℝ‖ₑ ^ 2)]
    refine tsum_congr fun i => ?_
    exact (b.tsum_eNorm_inner_sq (A (b i))).symm
  have hsum : HasSum (fun p : ℕ × ℕ => ‖⟪b p.2, A (b p.1)⟫_ℝ‖ₑ ^ 2) (hsNormSq A) := by
    rw [hHS]; exact ENNReal.summable.hasSum
  have hsq : Tendsto (fun n : ℕ => range n ×ˢ range n) atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro m n hmn
      exact product_subset_product (range_mono hmn) (range_mono hmn)
    · intro p
      refine ⟨max p.1 p.2 + 1, ?_⟩
      simp only [mem_product, mem_range]
      omega
  have h2 := ENNReal.Tendsto.const_mul (a := (2⁻¹ : ℝ≥0∞)) (hsum.comp hsq) (Or.inr (by simp))
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← ofReal_two_mul_finiteInfo, ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by simp,
    ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

end GaussianLean
