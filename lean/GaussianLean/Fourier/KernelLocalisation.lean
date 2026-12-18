import Mathlib

/-!
# Localisation of a reproducing kernel from a near-extremal test function

Abstract Hilbert-space step behind `eq:sl-loc` (MLE-jets supplement, `supp/part2.tex`, proof of `prop:secondlimit`,
Step 2). If a unit test vector `û` nearly attains the Christoffel function at `ω` (`|û(ω)|²/Π(ω,ω) ≥ 1 - ε`), then the
normalised kernel `k̂ = Π(·,ω)/Π(ω,ω)^{1/2}` (phase with `⟨û,k̂⟩ ≥ 0`) is `√(2ε)`-close to `û`, so every contraction
(e.g. restriction to `{δ(·,ω) > t}`) of `k̂` is controlled by that of `û`.

* `norm_sub_sq_le_of_re_inner`: `‖k - u‖² ≤ 2ε` for unit `u, k` with `0 ≤ re⟨u,k⟩` and `(re⟨u,k⟩)² ≥ 1 - ε`.
* `norm_apply_sq_le_of_near`: for a linear contraction `Q`, `‖Qk‖² ≤ 2‖k - u‖² + 2‖Qu‖²`.
* `kernel_tail_le`: the combination, `Π·‖Qk̂‖² ≤ Π(4ε + 2‖Qû‖²)`.
* `ratio_lower_of_two_sided`: `(c - a)/(c + a) ≥ 1 - 2a/c` (the ratio of the lower and upper Christoffel bounds).
-/

noncomputable section
set_option autoImplicit false

namespace GaussianLean.KernelLocalisation

open RCLike
open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Two unit vectors whose inner product has real part `r ≥ 0` with `r² ≥ 1 - ε` are at squared distance `≤ 2ε`. -/
theorem norm_sub_sq_le_of_re_inner {u k : H} {ε : ℝ} (hu : ‖u‖ = 1) (hk : ‖k‖ = 1)
    (hnn : 0 ≤ re ⟪u, k⟫_𝕜) (hnear : 1 - ε ≤ (re ⟪u, k⟫_𝕜) ^ 2) : ‖k - u‖ ^ 2 ≤ 2 * ε := by
  have hle : re ⟪u, k⟫_𝕜 ≤ 1 := by simpa [hu, hk] using re_inner_le_norm (𝕜 := 𝕜) u k
  have hsq : (re ⟪u, k⟫_𝕜) ^ 2 ≤ re ⟪u, k⟫_𝕜 := by nlinarith
  rw [norm_sub_sq (𝕜 := 𝕜), hu, hk, inner_re_symm (𝕜 := 𝕜) k u]
  nlinarith

/-- For a linear contraction `Q`: `‖Qk‖² ≤ 2‖k - u‖² + 2‖Qu‖²`. -/
theorem norm_apply_sq_le_of_near (Q : H →L[𝕜] H) (hQ : ‖Q‖ ≤ 1) (u k : H) :
    ‖Q k‖ ^ 2 ≤ 2 * ‖k - u‖ ^ 2 + 2 * ‖Q u‖ ^ 2 := by
  have h1 : ‖Q (k - u)‖ ≤ ‖k - u‖ :=
    (Q.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hQ (norm_nonneg (k - u)))
  have h2 : ‖Q k‖ ≤ ‖Q (k - u)‖ + ‖Q u‖ := by
    rw [show Q k = Q (k - u) + Q u by simp]; exact norm_add_le _ _
  have h3 : 0 ≤ ‖Q (k - u)‖ := norm_nonneg _
  nlinarith [norm_nonneg (Q k), norm_nonneg (Q u), sq_nonneg (‖Q (k - u)‖ - ‖Q u‖)]

/-- **Localisation of the kernel** (abstract `eq:sl-loc`): with `P = Π(ω,ω) ≥ 0`, unit `û`, `k̂` with
`0 ≤ re⟨û,k̂⟩` and `(re⟨û,k̂⟩)² ≥ 1 - ε`, and a linear contraction `Q`, `P‖Qk̂‖² ≤ P(4ε + 2‖Qû‖²)`. -/
theorem kernel_tail_le {u k : H} {ε P : ℝ} (hP : 0 ≤ P) (hu : ‖u‖ = 1) (hk : ‖k‖ = 1)
    (hnn : 0 ≤ re ⟪u, k⟫_𝕜) (hnear : 1 - ε ≤ (re ⟪u, k⟫_𝕜) ^ 2) (Q : H →L[𝕜] H) (hQ : ‖Q‖ ≤ 1) :
    P * ‖Q k‖ ^ 2 ≤ P * (4 * ε + 2 * ‖Q u‖ ^ 2) := by
  have h1 := norm_sub_sq_le_of_re_inner hu hk hnn hnear
  have h2 := norm_apply_sq_le_of_near Q hQ u k
  exact mul_le_mul_of_nonneg_left (by linarith) hP

/-- `(c - a)/(c + a) ≥ 1 - 2a/c` for `c > 0`, `a ≥ 0`: a two-sided Christoffel bound `|Π - c| ≤ a` with a test
function attaining `≥ c - a` gives `⟨û,k̂⟩² ≥ 1 - 2a/c`. -/
theorem ratio_lower_of_two_sided {a c : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    1 - 2 * a / c ≤ (c - a) / (c + a) := by
  have h : 1 - 2 * a / c = (c - 2 * a) / c := by field_simp
  rw [h, div_le_div_iff₀ hc (by linarith)]
  nlinarith

end GaussianLean.KernelLocalisation
