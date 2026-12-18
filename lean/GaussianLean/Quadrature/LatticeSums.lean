import Mathlib
import GaussianLean.Lattice.PSeries

/-!
# Power sums over bounded sets of lattice points

* `lattice_sum_rpow_le`: `∑_{k ∈ S} |k|^r ≤ (L/π + 1)^d N^{r+d}` for any finite set `S` of points of
  `Λ = (2π/L)ℤ^d` with `|k| ≤ N`, `N ≥ 1`, `r ≥ 0` (Euclidean norm);
* `lattice_hsum`: the same along a filter, `∑_{S_i} |k|^r ≤ C N_i^{r+d}` eventually.

Split from the MLE-jets file `MLEJets.QuadCoupArith` (December 2026), where it bounds the frequency sums of the
quadrature estimator.
-/

namespace GaussianLean

open Real Filter Topology Finset

/-- **Lattice bound** `∑_{k ∈ 𝒦_N} |k|^r ≤ C N^{r+d}`: for a finite set `S` of integer vectors whose lattice points
`k = (2π/L) z` have Euclidean norm at most `N ≥ 1`, and `r ≥ 0`, `∑_{z ∈ S} |k|^r ≤ (L/π + 1)^d N^{r+d}`. -/
theorem lattice_sum_rpow_le {d : ℕ} {L N r : ℝ} (hL : 0 < L) (hN : 1 ≤ N) (hr : 0 ≤ r)
    (S : Finset (Fin d → ℤ)) (hS : ∀ z ∈ S, ‖latticePt d (2 * π / L) z‖ ≤ N) :
    ∑ z ∈ S, ‖latticePt d (2 * π / L) z‖ ^ r ≤ (L / π + 1) ^ d * N ^ (r + d) := by
  have hπ := Real.pi_pos
  have hN0 : 0 < N := by linarith
  set m := ⌊L * N / (2 * π)⌋₊ with hm
  have hsub : S ⊆ box d m := by
    intro z hz
    show z ∈ Fintype.piFinset _
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 := abs_apply_le_norm (latticePt d (2 * π / L) z) i
    rw [latticePt_apply, abs_mul, abs_of_pos (by positivity)] at h1
    have h2 : |(z i : ℝ)| ≤ L * N / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : 2 * π / L * |(z i : ℝ)| ≤ N := h1.trans (hS z hz)
      have h4 : |(z i : ℝ)| * (2 * π) = (2 * π / L * |(z i : ℝ)|) * L := by field_simp
      rw [h4]; nlinarith
    have hn : (z i).natAbs ≤ m := Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact h2)
    omega
  have hcard : (S.card : ℝ) ≤ ((L / π + 1) * N) ^ d := by
    have h1 : S.card ≤ (box d m).card := Finset.card_le_card hsub
    rw [card_box] at h1
    have h1' : (S.card : ℝ) ≤ (2 * (m : ℝ) + 1) ^ d := by exact_mod_cast h1
    refine h1'.trans (pow_le_pow_left₀ (by positivity) ?_ d)
    have hm' : (m : ℝ) ≤ L * N / (2 * π) := Nat.floor_le (by positivity)
    have : 2 * (L * N / (2 * π)) = L / π * N := by field_simp
    nlinarith
  calc ∑ z ∈ S, ‖latticePt d (2 * π / L) z‖ ^ r ≤ ∑ _z ∈ S, N ^ r :=
        Finset.sum_le_sum fun z hz => rpow_le_rpow (norm_nonneg _) (hS z hz) hr
    _ = S.card * N ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((L / π + 1) * N) ^ d * N ^ r := by gcongr
    _ = (L / π + 1) ^ d * N ^ (r + d) := by
        rw [mul_pow, rpow_add hN0, rpow_natCast]; ring

/-- The lattice bound in the form used by `quadcoup_conditions_iid`/`_strat`: for frequency sets `𝒦_N ⊆ Λ ∩ {|k| ≤ N}`
with `N ≥ 1` eventually, every `r ≥ 0` has a constant `C` with `∑_{𝒦_N} |k|^r ≤ C N^{r+d}`. -/
theorem lattice_hsum {ι : Type*} {l : Filter ι} {d : ℕ} {L : ℝ} (hL : 0 < L) {N : ι → ℝ}
    (hN : ∀ᶠ i in l, 1 ≤ N i) (S : ι → Finset (Fin d → ℤ))
    (hS : ∀ i, ∀ z ∈ S i, ‖latticePt d (2 * π / L) z‖ ≤ N i) :
    ∀ r : ℝ, 0 ≤ r → ∃ C, ∀ᶠ i in l,
      ∑ z ∈ S i, ‖latticePt d (2 * π / L) z‖ ^ r ≤ C * N i ^ (r + d) :=
  fun r hr => ⟨(L / π + 1) ^ d, hN.mono fun i hi => lattice_sum_rpow_le hL hi hr (S i) (hS i)⟩

end GaussianLean
