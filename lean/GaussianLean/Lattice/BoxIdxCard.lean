import GaussianLean.Lattice.BoxCells

/-!
# Cardinality of the lattice box `boxIdx`

`card_boxIdx_le`: `#{m ∈ ℤ^d : |am_i| ≤ T, |am| ≥ ρ} ≤ (2T/a + 3)^d` (`a > 0`, `T ≥ 0`).
-/

namespace GaussianLean

open scoped Classical

theorem card_boxIdx_le {d : ℕ} {a ρ T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) :
    ((boxIdx d a ρ T).card : ℝ) ≤ (2 * (T / a) + 3) ^ d := by
  have h1 : (boxIdx d a ρ T).card ≤
      (Fintype.piFinset fun _ : Fin d => Finset.Icc (-⌈T / a⌉) ⌈T / a⌉).card := by
    unfold boxIdx; convert Finset.card_filter_le _ _
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc] at h1
  have hc : (0 : ℤ) ≤ ⌈T / a⌉ := Int.ceil_nonneg (div_nonneg hT ha.le)
  have e2 : ⌈T / a⌉ + 1 - -⌈T / a⌉ = 2 * ⌈T / a⌉ + 1 := by ring
  have hnn : (0 : ℤ) ≤ 2 * ⌈T / a⌉ + 1 := by omega
  have e : (((⌈T / a⌉ + 1 - -⌈T / a⌉).toNat : ℕ) : ℝ) = 2 * (⌈T / a⌉ : ℝ) + 1 := by
    rw [e2, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]; push_cast; ring
  have hlt := Int.ceil_lt_add_one (T / a)
  have hc' : (0 : ℝ) ≤ (⌈T / a⌉ : ℝ) := by exact_mod_cast hc
  calc ((boxIdx d a ρ T).card : ℝ) ≤ (((⌈T / a⌉ + 1 - -⌈T / a⌉).toNat ^ d : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (2 * (⌈T / a⌉ : ℝ) + 1) ^ d := by push_cast; rw [e]
    _ ≤ (2 * (T / a) + 3) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d

end GaussianLean
