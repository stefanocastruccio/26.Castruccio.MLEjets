import Mathlib

/-!
# Number of points of a bounded grid design

`card_le_of_grid_abs_le`: an injective design `m : Fin n → ℤ^d` whose grid points `h m_i` have all coordinates
bounded by `R` has `n ≤ (2R/h + 3)^d`; for `h ≤ 1`, `n ≤ (2R + 3)^d h^{-d}` (`card_le_of_grid_abs_le'`).
-/

namespace GaussianLean

theorem card_le_of_grid_abs_le {d n : ℕ} {h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R) (m : Fin n → Fin d → ℤ)
    (hm : Function.Injective m) (hb : ∀ i j, |h * (m i j : ℝ)| ≤ R) : (n : ℝ) ≤ (2 * (R / h) + 3) ^ d := by
  classical
  set T : ℤ := ⌈R / h⌉
  have h1 : n ≤ (Fintype.piFinset fun _ : Fin d => Finset.Icc (-T) T).card := by
    have := Finset.card_le_card_of_injOn m (s := Finset.univ)
      (t := Fintype.piFinset fun _ : Fin d => Finset.Icc (-T) T) (fun i _ => ?_) hm.injOn
    · simpa using this
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have hij : |(m i j : ℝ)| ≤ R / h := by
      have := hb i j
      rw [abs_mul, abs_of_pos hh] at this
      rw [le_div_iff₀ hh]; linarith
    have hc := Int.le_ceil (R / h)
    have h2 : (m i j : ℝ) ≤ T := (le_abs_self _).trans (hij.trans hc)
    have h3 : -(T : ℝ) ≤ m i j := by linarith [neg_abs_le (m i j : ℝ)]
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h2⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc] at h1
  have hc : (0 : ℤ) ≤ T := Int.ceil_nonneg (div_nonneg hR hh.le)
  have e2 : T + 1 - -T = 2 * T + 1 := by ring
  have hnn : (0 : ℤ) ≤ 2 * T + 1 := by omega
  have e : (((T + 1 - -T).toNat : ℕ) : ℝ) = 2 * (T : ℝ) + 1 := by
    rw [e2, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]; push_cast; ring
  have hlt := Int.ceil_lt_add_one (R / h)
  have hc' : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hc
  calc (n : ℝ) ≤ (((T + 1 - -T).toNat ^ d : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (2 * (T : ℝ) + 1) ^ d := by push_cast; rw [e]
    _ ≤ (2 * (R / h) + 3) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d

/-- For `0 < h ≤ 1`: `n ≤ (2R + 3)^d / h^d`. -/
theorem card_le_of_grid_abs_le' {d n : ℕ} {h R : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hR : 0 ≤ R)
    (m : Fin n → Fin d → ℤ) (hm : Function.Injective m) (hb : ∀ i j, |h * (m i j : ℝ)| ≤ R) :
    (n : ℝ) ≤ (2 * R + 3) ^ d / h ^ d := by
  refine (card_le_of_grid_abs_le hh hR m hm hb).trans ?_
  rw [← div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  rw [le_div_iff₀ hh, add_mul, mul_assoc, div_mul_cancel₀ _ hh.ne']
  nlinarith
