import Mathlib

/-!
# The exponent window of the gridded ratio pilot (paper: Theorem `thm:grid`(b))

The ratio pilot satisfies the pilot condition whenever `d/(8β) < η < min(1/2, 1 - d/(4 min(γ₁, 2)))`.
The paper states that for Matérn (`γ₁ = 2`, `β = ν + d/2`) such an `η` exists for every `ν > 0` when `d ≤ 6`.
We prove this, and show it is sharp: for `d = 7` the window is nonempty iff `ν > 7/2`.
-/

namespace Microergodic

/-- The window of admissible exponents `η` is nonempty. -/
def PilotWindow (d β γ₁ : ℝ) : Prop :=
  ∃ η : ℝ, d / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * min γ₁ 2))

theorem pilotWindow_iff (d β γ₁ : ℝ) :
    PilotWindow d β γ₁ ↔ d / (8 * β) < min (1 / 2) (1 - d / (4 * min γ₁ 2)) := by
  constructor
  · rintro ⟨η, h1, h2⟩; exact h1.trans h2
  · intro h; exact ⟨(d / (8 * β) + min (1 / 2) (1 - d / (4 * min γ₁ 2))) / 2, by linarith, by linarith⟩

/-- Matérn, `1 ≤ d ≤ 6`: the window is nonempty for every `ν > 0`. -/
theorem matern_pilotWindow (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 6) {ν : ℝ} (hν : 0 < ν) :
    PilotWindow d (ν + d / 2) 2 := by
  rw [pilotWindow_iff]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hd6 : (d:ℝ) ≤ 6 := by exact_mod_cast hd
  have hmin : min (2:ℝ) 2 = 2 := min_self 2
  rw [hmin]
  have hβ : 0 < ν + d / 2 := by positivity
  -- d/(8β) < 1/4 since β > d/2
  have hlt : (d:ℝ) / (8 * (ν + d / 2)) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  apply lt_min
  · linarith
  · have : (1:ℝ) / 4 ≤ 1 - d / (4 * 2) := by
      rw [show (4:ℝ) * 2 = 8 by norm_num]
      have : (d:ℝ) / 8 ≤ 6 / 8 := by apply div_le_div_of_nonneg_right hd6; norm_num
      linarith
    linarith

/-- Matérn, `d = 7`: the window is nonempty iff `ν > 7/2` (so the paper's `d ≤ 6` is the right range
for "every ν"). -/
theorem matern_pilotWindow_d7 {ν : ℝ} (hν : 0 < ν) :
    PilotWindow 7 (ν + 7 / 2) 2 ↔ 7 / 2 < ν := by
  rw [pilotWindow_iff, min_self]
  have hm : min ((1:ℝ) / 2) (1 - 7 / (4 * 2)) = 1 / 8 := by norm_num
  rw [hm]
  have hβ : 0 < ν + 7 / 2 := by linarith
  rw [div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

end Microergodic
