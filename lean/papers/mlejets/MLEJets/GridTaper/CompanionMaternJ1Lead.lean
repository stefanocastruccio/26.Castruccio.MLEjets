import MLEJets.GridTaper.CompanionMaternJ1
import MLEJets.GridTaper.CompanionBoundarySharpGram
import MLEJets.GridTaper.ShellPolarD4

/-!
# Leading log constant of the Gram diagonal, Matérn `J = 1`, `d = 4`

For `gridModel_matern_J1` (`e ≡ 1`, `γ₁ = 2 = d/2`), the constant `C₁/(2 log 2)` of
`GridModelPaper.gramDiag_div_log_tendsto` is `(L/2π)⁴ · 2π² log 2/(2 log 2) = L⁴/(16π²)`
(polar identity `Microergodic.shell_integral_d4`). Hence `m β² D_{N,11}/log(1/h) → m L⁴β²/(16π²)`.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric

namespace MLEJets.Bridge.MaternGrid

namespace MaternParams

variable (P : MaternParams 4)

theorem gramDiag_J1_div_log_d4 {L K₀ c : ℝ} {χ : Freq 4 → ℝ}
    (M : GridModelPaper (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1 4) :
    Tendsto (fun N => gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 1 /
      Real.log (1 / P.h N)) atTop (𝓝 (L ^ 4 / (16 * π ^ 2))) := by
  have hj : γJ1 (1 : Fin 2) = ((4 : ℕ) : ℝ) / 2 := by simp [γJ1]; norm_num
  have h := M.gramDiag_div_log_tendsto 1 hj
  have he : ∀ y : Freq 4, eDir eJ1 (1 : Fin 2) y = 1 := fun y => by simp [eDir, eJ1]
  simp only [he] at h
  rw [shell_integral_d4] at h
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hp : π ≠ 0 := pi_ne_zero
  have hc : (L / (2 * π)) ^ 4 * (2 * π ^ 2 * Real.log 2) / (2 * Real.log 2) = L ^ 4 / (16 * π ^ 2) := by
    field_simp; ring
  change Tendsto (fun N => gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 1 /
    Real.log (1 / P.h N)) atTop (𝓝 ((L / (2 * π)) ^ 4 * (2 * π ^ 2 * Real.log 2) / (2 * Real.log 2))) at h
  rw [hc] at h
  exact h

/-- **`hlead` for `closedform_a_d4_gram`**: with `Dg_N = m β² D_{N,11}`, `Dg_N/log(1/h) → m L⁴β²/(16π²)`. -/
theorem gram_lead_J1_d4 {L K₀ c m : ℝ} {χ : Freq 4 → ℝ}
    (M : GridModelPaper (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1 4) :
    Tendsto (fun N => m * P.pw ^ 2 * gramDiag ((P.compDesign1 L K₀ c χ).K N)
      ((P.compDesign1 L K₀ c χ).a N) 1 / Real.log (1 / P.h N)) atTop
      (𝓝 (m * L ^ 4 * P.pw ^ 2 / (16 * π ^ 2))) := by
  have := (P.gramDiag_J1_div_log_d4 M).const_mul (m * P.pw ^ 2)
  rw [show m * P.pw ^ 2 * (L ^ 4 / (16 * π ^ 2)) = m * L ^ 4 * P.pw ^ 2 / (16 * π ^ 2) by ring] at this
  exact this.congr fun N => (mul_div_assoc _ _ _).symm

end MaternParams

end MLEJets.Bridge.MaternGrid
