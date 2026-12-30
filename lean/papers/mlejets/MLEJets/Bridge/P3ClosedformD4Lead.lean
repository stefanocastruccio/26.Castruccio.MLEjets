import MLEJets.Bridge.P3ClosedformD4Gram
import MLEJets.GridTaper.CompanionMaternJ1Lead

/-!
# `cor:closedform`(a), `d = 4`, with the leading log term proved

`closedform_a_d4_gram` fed with `MaternParams.gram_lead_J1_d4` (`Dg_N = m β² D_{N,11}` of the companion
`gridModel_matern_J1` design, `C₁/(2 log 2) = L⁴/(16π²)`): no `hvar`/`hlead` hypothesis left; the two
parameter records are linked by `h` and `β = p`.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean Microergodic

namespace MLEJets.Bridge.MaternRange

theorem closedform_a_d4_matern (Q : RangeParams 4) (P : MaternGrid.MaternParams 4)
    (hQh : ∀ n, Q.h n = P.h n) (hpw : Q.pw = P.pw)
    {V c m L κ eff K₀ cD : ℝ} {χ : Freq 4 → ℝ} (hV : 0 < V) (hc0 : 0 < c) (hc1 : c < 1)
    (hh0 : Tendsto Q.h atTop (𝓝 0)) (heff : 0 < eff) (hm : 0 < m) (hL : 0 < L)
    (hκ : κ = L ^ 4 / (V * eff))
    (M : GridModelPaper (P.compDesign1 L K₀ cD χ) P.fC P.μJ1 MaternGrid.MaternParams.eJ1 P.pw
      MaternGrid.MaternParams.γJ1 4) :
    Tendsto (fun n => (Q.model.withJNorm (V / (2 * π) ^ 4)).Δ n 1 ^ 2 *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 / (m * κ / (m * P.pw ^ 2 *
        gramDiag ((P.compDesign1 L K₀ cD χ).K n) ((P.compDesign1 L K₀ cD χ).a n) 1))) atTop (𝓝 eff) := by
  have H := P.gram_lead_J1_d4 (m := m) M
  rw [← hpw] at H ⊢
  refine Q.closedform_a_d4_gram hV hc0 hc1 hh0 heff hm hL hκ ?_
  simpa only [hQh] using H

end MLEJets.Bridge.MaternRange
