import MLEJets.W.NlBetaAffUpEv

/-!
# `thm:part2`(c) with the far-region `β`-range widened to any `β₀ − B₁ > d/2`

Paper: `supp/part2.tex`, `thm:part2`(c) (any compact `β`-range `[β₋, β₊]` with `β₋ > d/2`).

`MLEJets.NlBetaW.affFamilyK_nlbeta_c_box_up''_asym` (`W/NlBetaAffUpEv.lean`) is the port of
`MLEJets.NlBeta.affFamilyK_nlbeta_c_box_up''_asym` to the two-parameter link `WPar.data` (identity on
`[β₀ − h, ∞)`, floor `β_m < β₀ − h`), with `hBβ : B₁ ≤ (β₀ − β_m)/2` replaced by `hBβ : B₁ ≤ Wq.h`.
**`wpar_exists`**: for any `0 < B₁` with `d < 2(β₀ − B₁)` there are a floor `β_m` (`d < 2β_m < 2β₀`) and link
parameters `Wq` with `Wq.h = B₁`, so that theorem applies to any `B₁ < β₀ − d/2` (the paper's `β₋ > d/2`).
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.NlBeta

/-- **Admissible link parameters for any `B₁ < β₀ − d/2`**. -/
theorem wpar_exists {d β0 B1 : ℝ} (hB1 : 0 < B1) (h : d < 2 * (β0 - B1)) :
    ∃ βm : ℝ, d < 2 * βm ∧ βm < β0 ∧ ∃ Wq : WPar βm β0, Wq.h = B1 :=
  ⟨(d / 2 + (β0 - B1)) / 2, by linarith, by linarith, WPar.ofB1 d β0 B1 hB1 h, rfl⟩

end MLEJets.NlBeta
