import MLEJets.Bridge.NlBetaInfoEpsPaper_55a
import MLEJets.Bridge.SemiparRowBundle_55c
import MLEJets.Bridge.CorRemlPaper_55b

/-!
# `ass:infoeps` from the design, discharged

`nlBetaInfoEpsFromDesign_55h` proves the named hypothesis `NlBetaInfoEpsFromDesign_53p` (`prop:nlbeta`(a), general jets,
`prop:nlorders` designs). It is the only named premise of `semipar_paper_55c` (general-jet clauses of branch (iv),
argument `hD3`), so those clauses hold with `hD3 := nlBetaInfoEpsFromDesign_55h`; `cor:reml` is restated without it.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MLEJets.NlBeta Filter Topology
open MLEJets.Bridge.P1ScoreFamily (QuasiUnifK2)

/-- **`ass:infoeps` from the design** for every jet of `ass:nlbeta`. -/
theorem nlBetaInfoEpsFromDesign_55h : NlBetaInfoEpsFromDesign_53p := by
  intro d q r P L K xd D2ℓ σ0sq hσ Θ Θ' H H' βlo βhi γ γ' c C h CG hF hL hK A hd D hD hxD D₂ hD₂ m hm hβ hcl Ch hCh hfill
  refine P.nlbeta_infoEps_paper_55a L K xd σ0sq h hF hσ hd hL hD ⟨hxD, D₂, hD₂, Ch, ?_⟩ A hK
  filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hK1 y hy
  obtain ⟨i, hi⟩ := hn y hy
  have : max (K n : ℝ) 1 = K n := max_eq_left (by exact_mod_cast hK1)
  rw [this] at hi
  exact ⟨i, hi⟩

/-- **`cor:reml`, unknown smoothness with noise, general jets, no named hypothesis**. -/
theorem nlbeta_reml_jointH_general_55h {d q r : ℕ} :
    type_of% (@NlBetaFamily.nlbeta_reml_jointH_of_design_55b d q r @nlBetaInfoEpsFromDesign_55h) :=
  @NlBetaFamily.nlbeta_reml_jointH_of_design_55b d q r @nlBetaInfoEpsFromDesign_55h

end MLEJets.Bridge
