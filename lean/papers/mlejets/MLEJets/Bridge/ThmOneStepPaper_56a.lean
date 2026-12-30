import MLEJets.Bridge.OneStepKnown_56a

/-!
# `thm:onestep` (`supp/part3.tex`): both smoothness settings

* smoothness known: `P3FoldModelABH.onestep_known_56a`; smoothness unknown: `onestep_unknown_56a`.
* pilot `O_P(1)` under `P₀`: `BddP (tLaw_56a S n 0 η₀) ‖ũ‖`;
* `ϑ̂` with the paper's fallbacks: `tOneStep_56a`, guard `Θ'`, resp. `U` and `ℓ_h` defined; either `Î`: the hypothesis on `W`;
* `Δ_h⁻¹(ϑ̂-ϑ₀) = Γ⁻¹Z_h(η) + o_P(1)` under `P_{ϑ₀,η}`: first conclusion; `⇒ N(0,Γ⁻¹)`: second conclusion at `u = 0`;
* regular and efficient at every `(ϑ₀,η)`: second conclusion at every `u` (the limit `N(0,Γ⁻¹)` under every local
  alternative; that it is the convolution and minimax bound at `(ϑ₀,η)` is `cor:adaptive`(a)).
-/

namespace MLEJets.Bridge

/-- **`thm:onestep`**: the known-smoothness and the unknown-smoothness statements (see the file header). -/
theorem thm_onestep_paper_56a :
    (type_of% @P3FoldModelABH.onestep_known_56a) ∧ (type_of% @onestep_unknown_56a) :=
  ⟨@P3FoldModelABH.onestep_known_56a, @onestep_unknown_56a⟩

end MLEJets.Bridge
