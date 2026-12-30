import MLEJets.Bridge.CorRemlPartial_53n
import MLEJets.Bridge.NlBetaRemlWitness_53r

/-!
# `cor:reml` summary (clause F for the general family of `thm:part2`(c), nuisance fixed at `η₀`)

`MLEJets.Bridge.R53r.cor_reml_partial_53r` = `R53n.cor_reml_partial_53n` ∧ the clause-F results for a
general `NlBetaFamily` (REML and profile, unknown smoothness with measurement error, nuisance fixed at the truth).

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge.R53r

open MLEJets.NlBeta MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge MLEJets.Bridge.MaternNlBetaR53r

/-- **`cor:reml`**: `R53n.cor_reml_partial_53n` together with clause F of `cor:reml` for the GENERAL
family of `thm:part2`(c) (`NlBetaFamily` under the package `NlBetaAss_52m` = `ass:nlbeta` + `ass:F`), nuisance fixed
at the truth `η₀`, REML and profile maximisers over the paper's raw `Θ × {η₀} × S`, every `ξ`, regressors `X` of
full rank and contrasts `Ac` spanning `ker Xᵀ`, `Lₙ = log N_n`, locations in a bounded set, quasi-uniform designs
(fill distance `O(Kₙ^{-1/d})` on a set with nonempty interior, LPR degree `m` of `prop:nlorders`), any `d ≥ 1`:

1. **`nlbeta_reml_c_paper_53r`** (`(τ,β)` jets, under `NlBetaAss_52m` + `QuNearF3w` (`ass:F`(iii) at every point of
   `Θ'`) + the design, i.e. exactly the hypotheses of the ML theorem `nlbeta_c_paper_53h`): for every REML or profile
   maximiser, `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(y − Xξ) + o_P(1)` under `P_ξ`, and, with a measurable `ϑ`-component, the limit
   law `N(0, Γ⁻¹)` along every subsequence with `Γ_{φ(k)}(η₀) → Γ`. **No named input.**
   **`nlbeta_prof_c_paper_53r`**: the profile case written out.
2. **`nlbeta_reml_c_paper_J_53r`** (general jets): the same with `ass:infoeps` (`NlBetaInfoEps_52u`) as input,
   exactly as the ML theorem `nlbeta_c_paper_J_53h`.
3. Tools: **`NlBetaAss_52m.contrFar_53r`** (the far-region data of the contrasts: 53h block data through
   `R53f.contr_far_of_P2blocks_53f`, eigenvalue bracket from the noise floor and `f ≤ C(1+|ω|)^{-2β₋}`),
   **`nlbeta_c_eta0_G_ev_52u_reml_53r`** (the base layer: (d3), `TailHSBody`, (K), `lem:remlfin`, `Dpr`
   admissibility and the law of the contrasts derived from the full-data hypotheses of `nlbeta_c_eta0_G_ev_52u`),
   **`L2Rep.tailHSBody_contr_base_L4_53r`** (`TailHSBody` of contrasts at `H₁ = {η₀}`, unbounded envelopes).
   The ML chain `nlbeta_c_eta0_G_ev_52u → … → nlbeta_c_paper_53h` is replayed layer by layer with the conclusion
   `RemlConcl_53r` (`*_reml_53r`, generated; proofs verbatim).
4. Satisfiability: **`nlbeta_reml_c_paper_witness_53r`** (conclusion for the Matérn `(τ,β)` instance `fam2W`,
   `d ≥ 4`, cube design, every regressor/contrast pair) and **`nlbeta_reml_c_paper_witness_triv_53r`** (with the
   regressor data `trivRegressors_53r`: no hypothesis left).

**What of `cor:reml` clause F remains** (for the class of `thm:part2`(c)):
(i) **Nuisance maximised over `H`, or fixed at `η* ≠ η₀`, for the general family.** Not done, and not derivable
from `NlBetaAss_52m` as stated: the ML version itself is missing (53h, section 4): the far region over `Θ × H` needs
a log-score bound in `η` at every `ϑ ∈ Θ'` (the package bounds the `η`-score only at `ϑ₀`, `nuis`), i.e. one extra
package field `|∇_η ℓ(ϑ,η,ω)| ≤ C(1+log(1+|ω|))` on `Θ' × H'`. Given the ML ingredients over `H` (far region,
full-data pointwise nuisance remainder at `η`) and contiguity at `η*`, the contrast nuisance remainder follows by the
generic 53n route (`contrNuisPt_L4_53n`, `contrNuisRem_of_prob_equi_53n`), the rest by the present chain with
`H₁ ≠ {η₀}` in `far_U_c_d3`.
(ii) **General jets**: `ass:infoeps` remains an input of `nlbeta_reml_c_paper_J_53r`, exactly as for ML (53d's
envelope gap for power coordinates, e.g. the range in `d ≥ 4`).
(iii) Lean devices, as in the ML theorem: the envelope constant `C_* ≥ C_{*,0}` and `κ > κ₀` of the representation
(quantified, not in the paper); the design atoms `Ds.nlbeta`, `Ds.fill ∨ Ds.locregBeta` (trivially true for
`trivDesign`).
For the affine-link Matérn example the joint-`H` and `η*` statements with `d ≤ 3` are in `cor_reml_partial_53n`;
the general-family theorem of this round has no restriction on `d`. -/
theorem cor_reml_partial_53r :
    (type_of% @R53n.cor_reml_partial_53n) ∧
      (type_of% @nlbeta_reml_c_paper_53r) ∧ (type_of% @nlbeta_prof_c_paper_53r) ∧
      (type_of% @nlbeta_reml_c_paper_J_53r) ∧
      (type_of% @NlBetaAss_52m.contrFar_53r) ∧ (type_of% @NlBetaAss_52m.c2_53r) ∧
      (type_of% @nlbeta_c_eta0_G_ev_52u_reml_53r) ∧ (type_of% @nlbeta_c_paper_53h_reml_53r) ∧
      (type_of% @nlbeta_c_paper_J_53h_reml_53r) ∧
      (type_of% @L2Rep.tailHSBody_contr_base_L4_53r) ∧
      (type_of% @trivRegressors_53r) ∧ (type_of% @nlbeta_reml_c_paper_witness_53r) ∧
      (type_of% @nlbeta_reml_c_paper_witness_triv_53r) :=
  ⟨@R53n.cor_reml_partial_53n, @nlbeta_reml_c_paper_53r, @nlbeta_prof_c_paper_53r, @nlbeta_reml_c_paper_J_53r,
    @NlBetaAss_52m.contrFar_53r, @NlBetaAss_52m.c2_53r, @nlbeta_c_eta0_G_ev_52u_reml_53r,
    @nlbeta_c_paper_53h_reml_53r, @nlbeta_c_paper_J_53h_reml_53r, @L2Rep.tailHSBody_contr_base_L4_53r,
    @trivRegressors_53r, @nlbeta_reml_c_paper_witness_53r, @nlbeta_reml_c_paper_witness_triv_53r⟩

end MLEJets.Bridge.R53r
