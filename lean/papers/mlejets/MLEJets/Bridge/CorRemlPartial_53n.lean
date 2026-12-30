import MLEJets.Bridge.CorRemlPartial_53j
import MLEJets.Bridge.RemlAffKJointPt_53n
import MLEJets.Bridge.RemlAffKPaperS_53n
import MLEJets.Bridge.CovNuisMatOfProb_53n

/-!
# `cor:reml` summary (clause F, affine-link Matérn model, `d ≤ 3`, nuisance over `H` or fixed at `η*`)

`MLEJets.Bridge.R53n.cor_reml_partial_53n` = `cor_reml_partial_53j` ∧ the clause-F results, which
remove the last named input (`CovNuisMatPt` of the contrasts) of the 53j joint/`η*` statements.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge.R53n

open MLEJets.NlBetaW MLEJets.NlBeta MLEJets.Bridge MLEJets.MeanE GaussianLean GaussianLean.Skeleton
open GaussianLean.Skeleton.LK

/-- **Non-vacuity of the nuisance hypotheses with a nontrivial `H`** (the other hypotheses are those of the 53f/53j
theorems, checked there): for `a(η) = 1 + ‖η‖²` (positive, `C¹` on `O = univ` with derivative `2⟨η,·⟩`) and any two
points `η₀, η₁`, the ball `H = B̄(η₀, ‖η₁ − η₀‖)` is compact, convex, contains `η₀` and `η* = η₁`; so the joint
theorems apply to a nondegenerate nuisance set and the `η*` theorems to `η* ≠ η₀`. -/
theorem nonvac_H_53n {r : ℕ} (η0 η1 : P2Vec r) :
    (∀ η : P2Vec r, 0 < 1 + ‖η‖ ^ 2) ∧ IsCompact (Metric.closedBall η0 (dist η1 η0)) ∧
      Convex ℝ (Metric.closedBall η0 (dist η1 η0)) ∧ η0 ∈ Metric.closedBall η0 (dist η1 η0) ∧
      η1 ∈ Metric.closedBall η0 (dist η1 η0) ∧ IsOpen (Set.univ : Set (P2Vec r)) ∧
      ∃ Da : P2Vec r → P2Vec r →L[ℝ] ℝ, (∀ η ∈ (Set.univ : Set (P2Vec r)),
        HasFDerivAt (fun η : P2Vec r => 1 + ‖η‖ ^ 2) (Da η) η) ∧ ContinuousOn Da Set.univ := by
  refine ⟨fun η => by positivity, isCompact_closedBall _ _, convex_closedBall _ _,
    Metric.mem_closedBall_self dist_nonneg, Metric.mem_closedBall.2 le_rfl, isOpen_univ,
    fun η => (2 : ℕ) • innerSL ℝ η, fun η _ => ?_, ?_⟩
  · exact (hasStrictFDerivAt_norm_sq η).hasFDerivAt.const_add 1
  · exact ((innerSL ℝ).continuous.const_smul (2 : ℕ)).continuousOn

/-- **`cor:reml`**: `cor_reml_partial_53j` together with the clause-F statements (REML and profile,
unknown smoothness with measurement error) of this round for the affine-link Matérn model
`MLEJets.NlBetaW.affModelK` (`d ≤ 3`, prop:nlorders designs, the paper's raw `Θ × S`, regressors of full rank,
contrasts spanning `ker Xᵀ`, REML and profile maximisers, every `ξ`):

1. **Nuisance maximised jointly over a compact convex `H ∋ η₀`** (`a` `C¹` on an open `O ⊇ H`):
   **`affK_reml_jointH_53n`** (expansion `û = Γₙ⁻¹Zₙ + o_P(1)`) and **`affK_reml_law_jointH_53n`** (limit law
   `N(0,Γ⁻¹)` along subsequences with `Γₙ → Γ`). **No named input.**
2. **Nuisance fixed at `η* ∈ H`**: **`affK_reml_star_53n`**, **`affK_reml_law_star_53n`**. **No named input.**
   `affK_reml_jointH_paper_s_53n`, `affK_reml_law_jointH_paper_s_53n`, `affK_reml_star_paper_s_53n`,
   `affK_reml_law_star_paper_s_53n`: the same with the envelope constant `s` (a Lean device) only required to be
   large.
3. What closes the 53j gap: **`affK_covNuisMatPt_H_53n`** (the 53j named input `CovNuisMatPt` of the contrasts on
   `H`: for every `u` and `η ∈ H`, `tr(Dᴬₙ(u,η)²) → 0` and `Kᴬₙ(u,η) → 0`), obtained from its probability form
   **`affK_contrNuisPt_H_53n`** / **`affK_covNuisProbPt_H_53n`** (the contrast nuisance remainder `Rᴬₙ(u,η) → 0` in
   probability) by **`covNuisMatPt_of_prob_53n`** (Paley–Zygmund `pz_53n` with the hypercontractivity of the second
   chaos, `AsymptoticStats.chaos_moment_le`; the two forms are equivalent, `covNuisMatPt_iff_prob_53n`); and
   **`affK_contrNuisRem_H_53n`** (`ContrNuisRem` of the contrasts on every closed `H₁ ⊆ H`).  Generic tools: `contrNuisPt_gen_53n`,
   `contrNuisPt_L4_53n` (any `MeanData` with an `L²` representation satisfying the `Dpr` hypotheses),
   `contrNuisRem_of_prob_equi_53n`.

**What of `cor:reml` clause F remains.**
(i) **`d ≥ 4`** for this model: the contrast `TailHSBody` over `H`, the two equicontinuity parts
(`affK_contr_chaosEqui_53j`, `affK_contr_KEqui_53j`) and the full-data pointwise remainder (`affModelK_nuisRem_pt_52c`)
all rest on the 52c/52j `d ≤ 3` Hilbert–Schmidt bounds (`∫(1+|ω|)^{-7/2}… < ∞`, the Matérn nuisance bound with
`2γ' > d`).
(ii) **The general family of thm:part2(c)** (`NlBetaFamily`, "models that include the Matérn family in every
dimension"): there is no REML/profile statement. The ML result for that class, with the nuisance fixed at `η₀`, is now
`nlbeta_c_paper_53h` for `(τ,β)` jets. A REML/profile version needs, for the
contrasts of `P.noisyCov`: (a) the contrast far bound (cor:far(c) transferred by
`R53f.contr_far_of_P2blocks_53f` from the 53h block data `NlBetaAss_52m.blocksEv_53h` and the eigenvalue bracket of
the far region, as in `affK_contr_far_fix0_53f`); (b) the contrast `TailHSBody` (`SigTailData_53f.contr_53f` from the
full-data Step-2 data of `_53h`'s near part); (c) admissibility of `Dpr` (`MeanData.dAdm_Dpr_ev_L4` on the family's
`L²` representation with (F1), (E), (F2)); (d) the law (`law_of_expand_51t` with `NuisCondEigen` at `η₀`); with the
nuisance fixed at `η₀` nothing else is needed (`contrNuisRem_singleton`). Over `H` or at `η* ≠ η₀` it additionally
needs the joint-`H` ML ingredients for the general family that 53h lists as missing (an `η`-score bound on `Θ' × H'`,
the far region over `Θ × H`), contiguity at `η*`, and then the present generic route (`contrNuisPt_L4_53n`,
`contrNuisRem_of_prob_equi_53n`) applies verbatim given the full-data pointwise remainder at `η`.
Nothing else remains for this model with `d ≤ 3`: the 53j named input itself, `CovNuisMatPt` of the contrasts on
`H`, is proved as well (`affK_covNuisMatPt_H_53n`, by `covNuisMatPt_iff_prob_53n`). -/
theorem cor_reml_partial_53n :
    (type_of% @R53j.cor_reml_partial_53j) ∧
      (type_of% @affK_reml_jointH_53n) ∧ (type_of% @affK_reml_law_jointH_53n) ∧
      (type_of% @affK_reml_star_53n) ∧ (type_of% @affK_reml_law_star_53n) ∧
      (type_of% @affK_reml_jointH_paper_s_53n) ∧ (type_of% @affK_reml_law_jointH_paper_s_53n) ∧
      (type_of% @affK_reml_star_paper_s_53n) ∧ (type_of% @affK_reml_law_star_paper_s_53n) ∧
      (type_of% @affK_contrNuisPt_H_53n) ∧ (type_of% @affK_covNuisProbPt_H_53n) ∧
      (type_of% @affK_contrNuisRem_H_53n) ∧
      (type_of% @contrNuisPt_gen_53n) ∧ (type_of% @contrNuisPt_L4_53n) ∧
      (type_of% @contrNuisRem_of_prob_equi_53n) ∧ (type_of% @covNuisProbPt_of_mat_53n) ∧
      (type_of% @contr_nuisRem_eq_53n) ∧ (type_of% @remlLogLik_eq_53n) ∧ (type_of% @LA_eq_53n) ∧
      (type_of% @glsT_abs_tendsto_53n) ∧ (type_of% @prob_glsT_sub_ge_le_53n) ∧ (type_of% @glsT_sub_le_53n) ∧ (type_of% @nonvac_H_53n) ∧
      (type_of% @affK_covNuisMatPt_H_53n) ∧ (type_of% @covNuisMatPt_of_prob_53n) ∧
      (type_of% @covNuisMatPt_iff_prob_53n) ∧ (type_of% @pz_53n) :=
  ⟨@R53j.cor_reml_partial_53j, @affK_reml_jointH_53n, @affK_reml_law_jointH_53n, @affK_reml_star_53n,
    @affK_reml_law_star_53n, @affK_reml_jointH_paper_s_53n, @affK_reml_law_jointH_paper_s_53n,
    @affK_reml_star_paper_s_53n, @affK_reml_law_star_paper_s_53n, @affK_contrNuisPt_H_53n,
    @affK_covNuisProbPt_H_53n, @affK_contrNuisRem_H_53n, @contrNuisPt_gen_53n, @contrNuisPt_L4_53n,
    @contrNuisRem_of_prob_equi_53n, @covNuisProbPt_of_mat_53n, @contr_nuisRem_eq_53n, @remlLogLik_eq_53n,
    @LA_eq_53n, @glsT_abs_tendsto_53n, @prob_glsT_sub_ge_le_53n, @glsT_sub_le_53n, @nonvac_H_53n,
    @affK_covNuisMatPt_H_53n, @covNuisMatPt_of_prob_53n, @covNuisMatPt_iff_prob_53n, @pz_53n⟩

end MLEJets.Bridge.R53n
