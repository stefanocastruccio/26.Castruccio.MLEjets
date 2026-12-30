import MLEJets.Bridge.BvmPrior_52h

/-!
# `thm:bvm` (Corollary, Bernstein–von Mises), every clause, from the paper's assumptions, unconditional

Paper: `supp/remlbvm.tex` l.23-28 (`thm:bvm`) with `prop:bvm` (l.49-56): prior `π(dϑ)π_H(dη)`, `π` a density on `Θ`
bounded, continuous and positive at `ϑ₀`, `π_H` any probability on `H` (a point mass if the nuisance is fixed); the
posterior of `u = Δₙ⁻¹(ϑ - ϑ₀)` is `‖·‖_TV`-close to `N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)` in probability, its mean is
`Γₙ⁻¹Zₙ + o_P(1)`, "no moment condition on the prior is needed"; the same for the restricted likelihood / flat prior on
`ξ`; with noise, `σ_ε²` gets a prior and is included in `u`.

`thm_bvm_paper_52h` replaces `thm_bvm_paper_52g`, fixing the three defects of the 52g review:

1. **Unconditional conclusions.** Every clause now concludes `BvMLik'` (`BvmProper_52h`): TV and posterior mean for
   every admissible prior, with **no** premise that the posterior be proper or have a first moment. These are proved
   in the model (`bvmLik'_of_bvmLik_ev`: bounded local set, bounded prior density, likelihood ratio continuous on a
   compact set; `nonoise_Sig_contOn_ev_52h`, `noisy_lin_contOn`).
2. **Paper-faithful noisy family.** The noisy clauses take `P : P1ScoreLocal' q (P2Vec r) d` with `P.ScoreC2`
   (`ass:ellip` + `ass:score`(a) on `U × H'`), compact convex `Θ ⊆ U` with `ϑ₀` interior, `R > 0` and
   `H ⊆ H' ∩ B(η₀,R)`, and apply the 52g theorems to the extension `(retΘ …).extend R hR` (`jointC2_extend`), as the
   no-noise clauses do. The extension equals `P` on `Θ × (H' ∩ B(η₀,R))` (`extend_ell_eq_52h`,
   `nonoise_extend_ell_eq_52h`, `nonoise_extend_F_eq_52h`).
3. **KL direction.** The noisy `ass:identeps` is stated in the paper's direction `KL(P_{ϑ,η₀} ‖ P₀)` (as the
   no-noise `ass:ident`, `kl₁ = klG`), on `Δₙ⁻¹(Θ × S - (ϑ₀,σ₀²))`; the bound on `KL(P₀ ‖ P_ϑ)` that the proofs use is
   derived (`klM_lower_of_klFwd_lin`, from the spectral comparability `noisy_klM_ge_klFwd`).

Clause map (paper clause → Lean):

1. No noise, known mean, nuisance prior a point mass at `η* ∈ H` or any probability on `H` → `thm_bvm_nonoise_paper_52h`;
   any closed nonempty `H₁ ⊆ H` → `thm_bvm_sub_paper_52h`.
2. No noise, unknown mean, restricted likelihood, every `ξ` → `thm_bvm_reml_paper_52h`.
3. No noise, unknown mean, flat prior on `ξ`, every `ξ` → `thm_bvm_flat_paper_52h`.
4. Measurement error, known mean, prior on `(ϑ, σ_ε²)` over `Θ × S`, `σ_ε²` in the local parameter (linear, as the
   paper), nuisance prior a point mass at `η₀` or carried by any `H₁ ⊆ H` → `noisy_bvm_lin_paper_52h`.
5. Measurement error, unknown mean, restricted likelihood and flat prior on `ξ`, every `ξ` →
   `noisy_reml_bvm_lin_paper_52h`.

Supporting statements in the bundle: the prior class (`bvmPrior_of_density`, `bvmPrior_of_density_ev`,
`bvmPrior_noNoise_52h`, `bvmPrior_noNoise_model_52h`, `bvmPrior_noisy_52h`: every prior of the paper is an
admissible `BvMPrior`), the link to the paper's family
(`nonoise_extend_ell_eq_52h`, `nonoise_extend_F_eq_52h`, `extend_ell_eq_52h`), the KL comparison
(`klM_lower_of_klFwd_lin`), `bvmLik_iff_bvmLik'` (the unconditional form only drops premises), and
`balls_noisyLinSet` (balls lie in the noisy local sets).

Not part of `thm:bvm`: unknown smoothness (a remark, `rb-rem:beta`); "credible sets are confidence sets" (prose).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open P1ScoreFamily in
/-- **`thm:bvm`**: every clause of the corollary, unconditional, from the paper's assumptions (see the
module docstring for the clause map). -/
theorem thm_bvm_paper_52h :
    -- 1-3. no noise: full likelihood (`{η*}` or `H`; any closed `H₁ ⊆ H`), restricted likelihood, flat prior on `ξ`
    (type_of% @thm_bvm_nonoise_paper_52h) ∧ (type_of% @thm_bvm_sub_paper_52h) ∧
    (type_of% @thm_bvm_reml_paper_52h) ∧ (type_of% @thm_bvm_flat_paper_52h) ∧
    -- 4-5. measurement error, paper's family (`P1ScoreLocal'`), paper's coordinates and KL direction
    (type_of% @noisy_bvm_lin_paper_52h) ∧ (type_of% @noisy_reml_bvm_lin_paper_52h) ∧
    -- the paper's priors are admissible
    (type_of% @bvmPrior_of_density) ∧ (type_of% @bvmPrior_of_density_ev) ∧ (type_of% @bvmPrior_noNoise_52h) ∧
    (type_of% @bvmPrior_noNoise_model_52h) ∧ (type_of% @bvmPrior_noisy_52h) ∧
    -- the extension is the paper's family on the relevant set
    (type_of% @nonoise_extend_ell_eq_52h) ∧ (type_of% @nonoise_extend_F_eq_52h) ∧ (type_of% @extend_ell_eq_52h) ∧
    -- the paper's KL direction gives the one used in the proofs; the unconditional form drops premises only
    (type_of% @klM_lower_of_klFwd_lin) ∧ (type_of% @bvmLik_iff_bvmLik') ∧
    -- balls lie in the noisy local sets
    (type_of% @balls_noisyLinSet) :=
  ⟨@thm_bvm_nonoise_paper_52h, @thm_bvm_sub_paper_52h, @thm_bvm_reml_paper_52h, @thm_bvm_flat_paper_52h,
    @noisy_bvm_lin_paper_52h, @noisy_reml_bvm_lin_paper_52h, @bvmPrior_of_density, @bvmPrior_of_density_ev,
    @bvmPrior_noNoise_52h, @bvmPrior_noNoise_model_52h, @bvmPrior_noisy_52h, @nonoise_extend_ell_eq_52h,
    @nonoise_extend_F_eq_52h, @extend_ell_eq_52h,
    @klM_lower_of_klFwd_lin, @bvmLik_iff_bvmLik', @balls_noisyLinSet⟩

end MLEJets.Bridge
