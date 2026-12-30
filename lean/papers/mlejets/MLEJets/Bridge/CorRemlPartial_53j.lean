import MLEJets.Bridge.CorRemlPartial53f
import MLEJets.Bridge.RemlAffKContrRem_53j
import MLEJets.Bridge.RemlAffKPaperS_53j

/-!
# `cor:reml` summary (clause F, affine-link Matérn model, nuisance over `H` or fixed at `η*`)

`MLEJets.Bridge.R53j.cor_reml_partial_53j` = `cor_reml_partial_53f` ∧ the clause-F results.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge.R53j

open MLEJets.NlBetaW MLEJets.NlBeta MLEJets.Bridge MLEJets.MeanE GaussianLean GaussianLean.Skeleton
open GaussianLean.Skeleton.LK

/-- **Non-vacuity of the named input at `H = {η₀}`**: for the contrast data of the model, `CovNuisMatPt` holds on
`{η₀}`; hence `affK_reml_jointH_pt_53j` with `H = {η₀}` and `affK_reml_star_pt_53j` with `η* = η₀` have no named
input. -/
theorem affK_covNuisMatPt_eta0_53j {d r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η)
    (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r) (s : ℝ) (L : ℕ → ℝ)
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n).transpose.mulVecLin)
    (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    CovNuisMatPt (contrCov Dm.C Dm.A Dm.A_inj) {η0} := by
  subst hDm
  exact covNuisMatPt_singleton_53j _

/-- **`cor:reml`**: `cor_reml_partial_53f` together with the clause-F statements (unknown smoothness with
measurement error) of this round for the affine-link Matérn model `MLEJets.NlBetaW.affModelK` (`d ≤ 3`,
prop:nlorders designs, the paper's raw `Θ × S`, regressors of full rank, contrasts spanning `ker Xᵀ`, REML and
profile maximisers, every `ξ`; the envelope constant `s` of the model only required to be large):

1. **Nuisance maximised jointly over a compact convex `H ∋ η₀`** (`a` `C¹` on an open `O ⊇ H`):
   **`affK_reml_jointH_pt_53j`** (expansion) and **`affK_reml_law_jointH_pt_53j`** (limit law `N(0,Γ⁻¹)`). Derived
   in this round: admissibility of the profile term `Dpr` on near × `H` (**`affK_dadm_H_53j`**, through an
   `η`-dependent `L²` representation `affDrH_53j`/`affD2rH_53j`), and the two equicontinuity parts of the contrast
   nuisance remainder over `H`: the contrast chaos field (**`affK_contr_chaosEqui_53j`**) and the contrast `𝒦`
   (**`affK_contr_KEqui_53j`**). **Only named input: `CovNuisMatPt` of the contrasts on `H`**, the deterministic
   pointwise statement "for every `u` and `η ∈ H`, `tr(Dᴬₙ(u,η)²) → 0` and `Kᴬₙ(u,η) → 0`" (mixed second differences
   of the contrast chaos matrix and of the contrast Kullback–Leibler term). `affK_reml_jointH_rem_53j`,
   `affK_reml_law_jointH_rem_53j`: the same with `ContrNuisRem` over `H` as the named input.
2. **Nuisance fixed at `η* ∈ H`**: **`affK_reml_star_pt_53j`**, **`affK_reml_law_star_pt_53j`**; derived in addition:
   the contiguity of `P_{ϑ₀,η*}` to `P₀` (**`affK_contig_eta_53j`**). **Only named input: `CovNuisMatPt` of the
   contrasts on `{η*}`**. `affK_reml_star_53j`, `affK_reml_law_star_53j`: with `ContrNuisRem` on `{η*}` named.
   `affK_reml_jointH_pt_paper_s_53j`, `affK_reml_law_jointH_pt_paper_s_53j`, `affK_reml_star_pt_paper_s_53j`,
   `affK_reml_law_star_pt_paper_s_53j`: items 1–2 with the envelope constant `s` (a Lean device) only required to be
   large (`∃ s₀, ∀ s ≥ s₀`).
3. Non-vacuity: `affK_covNuisMatPt_eta0_53j` (the named input holds on `{η₀}`, so items 1–2 are unconditional for
   `H = {η₀}`, `η* = η₀`).
4. Tools: `affK_contrNuisRem_of_pt_53j`, `contr_hs2_Ef_sub_le_53j`, `contr_bracket_53j`, `contrNuisRem_mono_53j`,
   `affRepH_ept_53j`, `affEnv_le_53j`.

**What of `cor:reml` clause F remains.** (i) This model, `d ≤ 3`, nuisance over `H` or at `η* ≠ η₀`: the pointwise
matrix remainder `CovNuisMatPt` of the contrasts (for the full data it is known only in probability, through LAN at
`η`, `affModelK_nuisRem_pt_52c`; a matrix proof needs, at fixed `(u,η)`, `‖E(u,η₀)‖ → 0`, `‖E(u,η) − E(0,η)‖ → 0`,
`‖E(u,η) − E(u,η₀) − E(0,η)‖_HS → 0` and the band/tail trace-norm split of the `𝒦` part, which then compress to the
contrasts by `hs2_nuisDm'_coiso_le`, `abs_klPart_mixed_coiso_le`). (ii) `d ≥ 4` (the contrast `TailHSBody` and the
equicontinuity bounds use the 52j bounds, `d ≤ 3`). (iii) The general family of thm:part2(c) (`NlBetaFamily`, "models
that include the Matérn family in every dimension"): no REML/profile statement; the paper's clause F is claimed for
that class, so this instance alone does not complete the row. -/
theorem cor_reml_partial_53j :
    (type_of% @R53f.cor_reml_partial_53f) ∧
      (type_of% @affK_reml_jointH_pt_53j) ∧ (type_of% @affK_reml_law_jointH_pt_53j) ∧
      (type_of% @affK_reml_star_pt_53j) ∧ (type_of% @affK_reml_law_star_pt_53j) ∧
      (type_of% @affK_reml_jointH_rem_53j) ∧ (type_of% @affK_reml_law_jointH_rem_53j) ∧
      (type_of% @affK_reml_star_53j) ∧ (type_of% @affK_reml_law_star_53j) ∧
      (type_of% @affK_dadm_H_53j) ∧ (type_of% @affK_contig_eta_53j) ∧
      (type_of% @affK_contr_chaosEqui_53j) ∧ (type_of% @affK_contr_KEqui_53j) ∧
      (type_of% @affK_contrNuisRem_of_pt_53j) ∧ (type_of% @affK_covNuisMatPt_eta0_53j) ∧
      (type_of% @covNuisMatPt_singleton_53j) ∧ (type_of% @contr_hs2_Ef_sub_le_53j) ∧
      (type_of% @contr_bracket_53j) ∧ (type_of% @contrNuisRem_mono_53j) ∧
      (type_of% @affK_reml_jointH_pt_paper_s_53j) ∧ (type_of% @affK_reml_law_jointH_pt_paper_s_53j) ∧
      (type_of% @affK_reml_star_pt_paper_s_53j) ∧ (type_of% @affK_reml_law_star_pt_paper_s_53j) :=
  ⟨@R53f.cor_reml_partial_53f, @affK_reml_jointH_pt_53j, @affK_reml_law_jointH_pt_53j, @affK_reml_star_pt_53j,
    @affK_reml_law_star_pt_53j, @affK_reml_jointH_rem_53j, @affK_reml_law_jointH_rem_53j, @affK_reml_star_53j,
    @affK_reml_law_star_53j, @affK_dadm_H_53j, @affK_contig_eta_53j, @affK_contr_chaosEqui_53j,
    @affK_contr_KEqui_53j, @affK_contrNuisRem_of_pt_53j, @affK_covNuisMatPt_eta0_53j, @covNuisMatPt_singleton_53j,
    @contr_hs2_Ef_sub_le_53j, @contr_bracket_53j, @contrNuisRem_mono_53j, @affK_reml_jointH_pt_paper_s_53j,
    @affK_reml_law_jointH_pt_paper_s_53j, @affK_reml_star_pt_paper_s_53j, @affK_reml_law_star_pt_paper_s_53j⟩

end MLEJets.Bridge.R53j
