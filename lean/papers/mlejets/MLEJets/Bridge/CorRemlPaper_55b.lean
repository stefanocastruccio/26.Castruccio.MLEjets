import MLEJets.Bridge.CorRemlPartial_53r
import MLEJets.Bridge.CorRemlPartial52b
import MLEJets.Bridge.CorRemlGridXi51t
import MLEJets.Bridge.PropReml_53x
import MLEJets.Bridge.SemiparRowBundle_53p
import MLEJets.Bridge.NlBetaRemlHWitness_55b

/-!
# `cor:reml`, every clause in one bundle

Paper: `supp/remlbvm.tex` l.16–22 (`cor:reml`), l.32–36 (`prop:reml`); `supp/part1.tex` l.687–694 (`prop:qureml`).

* `nlbeta_reml_jointH_of_design_55b`: how the derivation of `ass:infoeps` for general jets
  (`NlBetaInfoEpsFromDesign_53p`) plugs into `nlbeta_reml_jointH_paper_55b`.
* **`cor_reml_paper_55b`**: the bundle; its docstring has the clause → declaration map and the list of what is missing.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta.NlBetaFamily

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.MeanE MLEJets.Bridge.R53r MLEJets.Bridge.R55b
open MLEJets.Bridge.P1ScoreFamily (QuasiUnifK2)
open scoped Matrix

variable {d q r : ℕ}

/-- **`cor:reml` clause F for general jets, with `ass:infoeps` replaced by its derivation from the design**
(`NlBetaInfoEpsFromDesign_53p`, `prop:nlbeta`(a) for power-coordinate jets, the only hypothesis that is not an assumption
of the paper): `nlbeta_reml_jointH_paper_55b` without `hIE`. -/
theorem nlbeta_reml_jointH_of_design_55b (hD3 : NlBetaInfoEpsFromDesign_53p) (P : NlBetaFamily q r d)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
    {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hd : 1 ≤ d) (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSpos : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K xd)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.remlCov_55b L K xd σ0sq hσ) X hX Ac hspan hk
    ∀ H₁ : Set (P2Vec r), (H₁ = H ∨ ∃ ηs ∈ H, H₁ = {ηs}) →
      RemlStmt_53r Dm (P.remlU_55b L K xd σ0sq Θ S) H₁ ∧
      RemlLinStmt_55b Dm (P.natΔ L K xd σ0sq) σ0sq (P.remlU_55b L K xd σ0sq Θ S) H₁ := by
  obtain ⟨m, hmd, hβm, hm⟩ := exists_lprDeg_55b hd P.dim_lt
  obtain ⟨hxD, D₂, hD₂, Ch, hfill⟩ := id hQ
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤
      max Ch 1 * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))) := by
    filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hK1 y hy
    obtain ⟨i, hi⟩ := hn y hy
    have : max (K n : ℝ) 1 = K n := max_eq_left (by exact_mod_cast hK1)
    rw [this]
    exact ⟨i, hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  exact P.nlbeta_reml_jointH_paper_55b L K xd σ0sq hσ hd h hF3 hSc hSpos hS hLn hK hD hQ
    (infoEps_of_design_53p hD3 P L K xd D2ℓ σ0sq hσ h.base hF3 hLn hK (P2Atoms.triv (q + 1) r K) hd hD hxD hD₂ m hmd
      hβm hm (lt_of_lt_of_le one_pos (le_max_right _ _)) hfill') X hX Ac hspan hk

end MLEJets.NlBeta.NlBetaFamily

namespace MLEJets.Bridge

open MLEJets.NlBeta MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge.R55b

/-- **`cor:reml`, all clauses** (`supp/remlbvm.tex` l.16–22). Data `Mξ + Y` (+ noise), `M` of full rank `r₀`;
REML (likelihood of the contrasts annihilating `M`) and profile likelihood; every `ξ`; the expansion
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)` and the limit `N(0,Γ⁻¹)` along every subsequence with `Γₙ → Γ`.

**Clause → declaration**

* **A. Known smoothness, no noise** (`thm:main1`(b), `ass:ident`), nuisance at `η*` or over `H`:
  `cor_reml_paper_F2` (expansion), `cor_reml_law_paper_51t` (law).
* **B. Known smoothness, measurement error** (`thm:part2`(b), `ass:identeps` as `KL(P_ϑ ‖ P₀)`, linear `σ_ε²`, any compact
  `S`), nuisance at `η*` or over `H`: `noisy_reml_lin_paper_53x` (expansion and law); non-vacuity `maternNoisy_reml_53x`.
* **C. Unknown smoothness, grids**: nuisance held at `η*` under `thm:globalmle`'s own conditions:
  `centNuis_globalmle_reml_xi_51aa`, `centNuis_globalmle_prof_xi_51aa`; over any closed `H₁ ⊆ H` under `thm:jointbeta`'s:
  `centNuis_jointbeta_reml_box_paper_xi_51t`, `centNuis_jointbeta_prof_box_paper_xi_51t` (expansion and law).
* **D. Unknown smoothness, quasi-uniform designs** (`thm:main1`(c), `prop:qureml`), any closed `H₁ ⊆ H`:
  `prop_qureml_paper_51y` (expansion), `prop_qureml_law_paper_51aa` (law).
* **E. Unknown smoothness, measurement error** (`thm:part2`(c), `prop:qureml` with `prop:nlbeta`(c)), general family,
  `H₁ = H` or `H₁ = {η*}`, expansion and law, logarithmic and linear `σ_ε²`:
  - `(τ,β)` jets, no input beyond the paper's assumptions: **`nlbeta_reml_jointH_TB_paper_55b`**,
    **`nlbeta_prof_jointH_TB_paper_55b`**;
  - general jets, `ass:infoeps` (`NlBetaInfoEps_52u`) as a hypothesis: **`nlbeta_reml_jointH_paper_55b`**,
    **`nlbeta_prof_jointH_paper_55b`**; `nlbeta_reml_jointH_of_design_55b` takes its derivation from the design
    (`NlBetaInfoEpsFromDesign_53p`) instead;
  - any nonempty closed `H₁ ⊆ H`: `nlbeta_reml_core_55b`; the parameter set in the paper's coordinates:
    `mem_remlU_iff_55b`; tools: `contrFarH_55b`, `covKEqui_contr_55b`, `covChaosEqui_contr_55b`;
  - non-vacuity, genuine nuisance, intercept regressor, no hypothesis left (`d ≥ 4`): `famWP_reml_intercept_55b`,
    `fam2WP_reml_intercept_TB_55b`; contrasts exist for every full-rank regressor matrix: `exists_contrasts_55b`;
  - the affine-link Matérn model in `d ≤ 3` with the range as nuisance:
    `affK_reml_jointH_paper_s_53n`, `affK_reml_law_jointH_paper_s_53n`, `affK_reml_star_paper_s_53n`,
    `affK_reml_law_star_paper_s_53n`. The package `NlBetaAssH2_53o` has not been verified for this model, so in `d ≤ 3` it is
    these four statements, not the general theorem, that are shown to apply to Matérn.

**What is missing for the full row** (all in E)

1. **`ass:infoeps` for general jets** (`prop:nlbeta`(a) with coordinates other than `τ, β`): a hypothesis of the general-jet
   theorems. It is derived for `(τ,β)` jets only.
2. **Designs satisfying only `ass:nlregular`** (`prop:nlbeta` allows them besides those of `prop:nlorders`; e.g. random
   designs): not covered, neither here nor by the ML theorem `nlbeta_c_jointH_paper_54b`. Covered are the
   `prop:nlorders` designs (`QuasiUnifK2`: bounded, fill distance `O(Kₙ^{-1/d})` on a set with nonempty interior).

**Conventions**: maximisers are exact with probability tending to one (`MaxSel`); a limit law needs a measurable
`ϑ`-component; `rank M = r₀` is required at every `n` (hence `Kₙ ≥ r₀`; drop the first terms of the sequence otherwise). -/
theorem cor_reml_paper_55b :
    -- A
    ((type_of% @cor_reml_paper_F2) ∧ (type_of% @cor_reml_law_paper_51t)) ∧
    -- B
    ((type_of% @noisy_reml_lin_paper_53x) ∧ (type_of% @maternNoisy_reml_53x)) ∧
    -- C
    ((type_of% @centNuis_globalmle_reml_xi_51aa) ∧ (type_of% @centNuis_globalmle_prof_xi_51aa) ∧
      (type_of% @centNuis_jointbeta_reml_box_paper_xi_51t) ∧ (type_of% @centNuis_jointbeta_prof_box_paper_xi_51t)) ∧
    -- D
    ((type_of% @prop_qureml_paper_51y) ∧ (type_of% @prop_qureml_law_paper_51aa)) ∧
    -- E
    ((type_of% @nlbeta_reml_jointH_TB_paper_55b) ∧ (type_of% @nlbeta_prof_jointH_TB_paper_55b) ∧
      (type_of% @nlbeta_reml_jointH_paper_55b) ∧ (type_of% @nlbeta_prof_jointH_paper_55b) ∧
      (type_of% @nlbeta_reml_jointH_of_design_55b) ∧ (type_of% @nlbeta_reml_core_55b) ∧
      (type_of% @mem_remlU_iff_55b)) ∧
    -- E, non-vacuity
    ((type_of% @famWP_reml_intercept_55b) ∧ (type_of% @fam2WP_reml_intercept_TB_55b) ∧
      (type_of% @exists_contrasts_55b)) ∧
    -- E, the affine-link Matérn model in `d ≤ 3`
    ((type_of% @MLEJets.NlBetaW.affK_reml_jointH_paper_s_53n) ∧
      (type_of% @MLEJets.NlBetaW.affK_reml_law_jointH_paper_s_53n) ∧
      (type_of% @MLEJets.NlBetaW.affK_reml_star_paper_s_53n) ∧
      (type_of% @MLEJets.NlBetaW.affK_reml_law_star_paper_s_53n)) :=
  ⟨⟨@cor_reml_paper_F2, @cor_reml_law_paper_51t⟩, ⟨@noisy_reml_lin_paper_53x, @maternNoisy_reml_53x⟩,
    ⟨@centNuis_globalmle_reml_xi_51aa, @centNuis_globalmle_prof_xi_51aa, @centNuis_jointbeta_reml_box_paper_xi_51t,
      @centNuis_jointbeta_prof_box_paper_xi_51t⟩,
    ⟨@prop_qureml_paper_51y, @prop_qureml_law_paper_51aa⟩,
    ⟨@nlbeta_reml_jointH_TB_paper_55b, @nlbeta_prof_jointH_TB_paper_55b, @nlbeta_reml_jointH_paper_55b,
      @nlbeta_prof_jointH_paper_55b, @nlbeta_reml_jointH_of_design_55b, @nlbeta_reml_core_55b, @mem_remlU_iff_55b⟩,
    ⟨@famWP_reml_intercept_55b, @fam2WP_reml_intercept_TB_55b, @exists_contrasts_55b⟩,
    ⟨@MLEJets.NlBetaW.affK_reml_jointH_paper_s_53n, @MLEJets.NlBetaW.affK_reml_law_jointH_paper_s_53n,
      @MLEJets.NlBetaW.affK_reml_star_paper_s_53n, @MLEJets.NlBetaW.affK_reml_law_star_paper_s_53n⟩⟩

end MLEJets.Bridge
