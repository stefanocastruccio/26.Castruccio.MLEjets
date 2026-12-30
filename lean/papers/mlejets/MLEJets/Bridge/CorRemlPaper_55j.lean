import MLEJets.Bridge.CorRemlPaper_55f
import MLEJets.Bridge.ThmPart2_55i
import MLEJets.Bridge.GridGlobalMleReml_55j

/-!
# `cor:reml`, the bundle after the review of 55f

* grids, nuisance held at `η*`: `thm:globalmle`'s own hypotheses (`GridGlobalMleReml_55j`; review defect B1);

* **`cor_reml_paper_55j`**.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.NlBeta
open MLEJets.NlBeta.NlBetaFamily MLEJets.MeanE MLEJets.Bridge.R53r MLEJets.Bridge.R55b MLEJets.Bridge.R55i
open MLEJets.Bridge.R55f MLEJets.Bridge.GlobalMLER55j
open scoped Matrix

variable {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **`cor:reml`, Matérn, `d ≤ 3`, smoothness unknown, noise**: the range a nuisance (held at any value or maximised over), every
truth, both design classes. -/
theorem matern_reml_d3_55j {θlo θhi ϑ : Fin 2 → ℝ} {αlo αhi : ℝ} (hd : 1 ≤ d) (hd3 : d ≤ 3) (hα : 0 < αlo)
    (h2 : (d : ℝ) < 2 * θlo 1) (hϑ : ∀ i, θlo i < ϑ i ∧ ϑ i < θhi i) {η0 : P2Vec 1} (hη : η0 ∈ HI_55i αlo αhi)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) {S : Set ℝ} (hSc : IsCompact S) (hSpos : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f (ϑ 1) (θhi 1) D K xd)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let P := famD3_55i (d := d) (ϑ := ϑ) hα h2 (hϑ 1).1 η0
    let L : ℕ → ℝ := fun n => Lsc P.β0 (K n)
    let Dm := meanDataOfSpan (P.remlCov_55b L K xd σ0sq hσ) X hX Ac hspan hk
    ∀ H₁ : Set (P2Vec 1), (H₁ = HI_55i αlo αhi ∨ ∃ ηs ∈ HI_55i αlo αhi, H₁ = {ηs}) →
      RemlStmt_53r Dm (P.remlU_55b L K xd σ0sq (Icc θlo θhi) S) H₁ ∧
      RemlLinStmt_55b Dm (P.natΔ L K xd σ0sq) σ0sq (P.remlU_55b L K xd σ0sq (Icc θlo θhi) S) H₁ := by
  intro P L
  obtain ⟨ε, hε, hQ'⟩ := design_widen_55i hQ
  obtain ⟨⟨c, C, hp⟩, CG, hF3⟩ := matern_pkg_d3_55i (d := d) hε hd hd3 hα h2 hϑ hη
  exact P.nlbeta_reml_jointH_paper_55f L K xd σ0sq hσ hd hp hF3 hSc hSpos hS (fun n => rfl) hK hD hQ' X hX Ac hspan hk

set_option maxHeartbeats 4000000 in
/-- **`cor:reml`, Matérn, `d ≥ 4`, smoothness unknown, noise**: the range a jet coordinate, every truth, both design
classes. -/
theorem matern_reml_d4_55j {θlo θhi ϑ : Fin 3 → ℝ} (hd4 : 4 ≤ d) (h1 : 0 < θlo 1)
    (h2 : (d : ℝ) < 2 * θlo 2) (hϑ : ∀ i, θlo i < ϑ i ∧ ϑ i < θhi i)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) {S : Set ℝ} (hSc : IsCompact S) (hSpos : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f (ϑ 2) (θhi 2) D K xd)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let P := famD4_55i (d := d) θlo ϑ h1 h2 fun i => (hϑ i).1
    let L : ℕ → ℝ := fun n => Lsc P.β0 (K n)
    let Dm := meanDataOfSpan (P.remlCov_55b L K xd σ0sq hσ) X hX Ac hspan hk
    ∀ H₁ : Set (P2Vec 0), (H₁ = {0} ∨ ∃ ηs ∈ ({0} : Set (P2Vec 0)), H₁ = {ηs}) →
      RemlStmt_53r Dm (P.remlU_55b L K xd σ0sq (Icc θlo θhi) S) H₁ ∧
      RemlLinStmt_55b Dm (P.natΔ L K xd σ0sq) σ0sq (P.remlU_55b L K xd σ0sq (Icc θlo θhi) S) H₁ := by
  intro P L
  obtain ⟨ε, hε, hQ'⟩ := design_widen_55i hQ
  obtain ⟨⟨c, C, hp⟩, CG, hF3⟩ := matern_pkg_d4_55i (d := d) hε hd4 h1 h2 hϑ
  exact P.nlbeta_reml_jointH_paper_55f L K xd σ0sq hσ (by omega) hp hF3 hSc hSpos hS (fun n => rfl) hK hD hQ' X hX Ac hspan hk

/-- **`cor:reml`, all clauses** (`supp/remlbvm.tex` l.16–22). Data `Mξ + Y` (+ noise), `M` of full rank `r₀`;
REML (likelihood of the contrasts annihilating `M`) and profile likelihood; every `ξ`; the expansion
`Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)` and the limit `N(0,Γ⁻¹)` along every subsequence with `Γₙ → Γ`.

**Clause → declaration**

* **A. Known smoothness, no noise** (`thm:main1`(b), `ass:ident`), nuisance at `η*` or over `H`:
  `cor_reml_paper_F2` (expansion), `cor_reml_law_paper_51t` (law).
* **B. Known smoothness, measurement error** (`thm:part2`(b), `ass:identeps` as `KL(P_ϑ ‖ P₀)`, linear `σ_ε²`, any compact
  `S`), nuisance at `η*` or over `H`: `noisy_reml_lin_paper_53x` (expansion and law); non-vacuity `maternNoisy_reml_53x`.
* **C. Unknown smoothness, grids**: nuisance held at `η*` under `thm:globalmle`'s own conditions:
  `centNuis_globalmle_reml_paper_55j`, `centNuis_globalmle_prof_paper_55j` (Assumption H only near `ϑ₀`, the limit of the
  information at `η*` derived); over any closed `H₁ ⊆ H` under `thm:jointbeta`'s:
  `centNuis_jointbeta_reml_box_paper_xi_51t`, `centNuis_jointbeta_prof_box_paper_xi_51t` (expansion and law).
* **D. Unknown smoothness, quasi-uniform designs** (`thm:main1`(c), `prop:qureml`), any closed `H₁ ⊆ H`:
  `prop_qureml_paper_51y` (expansion), `prop_qureml_law_paper_51aa` (law).
* **E. Unknown smoothness, measurement error** (`thm:part2`(c), `prop:qureml` with `prop:nlbeta`(c)), general family, general
  jets, `H₁ = H` or `H₁ = {η*}`, expansion and law, logarithmic and linear `σ_ε²`, designs `NlBetaDesign_55f` (the paper's
  "hypothesis of `prop:nlorders` or `ass:nlregular` with `2m+2+d > 2(β₊+1)`", repeated locations allowed), `ass:infoeps`
  DERIVED:
  - **`nlbeta_reml_jointH_paper_55f`**, **`nlbeta_prof_jointH_paper_55f`**; any nonempty closed `H₁ ⊆ H`:
    `nlbeta_reml_core_55f`; the parameter set in the paper's coordinates: `mem_remlU_iff_55b`;
  - non-vacuity, genuine nuisance, intercept regressor, no hypothesis left (`d ≥ 4`): `famWP_reml_intercept_55b` (cube grid),
    **`famWP_stack_reml_intercept_55f`** (a design satisfying `ass:nlregular` but not the hypothesis of `prop:nlorders`,
    `stack_design_55f`); contrasts exist for every full-rank regressor matrix: `exists_contrasts_55b`;
  - Matérn at every truth, both design classes: **`matern_reml_d3_55j`** (`d ≤ 3`, range a nuisance), **`matern_reml_d4_55j`**
    (`d ≥ 4`, range a jet coordinate);
  - the affine-link Matérn model in `d ≤ 3` with the range as nuisance: `affK_reml_jointH_paper_s_53n`, `affK_reml_law_jointH_paper_s_53n`, `affK_reml_star_paper_s_53n`,
    `affK_reml_law_star_paper_s_53n`.

**Not in the bundle**: `lem:nliid` (independent points satisfy `ass:nlregular` almost surely), so random designs enter only
through `ass:nlregular` as a hypothesis.

**Conventions**: maximisers are exact with probability tending to one (`MaxSel`); a limit law needs a measurable
`ϑ`-component; `rank M = r₀` is required at every `n` (hence `Kₙ ≥ r₀`; drop the first terms of the sequence otherwise). -/
theorem cor_reml_paper_55j :
    -- A
    ((type_of% @cor_reml_paper_F2) ∧ (type_of% @cor_reml_law_paper_51t)) ∧
    -- B
    ((type_of% @noisy_reml_lin_paper_53x) ∧ (type_of% @maternNoisy_reml_53x)) ∧
    -- C
    ((type_of% @centNuis_globalmle_reml_paper_55j) ∧ (type_of% @centNuis_globalmle_prof_paper_55j) ∧
      (type_of% @centNuis_jointbeta_reml_box_paper_xi_51t) ∧ (type_of% @centNuis_jointbeta_prof_box_paper_xi_51t)) ∧
    -- D
    ((type_of% @prop_qureml_paper_51y) ∧ (type_of% @prop_qureml_law_paper_51aa)) ∧
    -- E
    ((type_of% @nlbeta_reml_jointH_paper_55f) ∧ (type_of% @nlbeta_prof_jointH_paper_55f) ∧
      (type_of% @nlbeta_reml_core_55f) ∧ (type_of% @mem_remlU_iff_55b)) ∧
    -- E, non-vacuity
    ((type_of% @famWP_reml_intercept_55b) ∧ (type_of% @famWP_stack_reml_intercept_55f) ∧
      (type_of% @stack_design_55f) ∧
      (type_of% @exists_contrasts_55b)) ∧
    -- E, Matérn at every truth
    ((type_of% @matern_reml_d3_55j) ∧ (type_of% @matern_reml_d4_55j)) ∧
    -- E, the affine-link Matérn model in `d ≤ 3`
    ((type_of% @MLEJets.NlBetaW.affK_reml_jointH_paper_s_53n) ∧
      (type_of% @MLEJets.NlBetaW.affK_reml_law_jointH_paper_s_53n) ∧
      (type_of% @MLEJets.NlBetaW.affK_reml_star_paper_s_53n) ∧
      (type_of% @MLEJets.NlBetaW.affK_reml_law_star_paper_s_53n)) :=
  ⟨⟨@cor_reml_paper_F2, @cor_reml_law_paper_51t⟩, ⟨@noisy_reml_lin_paper_53x, @maternNoisy_reml_53x⟩,
    ⟨@centNuis_globalmle_reml_paper_55j, @centNuis_globalmle_prof_paper_55j, @centNuis_jointbeta_reml_box_paper_xi_51t,
      @centNuis_jointbeta_prof_box_paper_xi_51t⟩,
    ⟨@prop_qureml_paper_51y, @prop_qureml_law_paper_51aa⟩,
    ⟨@nlbeta_reml_jointH_paper_55f, @nlbeta_prof_jointH_paper_55f, @nlbeta_reml_core_55f, @mem_remlU_iff_55b⟩,
    ⟨@famWP_reml_intercept_55b, @famWP_stack_reml_intercept_55f, @stack_design_55f, @exists_contrasts_55b⟩,
    ⟨@matern_reml_d3_55j, @matern_reml_d4_55j⟩,
    ⟨@MLEJets.NlBetaW.affK_reml_jointH_paper_s_53n, @MLEJets.NlBetaW.affK_reml_law_jointH_paper_s_53n,
      @MLEJets.NlBetaW.affK_reml_star_paper_s_53n, @MLEJets.NlBetaW.affK_reml_law_star_paper_s_53n⟩⟩

end MLEJets.Bridge
