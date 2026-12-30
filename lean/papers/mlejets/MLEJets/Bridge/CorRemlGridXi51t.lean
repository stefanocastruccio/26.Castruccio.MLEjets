import MLEJets.Bridge.GridCentNuisJointF_51l

/-!
# `cor:reml` on grids with unknown smoothness, "under every value of `ξ`"

The grid REML and profile theorems (`centNuis_jointbeta_{reml,prof}_box_paper_F_51l`) are stated for mean-zero data
(`P_{ϑ₀,η₀}` on the sequence space). `cor:reml` claims the expansion and the limit law **under every value of `ξ`**,
i.e. for data `yₙ + Xₙξ`. Here:

* `isMax_comp_invariant` (general): if a criterion is invariant under a map `τ` of the sample space (here
  `ω ↦ ω + Xξ`, `regShift`), every exact maximiser composed with `τ` is an exact maximiser; so the expansion (in
  measure) and the limit law for all maximisers under `μ` hold for the estimator computed from the data `τω` with
  mean `Xξ`, centred at the noise `ω`;
* `lreml_add_regressors`, `lpr_add_regressors`: the REML and profile criteria do not see `Xₙξ`;
* `centNuisLremlU_shift`, `centNuisLprU_shift`: the same for the grid criteria;
* `centNuis_jointbeta_reml_box_paper_xi_51t`, `centNuis_jointbeta_prof_box_paper_xi_51t`: the grid REML/profile
  theorems under the law of `yₙ + Xₙξ` for every `ξ`, centred at the known-mean score of the noise, from the
  hypotheses of the `_F_51l` theorems.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory Set

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section General

variable {Ω : Type*} [MeasurableSpace Ω] {V B : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]

/-- **Transfer of the maximiser results along an invariance of the criterion** (see the module docstring): if
`Lik(τω) = Lik(ω)` and every exact maximiser satisfies the expansion and the limit law under `μ`, then for every exact
maximiser `ûₙ` (a function of the data), the estimator computed from the transformed data `τω` (the data with mean
`Xξ` when `ω` is the noise) satisfies them, centred at `cₙ(ω)` (the noise). -/
theorem isMax_comp_invariant {μ : Measure Ω} [IsProbabilityMeasure μ] (τ : Ω → Ω)
    {Lik : ℕ → V → B → Ω → ℝ} (hinv : ∀ n u η ω, Lik n u η (τ ω) = Lik n u η ω)
    {U : ℕ → Set V} {H1 : Set B} {c : ℕ → Ω → V} {L : Measure V} [IsProbabilityMeasure L]
    (hres : ∀ (uh : ℕ → Ω → V) (eh : ℕ → Ω → B),
      (∀ n ω, uh n ω ∈ U n ∧ eh n ω ∈ H1 ∧ ∀ u ∈ U n, ∀ η ∈ H1, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω) →
      TendstoInMeasure μ (fun n ω => uh n ω - c n ω) atTop 0 ∧
        ((∀ n, AEMeasurable (uh n) μ) → TendstoInDistribution uh atTop id (fun _ => μ) L))
    (uh : ℕ → Ω → V) (eh : ℕ → Ω → B)
    (hmax : ∀ n ω, uh n ω ∈ U n ∧ eh n ω ∈ H1 ∧ ∀ u ∈ U n, ∀ η ∈ H1, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω) :
    TendstoInMeasure μ (fun n ω => uh n (τ ω) - c n ω) atTop 0 ∧
      ((∀ n, AEMeasurable (fun ω => uh n (τ ω)) μ) →
        TendstoInDistribution (fun n ω => uh n (τ ω)) atTop id (fun _ => μ) L) := by
  have hmax' : ∀ n ω, uh n (τ ω) ∈ U n ∧ eh n (τ ω) ∈ H1 ∧
      ∀ u ∈ U n, ∀ η ∈ H1, Lik n u η ω ≤ Lik n (uh n (τ ω)) (eh n (τ ω)) ω := by
    intro n ω
    obtain ⟨h1, h2, h3⟩ := hmax n (τ ω)
    refine ⟨h1, h2, fun u hu η hη => ?_⟩
    have := h3 u hu η hη
    rwa [hinv, hinv] at this
  exact hres (fun n ω => uh n (τ ω)) (fun n ω => eh n (τ ω)) hmax'

end General

section Criteria

variable {q : ℕ} {m k : ℕ → ℕ} {N : Type*} {r₀ : ℕ}

/-- **The REML criterion does not see the regressors**: `AᵀXξ = 0`. -/
theorem lreml_add_regressors (C : CovData m q N) (Ac : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ)
    (hAc : ∀ n, Function.Injective (Ac n).mulVec) (X : ∀ n, Matrix (Fin (m n)) (Fin r₀) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin)
    (n : ℕ) (u : Fin q → ℝ) (η : N) (y : Fin (m n) → ℝ) (ξ : Fin r₀ → ℝ) :
    (contrCov C Ac hAc).logLik n u η (AsymptoticStats.matCLM (Ac n)ᵀ (WithLp.toLp 2 (y + X n *ᵥ ξ))) =
      (contrCov C Ac hAc).logLik n u η (AsymptoticStats.matCLM (Ac n)ᵀ (WithLp.toLp 2 y)) := by
  have hk := contrasts_kill_regressors (X n) (Ac n) (hspan n)
  have e : AsymptoticStats.matCLM (Ac n)ᵀ (WithLp.toLp 2 (y + X n *ᵥ ξ)) =
      AsymptoticStats.matCLM (Ac n)ᵀ (WithLp.toLp 2 y) := by
    ext i
    simp [AsymptoticStats.matCLM_ofLp, hk]
  rw [e]

/-- **The profile criterion does not see the regressors** (`Lpr = LA + Dpr`, `LA` invariant). -/
theorem lpr_add_regressors (C : CovData m q N) (X : ∀ n, Matrix (Fin (m n)) (Fin r₀) ℝ)
    (hX : ∀ n, Function.Injective (X n).mulVec) (Ac : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = m n)
    (n : ℕ) (u : Fin q → ℝ) (η : N) (y : Fin (m n) → ℝ) (ξ : Fin r₀ → ℝ) :
    (meanDataOfSpan C X hX Ac hspan hk).Lpr n u η (WithLp.toLp 2 (y + X n *ᵥ ξ)) =
      (meanDataOfSpan C X hX Ac hspan hk).Lpr n u η (WithLp.toLp 2 y) := by
  set D := meanDataOfSpan C X hX Ac hspan hk with hD
  have e : (WithLp.toLp 2 (y + X n *ᵥ ξ) : EuclideanSpace ℝ (Fin (m n))) =
      WithLp.toLp 2 (D.Mx n *ᵥ ξ) + WithLp.toLp 2 y := by
    show _ = WithLp.toLp 2 (X n *ᵥ ξ) + _
    rw [← WithLp.toLp_add, add_comm]
  rw [D.Lpr_eq, D.Lpr_eq, e, D.LA_add_mean]

/-- **The regressor shift on the sequence space**: `ω ↦ (ωₙ + Xₙξ)ₙ` (data with mean `Xₙξ` from mean-zero data). -/
def regShift (N : ℕ → ℕ) {r₀ : ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (ξ : Fin r₀ → ℝ) :
    (∀ n, Fin (N n) → ℝ) ≃ᵐ (∀ n, Fin (N n) → ℝ) where
  toFun ω n := ω n + X n *ᵥ ξ
  invFun ω n := ω n - X n *ᵥ ξ
  left_inv ω := by funext n; simp
  right_inv ω := by funext n; simp
  measurable_toFun := measurable_pi_iff.2 fun n => (measurable_pi_apply n).add_const _
  measurable_invFun := measurable_pi_iff.2 fun n => (measurable_pi_apply n).sub_const _

end Criteria

end MLEJets.Bridge

noncomputable section
set_option autoImplicit false

open Classical

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.FarGrid MLEJets.Partials19b
open ProbabilityTheory AsymptoticStats GaussianLean.L2Compression GaussianLean.Density
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section xi51t

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **`cor:reml` on grids with unknown smoothness (REML), under every value of `ξ`**: with the hypotheses of
`centNuis_jointbeta_reml_box_paper_F_51l`, for the estimator computed from the data `ωₙ + Xₙξ` (`regShift N X ξ ω`, noise `ω ~ P_{ϑ₀,η₀}`),
every exact maximiser over `centU Θb × H₁` (`H₁ ⊆ H` closed nonempty; `H₁ = {η*}` is the nuisance fixed) satisfies
`ûₙ = Γₙ⁻¹Zₙ(η₀)(ω) + o_P(1)` with `Zₙ` the known-mean score of the noise, and `ûₙ ⇒ N(0,Γ⁻¹)` if measurable. -/
theorem centNuis_jointbeta_reml_box_paper_xi_51t (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hGB : AssGlobalBetaGradLog L U H)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk
    let Lik := centNuisLremlU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    ∀ ξ : Fin r₀ → ℝ, ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      TendstoInMeasure (M.QM M.η0)
          (fun n (ω : M.Ω) => uh n (regShift N X ξ ω) - P3act (M.Γn n M.η0)⁻¹ (M.Z n M.η0 ω)) atTop 0 ∧
        ((∀ n, AEMeasurable (fun ω : M.Ω => uh n (regShift N X ξ ω)) (M.QM M.η0)) →
          TendstoInDistribution (fun n (ω : M.Ω) => uh n (regShift N X ξ ω)) atTop id (fun _ => M.QM M.η0)
            (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hmain⟩ := centNuis_jointbeta_reml_box_paper_F_51l hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm
    htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη hGB hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs H1 hH1 hcl hne => ?_⟩
  intro M Lik ξ uh eh hmax
  have hres := hmain Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hne
  exact isMax_comp_invariant (fun ω : M.Ω => (regShift N X ξ ω : M.Ω)) (Lik := Lik)
    (c := fun n ω => P3act (M.Γn n M.η0)⁻¹ (M.Z n M.η0 ω))
    (fun n u η ω => lreml_add_regressors _ Ac _ X hspan n _ η (ω n) ξ) (fun uh eh hm => hres uh eh hm) uh eh hmax

set_option maxHeartbeats 6400000 in
/-- **`cor:reml` on grids with unknown smoothness (profile ML), under every value of `ξ`**: with the hypotheses of
`centNuis_jointbeta_prof_box_paper_F_51l`, for the estimator computed from the data `ωₙ + Xₙξ` (`regShift N X ξ ω`, noise `ω ~ P_{ϑ₀,η₀}`),
every exact maximiser over `centU Θb × H₁` (`H₁ ⊆ H` closed nonempty; `H₁ = {η*}` is the nuisance fixed) satisfies
`ûₙ = Γₙ⁻¹Zₙ(η₀)(ω) + o_P(1)` with `Zₙ` the known-mean score of the noise, and `ûₙ ⇒ N(0,Γ⁻¹)` if measurable. -/
theorem centNuis_jointbeta_prof_box_paper_xi_51t (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hGB : AssGlobalBetaGradLog L U H)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk
    let Lik := centNuisLprU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ, ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      TendstoInMeasure (M.QM M.η0)
          (fun n (ω : M.Ω) => uh n (regShift N X ξ ω) - P3act (M.Γn n M.η0)⁻¹ (M.Z n M.η0 ω)) atTop 0 ∧
        ((∀ n, AEMeasurable (fun ω : M.Ω => uh n (regShift N X ξ ω)) (M.QM M.η0)) →
          TendstoInDistribution (fun n (ω : M.Ω) => uh n (regShift N X ξ ω)) atTop id (fun _ => M.QM M.η0)
            (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨C₀, Cn, hmain⟩ := centNuis_jointbeta_prof_box_paper_F_51l hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm
    htend hDm hDd hDd0 hDf hgrid hG2 hΓ hKη hGB hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs H1 hH1 hcl hne => ?_⟩
  intro M Lik ξ uh eh hmax
  have hres := hmain Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hne
  exact isMax_comp_invariant (fun ω : M.Ω => (regShift N X ξ ω : M.Ω)) (Lik := Lik)
    (c := fun n ω => P3act (M.Γn n M.η0)⁻¹ (M.Z n M.η0 ω))
    (fun n u η ω => lpr_add_regressors _ X hX Ac hspan hk n _ η (ω n) ξ) (fun uh eh hm => hres uh eh hm) uh eh hmax

end xi51t

end MLEJets.Bridge
