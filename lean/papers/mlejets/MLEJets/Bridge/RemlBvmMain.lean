import MLEJets.Bridge.P1RemlF2
import MLEJets.Bridge.P1BvmF2
import MLEJets.Bridge.P1BvmRemlF2
import MLEJets.Bridge.MaternGridWitness

/-!
# Main text, no-noise branch of `cor:reml` and `thm:bvm`: fixed designs and grids jointly

Main text (Part 1, l.87): "With an unknown mean, REML and profile ML have the same limit as ML with a known mean, and
the posterior distribution is asymptotically normal around the efficient estimator", for Theorem `main1` (any design)
and Theorem `main2` (grids), no measurement error, known smoothness.

* `reml_bvm_noNoise_main`: one statement collecting, under the paper's hypotheses of both settings,
  - fixed design (`P : P1ScoreLocal'`, `thm_bvm_paper_F2`, `thm_bvm_reml_paper_F2`, `cor_reml_paper_F2`):
    BvM for the full likelihood, BvM for the restricted likelihood (every `ξ`), REML and profile ML efficient
    expansion (every `ξ`), nuisance fixed at `η*` or maximised over `H`;
  - grids (`M : P3FoldModelABH`, `P3_thm_grid_reml_paper_H`, `P3_thm_grid_prof_paper_H`, `P3_thm_bvm_H`,
    `P3_thm_bvm_reml_H`): REML and profile criteria unchanged by a mean `Xₙξ`, REML and profile ML efficient expansion
    (nuisance fixed at any `η* ∈ H` or maximised, transfer to every true `η ∈ H` for statistics of the grid data),
    BvM for the full and the restricted likelihood.
* `reml_bvm_noNoise_matern`: the grid branch on the concrete Matérn model (only the design, the box and the
  regressors/contrasts kept), and `reml_bvm_noNoise_matern_witness`: the same on the witness `gridParams`
  (`[0,1]^d`, full grid, constant mean; no hypothesis left but `1 ≤ d ≤ 3`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
open GaussianLean.L2Compression GaussianLean.TaperGrid GaussianLean.Poisson Matrix ProbabilityTheory MLEJets.MeanE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Main

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

open P3FoldModelAB (InBox)

/-- **Main text, `cor:reml` and `thm:bvm`, no-noise branch, fixed designs and grids jointly.**

Fixed design (`main1`): hypotheses of `cor_reml_paper_F2`. Grids (`main2`): hypotheses of
`P3_thm_grid_reml_paper_H` (model of Assumptions A–B with (H), no noise, `2γ_a ≤ d`, the design `D` with the grid
`D ∩ hℤ^d`, the box around `ϑ₀`, (C1), (C2), (D), regressors `Xₙ` and contrasts `Aₙ`). Conclusions:
1. fixed design: (a) `thm:bvm`, full likelihood; (b) `thm:bvm`, restricted likelihood under every `ξ`; (c) `cor:reml`,
   REML and profile maximisers efficient under every `ξ`; nuisance fixed at `η* ∈ H` or maximised over `H`;
2. grids: (a) `cor:reml` for REML and (b) for profile ML (criteria invariant under `Xₙξ`, maximisers with the nuisance
   fixed at any `η* ∈ H` or maximised over `H` efficient, under `P₀` and, for statistics of the grid data, under every
   `P_{ϑ₀,η}`, `η ∈ H`); (c) `thm:bvm`, full likelihood and (d) restricted likelihood, nuisance prior a point mass
   at `η* ∈ H` or any probability on `H`. -/
theorem reml_bvm_noNoise_main
    -- fixed design
    (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {r₀ : ℕ} (D : MeanData K q N r₀)
    (hDC : D.C = ((Pe).cov K x (𝓜).Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H)
    -- grids
    {qg rg dg : ℕ} {M : P3FoldModelABH qg rg dg} {H' : Set (P3Vec rg)} {γ' CN : ℝ}
    {dηfJ : P3Vec qg × P3Vec rg → (Fin dg → ℝ) → P3Vec rg →L[ℝ] ℝ}
    {dηdJ : P3Vec qg × P3Vec rg → Fin qg → (Fin dg → ℝ) → P3Vec rg →L[ℝ] ℝ}
    (hq : 0 < qg) (hN : ∀ n, 0 < M.N n) (A : P3Atoms qg rg M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ dg)
    {Dd : Set (EuclideanSpace ℝ (Fin dg))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin dg → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec qg × P3Vec rg → (Fin dg → ℝ) → (Fin dg → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec qg × P3Vec rg → Fin qg → (Fin dg → ℝ) → (Fin dg → ℝ) →L[ℝ] ℝ} {Aω : ℝ}
    (hB2 : M.P3AssB2OnH f' d' Aω) (heven : M.EvenH)
    {lo hi : Fin qg → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘg : ∀ ϑ, InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγdg : ∀ a, 2 * M.γ a ≤ dg)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := dg) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ dg) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin qg) (Fin qg) ℝ}
    (hC2g : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ dg)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ dg) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec qg,
      InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ dg)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set (EuclideanSpace ℝ (Fin dg))),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ dg)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) (hHi : (interior M.H).Nonempty)
    {s₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin s₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin)
    (hk : ∀ n, k n + s₀ = M.N n) :
    -- 1. fixed design
    ((∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), BvMAt (𝓜).E (𝓜).Uθ H₁) ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ,
        BvMLik (fun n => D.meanExt.Pξ n ξ) D.meanExt.LA
          (fun n ω => (𝓜).E.Z n (𝓜).E.η₀ (D.meanExt.noise n ξ ω)) (fun n => (𝓜).E.Γ n (𝓜).E.η₀) (𝓜).Uθ H₁) ∧
      (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ,
        ∀ G ∈ ({D.meanExt.LA, D.meanExt.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin q → ℝ) × N,
          MaxSel G (fun n => D.meanExt.Pξ n ξ) (𝓜).Uθ H₁ S →
          AsymptoticStats.ConvP (fun n => D.meanExt.Pξ n ξ)
            (fun n ω => ‖(S n ω).1 - ((𝓜).E.Γ n (𝓜).E.η₀)⁻¹ *ᵥ (𝓜).E.Z n (𝓜).E.η₀ (D.meanExt.noise n ξ ω)‖))) ∧
    -- 2. grids
    (let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ dg)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let Pg := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A')
    let Dm := meanDataOfSpan M'.toFoldCov.toCovData.toCovData X hX Ac hspan hk
    -- (a) REML
    ((∀ n u η (y : Fin (M.N n) → ℝ) (ξ : Fin s₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
      (∀ ηs ∈ M.H, ∀ (uh : ℕ → Pg.Ω → P3Vec qg) (eh : ℕ → Pg.Ω → P3Vec rg),
        Pg.IsMax Pg.Lreml (M'.boxU lo hi) {ηs} uh eh → M'.toFoldCov.toCovData.IsStageStat uh →
        ∀ η ∈ M.H, Pg.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pg.QM η)) →
          TendstoInDistribution uh atTop id (fun _ => Pg.QM η) (multivariateGaussian 0 Γ⁻¹))) ∧
      (∀ (uh : ℕ → Pg.Ω → P3Vec qg) (eh : ℕ → Pg.Ω → P3Vec rg), Pg.IsMax Pg.Lreml (M'.boxU lo hi) M.H uh eh →
        (Pg.Expand uh Pg.η0 ∧ ((∀ n, AEMeasurable (uh n) (Pg.QM Pg.η0)) →
          TendstoInDistribution uh atTop id (fun _ => Pg.QM Pg.η0) (multivariateGaussian 0 Γ⁻¹))) ∧
        (M'.toFoldCov.toCovData.IsStageStat uh →
        ∀ η ∈ M.H, Pg.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pg.QM η)) →
          TendstoInDistribution uh atTop id (fun _ => Pg.QM η) (multivariateGaussian 0 Γ⁻¹))))) ∧
    -- (b) profile ML
    ((∀ n (u : Fin qg → ℝ) η (y : EuclideanSpace ℝ (Fin (M.N n))) (ξ : Fin s₀ → ℝ),
        Dm.Lpr n u η (WithLp.toLp 2 (X n *ᵥ ξ) + y) = Dm.Lpr n u η y) ∧
      (∀ ηs ∈ M.H, ∀ (uh : ℕ → Pg.Ω → P3Vec qg) (eh : ℕ → Pg.Ω → P3Vec rg),
        Pg.IsMax (p3Lpr (M := Pg) Dm) (M'.boxU lo hi) {ηs} uh eh → M'.toFoldCov.toCovData.IsStageStat uh →
        ∀ η ∈ M.H, Pg.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pg.QM η)) →
          TendstoInDistribution uh atTop id (fun _ => Pg.QM η) (multivariateGaussian 0 Γ⁻¹))) ∧
      (∀ (uh : ℕ → Pg.Ω → P3Vec qg) (eh : ℕ → Pg.Ω → P3Vec rg),
        Pg.IsMax (p3Lpr (M := Pg) Dm) (M'.boxU lo hi) M.H uh eh →
        (Pg.Expand uh Pg.η0 ∧ ((∀ n, AEMeasurable (uh n) (Pg.QM Pg.η0)) →
          TendstoInDistribution uh atTop id (fun _ => Pg.QM Pg.η0) (multivariateGaussian 0 Γ⁻¹))) ∧
        (M'.toFoldCov.toCovData.IsStageStat uh →
        ∀ η ∈ M.H, Pg.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pg.QM η)) →
          TendstoInDistribution uh atTop id (fun _ => Pg.QM η) (multivariateGaussian 0 Γ⁻¹))))) ∧
    -- (c) BvM, full likelihood
    (∀ ηs ∈ M.H, ∀ H1 ∈ ({{ηs}, M.H} : Set (Set (P3Vec rg))),
      BvMAt M'.toFoldCov.toCovData.toCovData.toExper
        (fun n => {u : Fin qg → ℝ | WithLp.toLp 2 u ∈ M'.boxU lo hi n}) H1) ∧
    -- (d) BvM, restricted likelihood
    (∀ ηs ∈ M.H, ∀ H1 ∈ ({{ηs}, M.H} : Set (Set (P3Vec rg))),
      BvMLik (Ω := fun _ => Pg.Ω) (fun _ => Pg.QM Pg.η0) (fun n u η ω => Pg.Lreml n (WithLp.toLp 2 u) η ω)
        (fun n ω => (Pg.Z n Pg.η0 ω).ofLp) (fun n => Pg.Γn n Pg.η0)
        (fun n => {u : Fin qg → ℝ | WithLp.toLp 2 u ∈ M'.boxU lo hi n}) H1)) := by
  have hsub : ∀ ηs ∈ M.H, ∀ H1 ∈ ({{ηs}, M.H} : Set (Set (P3Vec rg))),
      H1 ⊆ M.H ∧ IsClosed H1 ∧ H1.Nonempty := fun ηs hηs H1 hH1 => by
    rcases hH1 with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hηs, isClosed_singleton, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨le_rfl, hJ.H_compact.isClosed, ⟨_, M.η0_mem⟩⟩
  refine ⟨⟨thm_bvm_paper_F2 P hR hx hΘc hΘcv hΘU hΘ hC2 hD hxD hK hKt hγd hinfo hid hH hHR hηs,
    thm_bvm_reml_paper_F2 P hR hx hΘc hΘcv hΘU hΘ hC2 hD hxD hK hKt hγd hinfo D hDC hid hH hHR hηs,
    cor_reml_paper_F2 P hR hx hΘc hΘcv hΘU hΘ hC2 hD hxD hK hKt hγd hinfo D hDC hid hH hHR hηs⟩,
    P3FoldModelABH.P3_thm_grid_reml_paper_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘg hh0 hγdg
      hC1 hnoise nobs hC2g hΓ hAssD hJ hHv hHi X hX Ac hspan hk,
    P3FoldModelABH.P3_thm_grid_prof_paper_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘg hh0 hγdg
      hC1 hnoise nobs hC2g hΓ hAssD hJ hHv hHi X hX Ac hspan hk,
    fun ηs hηs H1 hH1 => ?_, fun ηs hηs H1 hH1 => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hsub ηs hηs H1 hH1
    exact P3FoldModelABH.P3_thm_bvm_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘg hh0 hγdg
      hC1 hnoise nobs hC2g hΓ hAssD hJ hHv hHi h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := hsub ηs hηs H1 hH1
    exact (P3FoldModelABH.P3_thm_bvm_reml_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘg hh0 hγdg
      hC1 hnoise nobs hC2g hΓ hAssD hJ hHv hHi h1 h2 h3 X hX Ac hspan hk).2

end Main

/-! ### The grid branch on the Matérn model, and on the witness -/

section Matern

open MaternGrid

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The no-noise conclusions of `cor:reml` (REML and profile ML) and `thm:bvm` (full and restricted likelihood) on
the Matérn grid model `P` (`Γ = 1`), for the design `Dd`, the box `[lo,hi]` and regressors/contrasts `X`, `Ac`. -/
def MaternNoNoiseConcl (P : MaternParams d) (A : P3Atoms 1 1 P.N) (Dd : Set E) (lo hi : Fin 1 → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (P.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (P.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = P.N n) :
    Prop :=
  let M := P.model
  let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
  let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
    (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
  let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN P.CN)) A')
  let Dm := meanDataOfSpan M'.toFoldCov.toCovData.toCovData X hX Ac hspan hk
  -- REML
  ((∀ n u η (y : Fin (P.N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
    (∀ ηs ∈ M.H, ∀ (uh : ℕ → Pm.Ω → P3Vec 1) (eh : ℕ → Pm.Ω → P3Vec 1),
      Pm.IsMax Pm.Lreml (M'.boxU lo hi) {ηs} uh eh → M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pm.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM η)
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
    (∀ (uh : ℕ → Pm.Ω → P3Vec 1) (eh : ℕ → Pm.Ω → P3Vec 1), Pm.IsMax Pm.Lreml (M'.boxU lo hi) M.H uh eh →
      (Pm.Expand uh Pm.η0 ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM Pm.η0)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM Pm.η0)
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pm.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM η)
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))))) ∧
  -- profile ML
  ((∀ n (u : Fin 1 → ℝ) η (y : EuclideanSpace ℝ (Fin (P.N n))) (ξ : Fin r₀ → ℝ),
      Dm.Lpr n u η (WithLp.toLp 2 (X n *ᵥ ξ) + y) = Dm.Lpr n u η y) ∧
    (∀ ηs ∈ M.H, ∀ (uh : ℕ → Pm.Ω → P3Vec 1) (eh : ℕ → Pm.Ω → P3Vec 1),
      Pm.IsMax (p3Lpr (M := Pm) Dm) (M'.boxU lo hi) {ηs} uh eh → M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pm.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM η)
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
    (∀ (uh : ℕ → Pm.Ω → P3Vec 1) (eh : ℕ → Pm.Ω → P3Vec 1),
      Pm.IsMax (p3Lpr (M := Pm) Dm) (M'.boxU lo hi) M.H uh eh →
      (Pm.Expand uh Pm.η0 ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM Pm.η0)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM Pm.η0)
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pm.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM η)
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))))) ∧
  -- BvM, full likelihood
  (∀ ηs ∈ M.H, ∀ H₁ ∈ ({{ηs}, M.H} : Set (Set (P3Vec 1))),
    BvMAt M'.toFoldCov.toCovData.toCovData.toExper (fun n => {u : Fin 1 → ℝ | WithLp.toLp 2 u ∈ M'.boxU lo hi n})
      H₁) ∧
  -- BvM, restricted likelihood
  (∀ ηs ∈ M.H, ∀ H₁ ∈ ({{ηs}, M.H} : Set (Set (P3Vec 1))),
    BvMLik (Ω := fun _ => Pm.Ω) (fun _ => Pm.QM Pm.η0) (fun n u η ω => Pm.Lreml n (WithLp.toLp 2 u) η ω)
      (fun n ω => (Pm.Z n Pm.η0 ω).ofLp) (fun n => Pm.Γn n Pm.η0)
      (fun n => {u : Fin 1 → ℝ | WithLp.toLp 2 u ∈ M'.boxU lo hi n}) H₁)

/-- **Grid branch of the main-text claim on the Matérn model** (`1 ≤ d ≤ 3`, known `ν`, no noise): REML and profile
ML efficient, BvM for the full and the restricted likelihood (`matern_grid_reml`, `matern_grid_prof`,
`matern_grid_bvm`, `matern_grid_bvm_reml`). Kept: the design, the box, the regressors/contrasts. -/
theorem reml_bvm_noNoise_matern (P : MaternParams d) (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n)
    (A : P3Atoms 1 1 P.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {lo hi : Fin 1 → ℝ} (hlo : ∀ b, lo b < P.ϑ0.ofLp b) (hhi : ∀ b, P.ϑ0.ofLp b < hi b)
    (hL : P.L < lo 0) (hR : hi 0 < P.R) (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (P.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (P.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = P.N n) :
    MaternNoNoiseConcl P A Dd lo hi X hX Ac hspan hk :=
  ⟨P.matern_grid_reml hd hd3 hN A hDm hDd hDd0 hDf hgrid hlo hhi hL hR hh0 nobs X hX Ac hspan hk,
    P.matern_grid_prof hd hd3 hN A hDm hDd hDd0 hDf hgrid hlo hhi hL hR hh0 nobs X hX Ac hspan hk,
    P.matern_grid_bvm hd hd3 hN A hDm hDd hDd0 hDf hgrid hlo hhi hL hR hh0 nobs,
    (P.matern_grid_bvm_reml hd hd3 hN A hDm hDd hDd0 hDf hgrid hlo hhi hL hR hh0 nobs X hX Ac hspan hk).2⟩

/-- **Non-vacuity of the grid branch**: on the witness `gridParams d` (`ν = 1`, `D = [0,1]^d`, the full grid
`D ∩ hℤ^d`, `h = 1/(n+1)`, the range `α ∈ [1,3]`, the box `[-1/2,1/2]`, an unknown constant mean), for every
`1 ≤ d ≤ 3`, all the conclusions hold (`gridWitness_hyps` + `reml_bvm_noNoise_matern`); the ML clause on the same data:
`matern_grid_b_witness`. -/
theorem reml_bvm_noNoise_matern_witness (hd : 1 ≤ d) (hd3 : d ≤ 3) :
    MaternNoNoiseConcl (gridParams d) (trivAtoms 1 1 (gridParams d).N) (cubeD d) (fun _ => -1 / 2) (fun _ => 1 / 2)
      (fun n => (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin ((gridParams d).N n)) (Fin 1) ℝ))
      (fun n => constReg_injective _) (fun n => constContr (gridK d n)) (fun n => constContr_span _)
      (fun n => rfl) := by
  obtain ⟨hN, hDm, hDd, hDd0, hDf, hgrid, hlo, hhi, hL, hR, hh0, -, -, -⟩ := gridWitness_hyps (d := d)
  exact reml_bvm_noNoise_matern _ hd hd3 hN _ hDm hDd hDd0 hDf hgrid hlo hhi hL hR hh0 (fun _ => 0) _ _ _ _ _


/-- `matern_grid_b` (maximum likelihood, known mean) on the witness `gridParams d`, `D = [0,1]^d`. -/
theorem matern_grid_b_witness (hd : 1 ≤ d) (hd3 : d ≤ 3) :
    let P := gridParams d
    let M := P.model
    let M' := M.toAB.withJNorm ((volume (closure (cubeD d))).toReal / (2 * π) ^ d)
    let Pm := M'.toFoldCov.toCovData.toModel
      (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN P.CN)) (trivAtoms 1 1 P.N))
    (∀ ηs ∈ M.H, ∀ (uh : ℕ → Pm.Ω → P3Vec 1) (eh : ℕ → Pm.Ω → P3Vec 1),
      Pm.IsMax Pm.L (M'.boxU (fun _ => -1 / 2) (fun _ => 1 / 2)) {ηs} uh eh →
      M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pm.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM η)
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
    (∀ (uh : ℕ → Pm.Ω → P3Vec 1) (eh : ℕ → Pm.Ω → P3Vec 1),
      Pm.IsMax Pm.L (M'.boxU (fun _ => -1 / 2) (fun _ => 1 / 2)) M.H uh eh →
      (Pm.Expand uh Pm.η0 ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM Pm.η0)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM Pm.η0)
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pm.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM η)
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))))) := by
  obtain ⟨hN, hDm, hDd, hDd0, hDf, hgrid, hlo, hhi, hL, hR, hh0, -, -, -⟩ := gridWitness_hyps (d := d)
  exact (gridParams d).matern_grid_b hd hd3 hN _ hDm hDd hDd0 hDf hgrid hlo hhi hL hR hh0 (fun _ => 0)

end Matern

end MLEJets.Bridge
