import MLEJets.Bridge.P3JointMlePaperH
import MLEJets.Bridge.P3OneStepNuisStarPaper

/-!
# `thm:grid`(b), `cor:adaptive`, `thm:indep` without absolute continuity of whole-sequence laws

The earlier statements `P3_thm_grid_b_paper` (`DeriveP23Paper.lean`), its `_local/_global/_env/_info/_uniform/_grid`
variants and `P3_cor_adaptive` (through `p3LkMain_of_paperHyps`) assume
`hac : ∀ η ηs, HypC η → HypC ηs → QM η ≪ QM ηs` for the laws of the **whole data sequence** on `∏ₙ ℝ^{Nₙ}`. For
the concrete Gaussian model with a faithful nuisance this is false when `η ≠ η₀` (the product laws are mutually
singular, Kakutani), so those statements say nothing about `η ≠ η₀`. Here they are restated on the concrete folded
grid model with Assumptions A–B only on `U × H` (`P3FoldModelABH`, the hypotheses of `P3_thm_jointmle_paper_H`), and
the transfer between nuisance values uses only the contiguity of the laws of the grid data at stage `n`
(`P3CovData.expand_transfer_stat`, `tendsto_stage_transfer₂`), derived from the paper's assumptions
(`onestep_ingredients_nuis_H`). An estimator is a statistic of the stage-`n` grid data (`IsStageStat`).

* `P3CovData.convP_stage_transfer₂`, `P3CovData.expand_transfer_stat_from`: transfer of `Tₙ = Γₙ⁻¹Zₙ(η*) + o_P(1)`
  under `P_{ϑ₀,η*}` to `Tₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` for stage statistics.
* `P3FoldModelAB.P3_thm_jointmle_ML_of_NJHg`: the expansion part of `thm:jointmle`(a) on the product-space
  realization, for the model of `P3AssNJHg` (`P3_thm_jointmle_ML_of_NJH` with the `_HG` leaf results).
* `P3FoldModelABH.P3_thm_jointmle_ML_H`: the same for `P3FoldModelABH` (through `toAB`).
* **`P3FoldModelABH.P3_thm_grid_b_paper_H`**: `thm:grid`(b) (= `cor:adaptive`(c) and the joint maximiser).
* **`P3FoldModelABH.P3_cor_adaptive_paper_H`**: `cor:adaptive`(a) (`Zₙ(η) ⇒ N(0,Γ)` at every `η ∈ H` with the same `Γ`) and (b).
* **`P3FoldModelABH.P3_thm_indep_paper_H`**: `thm:indep`(a),(b) on the field realization (replaces `P3_thm_indep_paper`).
* `thm:grid`(d) without `hac` is `P3FoldModelABH.P3_thm_onestep_nuis_paper` (`P3OneStepNuisPaperH.lean`, round 38l).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3CovData

variable (D : P3CovData q r) (A : P3Atoms q r D.N)

/-- **`ConvP` transfer for stage statistics** from `P_{ϑ₀,η₁}` to `P_{ϑ₀,η₂}` under contiguity of the marginals. -/
theorem convP_stage_transfer₂ {η₁ η₂ : P3Vec r}
    (hc : P3Contig (fun n => (D.toModel A).Pn n 0 η₁) (fun n => (D.toModel A).Pn n 0 η₂))
    {X : ℕ → D.Ω → ℝ} (hX : D.IsStageStat X)
    (h : ConvP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM η₁) X) :
    ConvP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM η₂) X := fun ε hε =>
  D.tendsto_stage_transfer₂ A hc (Ev := fun n => {ω | ε ≤ |X n ω|})
    (fun n ω ω' h => by simp only [Set.mem_ofPred_eq, hX n ω ω' h]) (h ε hε)

/-- **Transfer of an efficient expansion between nuisance values, for stage statistics.** If
`Tₙ = Γₙ⁻¹Zₙ(η*) + o_P(1)` under `P_{ϑ₀,η*}` (`Γₙ = Γₙ(η₀)`), the grid-data laws at `η*` and `η₀` are mutually
contiguous with `Zₙ(η*) - Zₙ(η₀) → 0` under `P_{ϑ₀,η*}`, and likewise at `η`, then `Tₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under
`P_{ϑ₀,η}`. Only the laws of the stage-`n` data enter. -/
theorem expand_transfer_stat_from {ηs η : P3Vec r}
    (hcs : P3Contig (fun n => (D.toModel A).Pn n 0 ηs) (fun n => (D.toModel A).Pn n 0 D.η0))
    (hZs : TendstoInMeasure ((D.toModel A).QM ηs)
      (fun n ω => (D.toModel A).Z n ηs ω - (D.toModel A).Z n D.η0 ω) atTop 0)
    (hc : P3Contig (fun n => (D.toModel A).Pn n 0 D.η0) (fun n => (D.toModel A).Pn n 0 η))
    (hZ : TendstoInMeasure ((D.toModel A).QM η)
      (fun n ω => (D.toModel A).Z n η ω - (D.toModel A).Z n D.η0 ω) atTop 0) {K : ℝ}
    (hK : ∀ᶠ n in atTop, ∀ v, ‖P3act ((D.toModel A).Γn n D.η0)⁻¹ v‖ ≤ K * ‖v‖)
    {T : ℕ → D.Ω → P3Vec q} (hTs : D.IsStageStat T) (hT : (D.toModel A).Expand T ηs) :
    (D.toModel A).Expand T η := by
  refine D.expand_transfer_stat A hc hZ hK hTs ?_
  unfold P3Model.Expand at hT ⊢
  rw [tendstoInMeasure_zero_iff_convP_norm] at hT hZs ⊢
  have hZ0 := D.isStageStat_score A (fun _ => 0) D.η0
  -- under `P_{ϑ₀,η*}`: `‖T - Γₙ⁻¹Zₙ(η₀)‖ ≤ ‖T - Γₙ⁻¹Zₙ(η*)‖ + K‖Zₙ(η*) - Zₙ(η₀)‖`
  have hY := hT.add (hZs.const_mul K)
  have hs : ConvP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM ηs)
      (fun n ω => ‖T n ω - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n (D.toModel A).η0 ω)‖) := by
    refine hY.of_abs_le_ae (hK.mono fun n hn => ae_of_all _ fun ω => ?_)
    rw [abs_norm]
    refine le_trans ?_ (le_abs_self _)
    have e : T n ω - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n (D.toModel A).η0 ω) =
        (T n ω - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n ηs ω)) +
          P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n ηs ω - (D.toModel A).Z n D.η0 ω) := by
      rw [map_sub]; abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hn _))
  exact D.convP_stage_transfer₂ A hcs
    (fun n ω ω' h => by
      show ‖T n ω - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).score n 0 D.η0 ω)‖ =
        ‖T n ω' - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).score n 0 D.η0 ω')‖
      rw [hTs n ω ω' h]
      exact congrArg (fun z => ‖T n ω' - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ z‖) (hZ0 n ω ω' h)) hs

end P3CovData

namespace P3FoldModelAB

open P3FoldModelAB (InBox)

variable {M : P3FoldModelAB q r d} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`thm:jointmle`(a), expansion part, on the product-space realization, for the model of `P3AssNJHg`**
(Assumption (H)(i) for a density `g` on `U × H'` agreeing with the model on `U × H`; `H` compact convex with
nonempty interior): `P3_thm_jointmle_ML_of_NJH` with the `_HG` leaf results of `P3JointMleH`. Every exact
maximiser `(uh, eh)` of the likelihood over `Uₙ × H₁` (`H₁ ⊆ H` closed nonempty) satisfies
`uh = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀` and, when measurable, `uh ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_jointmle_ML_of_NJHg (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
    (hd : 1 ≤ d) (hconv : Convex ℝ M.Θ')
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    (heven : ∀ p ∈ M.Θ', ∀ η, M.fθ p (-η) = M.fθ p η)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ')
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : P3AssNJHg M M.Uθ H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H) (hHi : (interior H).Nonempty)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax P.L (M'.boxU lo hi) H1 uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro M' P
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  have hfω := fun η => hB2.hf _ M.mem0 η
  have hfω' := fun η => hB2.hf' _ M.mem0 η
  obtain ⟨hΓn0, -, -, -, -, -, -, hclt0⟩ := P3_thm_lan_paper_AB M hq hN (M'.nuisAtomsH M'.Uθ H A) hB hd hDm
    hDd hDd0 hDf hgrid hB2.Aω_nonneg hfω hfω' (heven _ M.mem0) (fun a η => P3FoldModelAB.dθ_even heven M.mem0 a η)
    (fun a η _ => hB2.hd _ M.mem0 a η) (fun a η _ => hB2.hd' _ M.mem0 a η) hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hJ' : P3AssNJHg M' M'.Uθ H H' γ' CN g gd dηfJ dηdJ := { hJ with }
  set Cs := max (max M'.CbAB 1) (M'.KN CN) with hCsdef
  have hCs : max M'.CbAB 1 ≤ Cs := le_max_left _ _
  have hCsN : M'.KN CN ≤ Cs := le_max_right _ _
  have hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := hΓn0
  have hclt : TendstoInDistribution (fun n => P.Z n P.η0) atTop id (fun _ => P.QM P.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) := hclt0
  have hLM : (M'.l2RepN Cs).LocalM :=
    l2RepN_localM (M'.l2RepEnvC_localM hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' hCs hES) hΔs
  obtain ⟨C₀, h5R⟩ := l2RepN_hF5 (M := M') hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' Cs
  obtain ⟨hL, h5, -⟩ := P3CovData.l2Local_of_localM ((M'.nuisAtomsH M'.Uθ H A).withL2Spec (M'.l2RepN Cs)) rfl
    hnoise (l2RepN_whitens _) hLM (l2RepN_reg _)
    (fun n a => (measurable_const.mul (measurable_const.mul (M'.measurable_l2Env M'.γ n a))).aestronglyMeasurable)
    h5R nobs hΓ hΓn
  -- (P)
  have hP : P.HypP M'.calUΘ (M'.boxU lo hi) H H1 :=
    hypP_box_H (M := M') P rfl hconv hlo hhi hΘ hΔs hJ.H_compact hHv hJ.η0_memH hH1 hH1c hH1n
  -- (F1) on `𝒰ₙ × H`
  have hF1 : P.HypF1 M'.calUΘ H := hypF1_l2Spec_H (M := M') hN (M'.nuisAtomsH M'.Uθ H A) _ d _ _ H
  -- (F2) on `H`
  have hF2 : P.HypF2 H := hypF2_l2AtomsH_HG (M := M') hJ' hB hCs A hP.calU_ball hΔs
  -- (E) on `𝒰ₙ × H`
  have hE : P.HypE M'.calUΘ H := hypE_l2AtomsH_HG (M := M') hJ' hB hCs A
  -- (N) on `𝒰ₙ × H`
  have hmem : ∀ n (u : P3Vec q), u ∈ M'.calUΘ n →
      WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp) ∈ M'.Uθ := fun n u hu => by
    show (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp), M'.η0) ∈ M'.Θ'
    rw [← M'.pt_toLp, WithLp.toLp_ofLp]; exact hu
  have hNh : P.HypN M'.calUΘ H := Eventually.of_forall fun n u hu η hη => by
    have h := nRegionH_of_mem_G hJ' (n := n) (u := u.ofLp) (hmem n u hu) hη
    exact ⟨h, h⟩
  -- (K) on `Uₙ`
  have hK : P.HypK (M'.boxU lo hi) :=
    P3_lem_pc_K_box (M := M') (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A) { hB2 with } heven hΘ
      (fun b => ⟨(hlo b).le, (hhi b).le⟩) hDm hDd (volume_ne_zero_of_closure hDd0 hDf) hDf
      (fun n k hk => (hgrid n k).1 hk) hd hh0 hγd (withJNorm_Δ hcD hC1) hC1 hAssD
  -- (B) at every `η ∈ H`
  have hbH : ∀ η ∈ H, P.baseB η := fun η hη =>
    baseB_paper (M := M') ((M'.nuisAtomsH M'.Uθ H A).withL2Spec (M'.l2RepN (max (max M'.CbAB 1) (M'.KN CN))))
      (M'.l2RepN (max (max M'.CbAB 1) (M'.KN CN))) d hB hDd hDd0 hgrid' hES (hJ.AB _ hJ.ϑ0_mem η hη) hB2.Aω_nonneg
      (hB2.hf _ (hJ.AB _ hJ.ϑ0_mem η hη)) (hB2.hf' _ (hJ.AB _ hJ.ϑ0_mem η hη))
  have hAll : P.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    ⟨hP, hF1, hF2, hL.2.1, hL.2.2.1, h5, hE, hNh, hK, hbH⟩
  -- (d) on the `L²` route
  obtain ⟨hsup, hkl, htail⟩ := l2RepN_lk_d_JHg_full (M := M') hJ' hHv hHi hB hCs hCsN hLM A nobs
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
  intro uh eh hmax
  have hexp := P3_expand_of_cov_HS nobs hc.covLik hc.likPath hAll
    (fun η hη => contig_l2AtomsH_HG (M := M') hJ' hHv _ A h5 hNh (hH1 hη)) hsup hkl htail uh eh
    (P.isAsMax_of_max hmax)
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩

end P3FoldModelAB

namespace P3FoldModelABH

open P3FoldModelAB (InBox)

variable {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`thm:jointmle`(a), expansion part, on the product-space realization, the paper's assumptions** (those of
`P3_thm_jointmle_paper_H`, without the density condition on `D`): every exact maximiser `(uh, eh)` of the likelihood
over `Uₙ × H₁` (`H₁ ⊆ H` closed nonempty) satisfies `uh = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀` and, when measurable,
`uh ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_jointmle_ML_H (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) (hHi : (interior M.H).Nonempty)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ M.H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty) :
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A)
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax P.L (M'.boxU lo hi) H1 uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  have hAssD' : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.toAB.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.toAB.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2 := by
    obtain ⟨c, C, hc, hev⟩ := hAssD
    refine ⟨c, C, hc, hev.mono fun n hn u hu => ?_⟩
    rw [M.toAB_fθ (p := (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0) M.η0_mem,
      M.toAB_fθ (p := (M.ϑ0, M.η0)) M.η0_mem]
    exact hn u hu
  exact P3FoldModelAB.P3_thm_jointmle_ML_of_NJHg (M := M.toAB) hq hN A (toAB_assBC2 hB) hd
    (M.toAB_convex hJ.U_convex) hDm hDd hDd0 hDf hgrid (toAB_B2 hB2) (toAB_even heven) hlo hhi
    (fun ϑ h => hΘ ϑ h) hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD' hJ.toG hHv hHi hH1 hH1c hH1n

/-- The transfer ingredients of `onestep_ingredients_nuis_H` from the hypotheses of `P3_thm_jointmle_ML_H` (B2,
evenness and the derivative conditions at `(ϑ₀,e)`, `e ∈ H`, read off `P3AssB2OnH`, `EvenH`): `Γₙ(η₀) → Γ`, eigenvalue
bounds for `Γₙ(η₀)`, and for every `e ∈ H` mutual contiguity of the grid-data laws at `e` and `η₀`,
`Zₙ(e) - Zₙ(η₀) → 0` under `P_{ϑ₀,e}` and `Zₙ(e) ⇒ N(0,Γ)` under `P_{ϑ₀,e}`. Stated for the model with any atoms
`A'` (atoms do not enter these objects). -/
theorem nuis_transfer_H (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
    (A' : P3Atoms q r (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).toFoldCov.toCovData.N) :
    let P := (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).toFoldCov.toCovData.toModel A'
    Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) ∧
    (∃ K : ℝ, ∀ᶠ n in atTop, ∀ v, ‖P3act (P.Γn n P.η0)⁻¹ v‖ ≤ K * ‖v‖) ∧
    ∀ e ∈ M.H, P3MutContig (fun n => P.Pn n 0 e) (fun n => P.Pn n 0 P.η0) ∧
      TendstoInMeasure (P.QM e) (fun n ω => P.Z n e ω - P.Z n P.η0 ω) atTop 0 ∧
      TendstoInDistribution (fun n => P.Z n e) atTop id (fun _ => P.QM e)
        (ProbabilityTheory.multivariateGaussian 0 Γ) := by
  intro P
  have hm0 : (M.ϑ0, M.η0) ∈ M.U ×ˢ M.H := ⟨M.ϑ0_mem, M.η0_mem⟩
  have hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η := fun a η => by
    have h := P3FoldModelAB.dθ_even (M := M.toAB) (toAB_even heven) (p := (M.ϑ0, M.η0)) M.ϑ0_mem a η
    rwa [M.toAB_dθ (p := (M.ϑ0, M.η0)) M.η0_mem] at h
  obtain ⟨-, -, -, hΓn, ⟨c, C, hc0, hEig⟩, hH⟩ := onestep_ingredients_nuis_H M hq hN A hB hd hDm hDd hDd0 hDf
    hgrid hB2.Aω_nonneg (fun η => hB2.hf _ hm0 η) (fun η => hB2.hf' _ hm0 η) (heven _ hm0) hde
    (fun a η _ => hB2.hd _ hm0 a η) (fun a η _ => hB2.hd' _ hm0 a η) hh0 hγd hC1 hnoise nobs hC2 hΓ hJ
    (fH := fun e ω => f' (M.ϑ0, e) ω) (fun e he ω => hB2.hf _ ⟨M.ϑ0_mem, he⟩ ω)
    (fun e he ω => hB2.hf' _ ⟨M.ϑ0_mem, he⟩ ω) M.η0_mem
  exact ⟨hΓn, ⟨_, hEig.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v⟩, hH⟩

/-- **`thm:grid`(b) (known smoothness, with nuisance; `cor:adaptive`(c)), the paper's assumptions, without
absolute continuity of whole-sequence laws.** Hypotheses of `P3_thm_jointmle_paper_H` (Assumptions A–B, (B2), the
`C²`-in-`ϑ` clause, evenness on `U × H`; `ass:H`(i) on `U × H'`; Assumptions C, D at `η₀`; `Θ` a box in `U` with `ϑ₀`
interior; `H` convex with nonempty interior; the grid design), on the product-space realization of the grid data.
1. For every `η* ∈ H`, every maximiser `uh` of the likelihood over `Uₙ × {η*}` (nuisance fixed at `η*`) computed
   from the grid data satisfies, for every `η ∈ H`, `uh = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and, when measurable,
   `uh ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}`.
2. Every joint maximiser over `Uₙ × H` satisfies the same under `P₀`, and, if computed from the grid data, under
   every `P_{ϑ₀,η}`, `η ∈ H`. -/
theorem P3_thm_grid_b_paper_H (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) (hHi : (interior M.H).Nonempty) :
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A)
    (∀ ηs ∈ M.H, ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax P.L (M'.boxU lo hi) {ηs} uh eh →
      M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, P.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (P.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax P.L (M'.boxU lo hi) M.H uh eh →
      (P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, P.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (P.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)))) := by
  intro M' P
  obtain ⟨hΓn, ⟨K, hK⟩, hH⟩ := nuis_transfer_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hh0 hγd hC1 hnoise
    nobs hC2 hΓ hJ (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A)
  have tr : ∀ uh : ℕ → P.Ω → P3Vec q, P.Expand uh P.η0 → M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, P.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (P.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
    intro uh hexp0 hs η hη
    obtain ⟨hc, hZ, hclt⟩ := hH η hη
    have hexp : P.Expand uh η := M'.toFoldCov.toCovData.expand_transfer_stat _ hc.2 hZ hK hs hexp0
    exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩
  refine ⟨fun ηs hηs uh eh hmax hs => ?_, fun uh eh hmax => ?_⟩
  · have h1 := P3_thm_jointmle_ML_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise
      nobs hC2 hΓ hAssD hJ hHv hHi (H1 := {ηs}) (by simpa using hηs) isClosed_singleton (Set.singleton_nonempty ηs) uh eh hmax
    exact tr uh h1.1 hs
  · have h1 := P3_thm_jointmle_ML_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise
      nobs hC2 hΓ hAssD hJ hHv hHi (H1 := M.H) le_rfl hJ.H_compact.isClosed ⟨_, M.η0_mem⟩ uh eh hmax
    exact ⟨h1, fun hs => tr uh h1.1 hs⟩

/-- **`cor:adaptive`(a),(b) (known smoothness), the paper's assumptions, without absolute continuity of
whole-sequence laws.** Hypotheses of `P3_thm_nuislan_paper_H`'s transfer part (those of `nuis_transfer_H`).
(a) For every `η ∈ H`, `Zₙ(η) ⇒ N(0,Γ)` under `P_{ϑ₀,η}` with the same `Γ` (with `Γₙ(η₀) → Γ`); the LAN expansion at
every `η ∈ H` is `P3_thm_nuislan_paper_H`(b). (b) If a statistic `T` of the grid data satisfies
`T = Γₙ⁻¹Zₙ(η*) + o_P(1)` under `P_{ϑ₀,η*}` for one `η* ∈ H`, then `T = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and,
when measurable, `T ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}`, for every `η ∈ H`. Model with any atoms `A'`. -/
theorem P3_cor_adaptive_paper_H (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
    (A' : P3Atoms q r (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).toFoldCov.toCovData.N) :
    let D := (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).toFoldCov.toCovData
    let P := D.toModel A'
    (Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) ∧ ∀ η ∈ M.H,
      TendstoInDistribution (fun n => P.Z n η) atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ)) ∧
    (∀ ηs ∈ M.H, ∀ T : ℕ → P.Ω → P3Vec q, D.IsStageStat T → P.Expand T ηs →
      ∀ η ∈ M.H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) := by
  intro D P
  obtain ⟨hΓn, ⟨K, hK⟩, hH⟩ := nuis_transfer_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hh0 hγd hC1 hnoise
    nobs hC2 hΓ hJ A'
  refine ⟨⟨hΓn, fun η hη => (hH η hη).2.2⟩, fun ηs hηs T hs hT η hη => ?_⟩
  obtain ⟨hcs, hZs, -⟩ := hH ηs hηs
  obtain ⟨hc, hZ, hclt⟩ := hH η hη
  have hexp : P.Expand T η := D.expand_transfer_stat_from _ hcs.1 hZs hc.2 hZ hK hs hT
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩

/-- **`thm:indep`(a),(b) (known smoothness), the paper's assumptions, without absolute continuity of
whole-sequence laws.** Hypotheses of `nuis_transfer_H` (Assumptions A–B, (B2), the `C²`-in-`ϑ` clause, evenness on
`U × H`; `ass:H`(i) on `U × H'`; Assumption C at `η₀`; the grid design), `H` convex, `D ⊆ closure(int D)`; the model
realized by the stationary Gaussian field (`fieldModel`, any atoms `A'`).
(a) For `η ∈ H` the laws of the field on `D` at `(ϑ₀,η)` and `(ϑ₀,η₀)` are equivalent, and the laws of the grid data
are mutually contiguous; for every version `L` of the field log-likelihood ratio on `D`, `Lₙ(0,η) - L(η) → 0` in
`P₀`-probability.
(b) `Zₙ(η₀)` is asymptotically independent of the field on `D`: for bounded `uₙ` and bounded `𝓕_D`-measurable `V`,
`E₀[exp(i s uₙᵀZₙ(η₀)) V] - exp(-s²uₙᵀΓₙuₙ/2) E₀[V] → 0`. -/
theorem P3_thm_indep_paper_H (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) (hDint : Dd ⊆ closure (interior Dd))
    (A' : P3Atoms q r (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).N) :
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let PF := M'.fieldModel A'
    (∀ η ∈ M.H, AsymptoticStats.FieldEquiv (M'.fieldMeas M'.η0) Dd (p3FieldLaw PF (fun ω => ω) η) ∧
      P3MutContig (fun n => PF.Pn n 0 η) (fun n => PF.Pn n 0 PF.η0)) ∧
    (∀ Lc : P3Vec r → PF.Ω → ℝ, P3FieldVersion (M'.fieldMeas M'.η0) PF (fun ω => ω) Dd Lc →
      ∀ η ∈ M.H, TendstoInMeasure (PF.QM PF.η0) (fun n ω => PF.L n 0 η ω - Lc η ω) atTop 0) ∧
    (∀ (u : ℕ → P3Vec q), (∃ B, ∀ n, ‖u n‖ ≤ B) → ∀ (s : ℝ) (V : PF.Ω → ℝ),
      p3FieldMeas PF (fun ω => ω) Dd V → (∃ B, ∀ ω, |V ω| ≤ B) →
      Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * s * inner ℝ (u n) (PF.Z n PF.η0 ω)) * V ω ∂(PF.QM PF.η0)) -
        Complex.exp (-(s ^ 2 / 2 * P3qf (PF.Γn n PF.η0) (u n))) * ∫ ω, (V ω : ℂ) ∂(PF.QM PF.η0)) atTop (𝓝 0)) := by
  intro M' PF
  obtain ⟨-, -, hH⟩ := nuis_transfer_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hh0 hγd hC1 hnoise
    nobs hC2 hΓ hJ A'
  have hJ' : P3AssNJHg M' M'.Uθ M.H H' γ' CN M.fθ M.dθ dηfJ dηdJ := { hJ.toG with }
  have hequiv := P3FoldModelAB.fieldEquiv_of_NJHg hJ' hHv hDd
  have hequiv' : ∀ η ∈ M.H, AsymptoticStats.FieldEquiv (M'.fieldMeas M'.η0) Dd (p3FieldLaw PF (fun ω => ω) η) :=
    fun η hη => by rw [P3FoldModelAB.p3FieldLaw_fieldModel]; exact hequiv η hη
  have hF := M'.isFieldModel A'
  have hD : FieldDesignDense Dd (fun n => M'.toFoldCov.x n) :=
    P3FoldModelAB.fieldDesignDense_grid (M := M') hN hDint hh0 hgrid
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := P3FoldModelAB.gridEnvSys_paper (M := M') hd hh0 hγd (P3FoldModelAB.withJNorm_Δ hcD hC1) hC1
  have hB2' := toAB_B2 hB2
  have h0 := P3FoldModelAB.p3PaperHyp0L2_paper (M := M') A' (toAB_assBC2 hB) hDd hDd0 hgrid' hB2'.Aω_nonneg
    (fun η => hB2'.hf _ M.toAB.mem0 η) (fun η => hB2'.hf' _ M.toAB.mem0 η) hES
  have hcF := P3CovData.isCovModel_toModelOn M'.fieldRealization A'
  have h0F := P3CovData.paperHyp0L2_toModelOn M'.fieldRealization _ h0
  have hg := p3GaussCond0_of_repMat hcF.toP3IsCovAt h0F
  refine ⟨fun η hη => ⟨hequiv' η hη, (hH η hη).1⟩, fun Lc hver η hη => p3LkField_i_of_field hF hD hver η
    (hequiv' η hη), p3LkField_ii_seq_of_gc hF hcF.toP3IsCovAt hg (fun n => hD.subset n)⟩

end P3FoldModelABH

end MLEJets.Bridge
