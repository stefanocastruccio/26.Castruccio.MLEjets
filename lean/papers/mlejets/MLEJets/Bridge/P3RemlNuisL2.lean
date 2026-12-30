import MLEJets.Bridge.P3RemlL2Paper
import MLEJets.Bridge.P3MaternGrid
import MLEJets.DeriveMeanE

/-!
# Part 3, `cor:reml` / `prop:reml` on grids with a nuisance (known smoothness, no noise), `L²` route

`P3_thm_mle_REML_of_NJH` (`P3RemlL2Paper.lean`) proves the REML expansion on grids with the nuisance fixed at its
true value only (`H = H₁ = {η₀}`). `cor:reml` (supplement `supp_core/remlbvm.tex`) claims it "with the nuisance fixed
or maximised jointly, under every value of `ξ`", i.e. for `H₁ = {η*}`, `η* ∈ H`, and `H₁ = H`, under every true
nuisance `η ∈ H`. This file does that, by the same route as the likelihood (`P3_thm_grid_b_paper_H`):

* `contrContig_of_p3Contig`: contiguity of the full-data Gaussian laws (measurable sets, coordinates) gives
  contiguity of the contrast laws `N(0, AᵀΣ(0,η)A)` (all sets): `contig_of_mapContig`, `MeanE.Contig.map`,
  `map_multivariateGaussian_rect`.
* `P3_reml_expand_l2_H`: `P3_reml_expand_l2` for general `H`, `H₁` (contiguity of the contrast laws at one
  `η₁ ∈ H₁`), from `p3Reml_inputs_l2` and `MeanE.expand_euclid`.
* `P3FoldModelAB.P3_thm_reml_of_NJHg`: every maximiser of the REML criterion over `Uₙ × H₁` (`H₁ ⊆ H` closed
  nonempty) satisfies `uh = Γₙ⁻¹Zₙ(η₀) + o_P(1)` and, if measurable, `⇒ N(0,Γ⁻¹)`; the criterion is unchanged by a
  mean `Xₙξ` (hypotheses of `P3_thm_jointmle_ML_of_NJHg` plus the regressors/contrasts).
* `P3FoldModelABH.P3_thm_reml_H` (through `toAB`), and **`P3FoldModelABH.P3_thm_grid_reml_paper_H`**: the REML
  counterpart of `P3_thm_grid_b_paper_H` (fixed `η* ∈ H` and joint over `H`; transfer to every true `η ∈ H` for
  statistics of the grid data by `nuis_transfer_H`).
* **`MaternGrid.MaternParams.matern_grid_reml`**: `cor:reml` (REML part, known `ν`, no noise) on the concrete Matérn
  grid model, `1 ≤ d ≤ 3`; hypotheses: the design, the box, and the regressors/contrasts.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Skeleton.LK
open AsymptoticStats (matCLM UnifQuadApproxOn)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Contiguity of the contrast laws -/

/-- **Contrast laws inherit contiguity**: if the coordinate laws of `N(0,Σₙ(0,η₁))` are contiguous to those of
`N(0,Σₙ(0,η₂))` on measurable sets, then `N(0,AₙᵀΣₙ(0,η₁)Aₙ)` is contiguous to `N(0,AₙᵀΣₙ(0,η₂)Aₙ)` (all sets). -/
theorem contrContig_of_p3Contig {m k : ℕ → ℕ} {N : Type*} (C : CovData m q N)
    (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (hAinj : ∀ n, Function.Injective (A n).mulVec) {η₁ η₂ : N}
    (h : P3Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η₁)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (C.Sig n 0 η₂)).map WithLp.ofLp)) :
    AsymptoticStats.Contig (fun n => multivariateGaussian 0 ((contrCov C A hAinj).Sig n 0 η₁))
      (fun n => multivariateGaussian 0 ((contrCov C A hAinj).Sig n 0 η₂)) := by
  have h1 : Contig (fun n => multivariateGaussian 0 (C.Sig n 0 η₁))
      (fun n => multivariateGaussian 0 (C.Sig n 0 η₂)) := contig_of_mapContig h
  have h2 := MLEJets.MeanE.Contig.map h1 (f := fun n => matCLM (A n)ᵀ)
    (fun n => (matCLM (A n)ᵀ).continuous.measurable)
  have e : ∀ η n, (multivariateGaussian 0 (C.Sig n 0 η)).map (matCLM (A n)ᵀ) =
      multivariateGaussian 0 ((contrCov C A hAinj).Sig n 0 η) := fun η n => by
    rw [AsymptoticStats.map_multivariateGaussian_rect _ _ (C.Sig_pd n 0 η).posSemidef, map_zero,
      transpose_transpose]
    rfl
  simp only [e] at h2
  exact h2

/-! ### The REML expansion with a nuisance -/

section P3RemlH

variable {k : ℕ → ℕ} {X : Type*} [MeasurableSpace X] {M : P3Model q r}
  {C : CovData M.N q (P3Vec r)} {R : L2Rep q (P3Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {nobs : ℕ → ℝ}

/-- **`thm:lk-main`(e) for REML, `L²` route, general `H`, `H₁`**: every maximiser `(ûₙ, η̂ₙ)` of the REML criterion
over `Uₙ × H₁` satisfies `ûₙ = Γₙ⁻¹Zₙ(η₀) + o_P(1)`, given the contiguity of the contrast laws at one `η₁ ∈ H₁`. -/
theorem P3_reml_expand_l2_H (hCv : P3CovLik M C) (hM : P3RepMatchesL2 M nobs C R V) (hA : P3AllMatchesL2 M C R)
    (hR : P3RegMatchesL2 M R) (hS : L2RemlSide R)
    {r₀ : ℕ} (A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ) (hAinj : ∀ n, Function.Injective (A n).mulVec)
    (hk : ∀ n, k n + r₀ = M.N n) (hLreml : P3RemlPath M C A hAinj)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    {η₁ : P3Vec r} (hη₁ : η₁ ∈ H1)
    (hcontig : AsymptoticStats.Contig (fun n => multivariateGaussian 0 ((contrCov C A hAinj).Sig n 0 η₁))
      (fun n => multivariateGaussian 0 ((contrCov C A hAinj).Sig n 0 C.η₀)))
    (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r) (hmax : M.IsMax M.Lreml U H1 uh eh) :
    M.Expand uh M.η0 := by
  have hop := remlOpCond_of_l2 hM.whitens hM.η₀_eq hM.deriv hS.loc hS.reg hS.Mm
  have hΓA : ∀ i j, Tendsto (fun n => MLEJets.RemlFin.contrInfo C A n C.η₀ i j - M.Γn n M.η0 i j)
      atTop (𝓝 0) := fun i j =>
    (MLEJets.RemlFin.contrInfo_sub_tendsto C hAinj hk hop i j).congr fun n => by rw [hCv.Γ_eq n]
  have hm := M.isAsMax_of_max hmax
  obtain ⟨hd3A, hZA, hrateA⟩ := p3Reml_inputs_l2 hCv hM hA hR hS A hAinj hk hLreml hAll hη₁
    (by rw [← hCv.η₀_eq]; exact hcontig) hm
  obtain ⟨c, K, hc0, hev, -⟩ := hAll.2.2.2.2.1
  exact MLEJets.MeanE.expand_euclid (M.QM M.η0) M.η0 hAll.1.U_ball hm hd3A hZA hrateA
    (Eventually.of_forall fun n => MLEJets.RemlFin.contrInfo_isSymm C A n C.η₀)
    (MLEJets.MeanE.eigBdd_of_euclid hc0 hev) hΓA (hCv.convP_remlScore_sub hAinj hk hop)

end P3RemlH

namespace P3FoldModelAB

open P3FoldModelAB (InBox)

variable {M : P3FoldModelAB q r d} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`cor:reml` (REML part) on grids with a nuisance, product-space realization, model of `P3AssNJHg`**: the
hypotheses of `P3_thm_jointmle_ML_of_NJHg`, plus `r₀` linearly independent regressors `Xₙ` and contrasts `Aₙ`
(`kₙ + r₀ = Nₙ` columns) spanning `{v : Xₙᵀv = 0}`. The REML criterion is unchanged by a mean `Xₙξ`, and every exact
maximiser `(uh, eh)` of it over `Uₙ × H₁` (`H₁ ⊆ H` closed nonempty: nuisance fixed, `H₁ = {η*}`, or maximised
jointly, `H₁ = H`) satisfies `uh = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀` and, when measurable, `uh ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_reml_of_NJHg (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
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
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A')
    (∀ n u η (y : Fin (M.N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax P.Lreml (M'.boxU lo hi) H1 uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro M' A' P
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n =>
    contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  refine ⟨fun n u η y ξ => P3Atoms.withReml_shift A _ Ac hAinj X hspan n u η y ξ, ?_⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  have hfω := fun η => hB2.hf _ M.mem0 η
  have hfω' := fun η => hB2.hf' _ M.mem0 η
  obtain ⟨hΓn0, -, -, -, -, -, -, hclt0⟩ := P3_thm_lan_paper_AB M hq hN (M'.nuisAtomsH M'.Uθ H A') hB hd hDm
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
  obtain ⟨hL, h5, -⟩ := P3CovData.l2Local_of_localM ((M'.nuisAtomsH M'.Uθ H A').withL2Spec (M'.l2RepN Cs)) rfl
    hnoise (l2RepN_whitens _) hLM (l2RepN_reg _)
    (fun n a => (measurable_const.mul (measurable_const.mul (M'.measurable_l2Env M'.γ n a))).aestronglyMeasurable)
    h5R nobs hΓ hΓn
  have hP : P.HypP M'.calUΘ (M'.boxU lo hi) H H1 :=
    hypP_box_H (M := M') P rfl hconv hlo hhi hΘ hΔs hJ.H_compact hHv hJ.η0_memH hH1 hH1c hH1n
  have hF1 : P.HypF1 M'.calUΘ H := hypF1_l2Spec_H (M := M') hN (M'.nuisAtomsH M'.Uθ H A') _ d _ _ H
  have hF2 : P.HypF2 H := hypF2_l2AtomsH_HG (M := M') hJ' hB hCs A' hP.calU_ball hΔs
  have hE : P.HypE M'.calUΘ H := hypE_l2AtomsH_HG (M := M') hJ' hB hCs A'
  have hmem : ∀ n (u : P3Vec q), u ∈ M'.calUΘ n →
      WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp) ∈ M'.Uθ := fun n u hu => by
    show (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp), M'.η0) ∈ M'.Θ'
    rw [← M'.pt_toLp, WithLp.toLp_ofLp]; exact hu
  have hNh : P.HypN M'.calUΘ H := Eventually.of_forall fun n u hu η hη => by
    have h := nRegionH_of_mem_G hJ' (n := n) (u := u.ofLp) (hmem n u hu) hη
    exact ⟨h, h⟩
  have hK : P.HypK (M'.boxU lo hi) :=
    P3_lem_pc_K_box (M := M') (M'.l2AtomsH M'.Uθ H Cs A') { hB2 with } heven hΘ
      (fun b => ⟨(hlo b).le, (hhi b).le⟩) hDm hDd (volume_ne_zero_of_closure hDd0 hDf) hDf
      (fun n k hk => (hgrid n k).1 hk) hd hh0 hγd (withJNorm_Δ hcD hC1) hC1 hAssD
  have hbH : ∀ η ∈ H, P.baseB η := fun η hη =>
    baseB_paper (M := M') ((M'.nuisAtomsH M'.Uθ H A').withL2Spec (M'.l2RepN Cs))
      (M'.l2RepN Cs) d hB hDd hDd0 hgrid' hES (hJ.AB _ hJ.ϑ0_mem η hη) hB2.Aω_nonneg
      (hB2.hf _ (hJ.AB _ hJ.ϑ0_mem η hη)) (hB2.hf' _ (hJ.AB _ hJ.ϑ0_mem η hη))
  have hAll : P.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    ⟨hP, hF1, hF2, hL.2.1, hL.2.2.1, h5, hE, hNh, hK, hbH⟩
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ H Cs A')
  have hS := l2RepN_remlSide (M := M') hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' hΔs hLM
  intro uh eh hmax
  obtain ⟨η₁, hη₁⟩ := hH1n
  have hcf := contig_l2AtomsH_HG (M := M') hJ' hHv Cs A' h5 hNh (hH1 hη₁)
  have hexp := P3_reml_expand_l2_H hc.covLik
    (l2RepN_repMatchesL2H (M := M') hLM (A'.withL2Spec (M'.l2RepN Cs)) M'.Uθ H nobs)
    (l2RepN_allMatchesL2Hg hJ' hHv hHi Cs A')
    (l2RepN_regMatchesL2Hg hJ' hHv hHi hB hCs hCsN (A'.withL2Spec (M'.l2RepN Cs)))
    hS Ac hAinj hk (fun _ _ _ _ => rfl) hAll hη₁ (contrContig_of_p3Contig _ Ac hAinj hcf) uh eh hmax
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩

end P3FoldModelAB

namespace P3FoldModelABH

open P3FoldModelAB (InBox)

variable {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`cor:reml` (REML part) on grids with a nuisance, product-space realization, the paper's assumptions**
(those of `P3_thm_jointmle_ML_H`) plus the regressors/contrasts: `P3_thm_reml_of_NJHg` through `toAB`. -/
theorem P3_thm_reml_H (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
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
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ M.H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A')
    (∀ n u η (y : Fin (M.N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax P.Lreml (M'.boxU lo hi) H1 uh eh →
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
  exact P3FoldModelAB.P3_thm_reml_of_NJHg (M := M.toAB) hq hN A (toAB_assBC2 hB) hd
    (M.toAB_convex hJ.U_convex) hDm hDd hDd0 hDf hgrid (toAB_B2 hB2) (toAB_even heven) hlo hhi
    (fun ϑ h => hΘ ϑ h) hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD' hJ.toG hHv hHi hH1 hH1c hH1n X hX Ac hspan hk

/-- **`cor:reml` / `prop:reml` (REML part, known smoothness, no noise) on grids with a nuisance, the paper's
assumptions, without absolute continuity of whole-sequence laws** (REML counterpart of `P3_thm_grid_b_paper_H`).
Hypotheses of `P3_thm_grid_b_paper_H` plus `r₀` linearly independent regressors `Xₙ` and contrasts `Aₙ`
(`kₙ + r₀ = Nₙ`) spanning `{v : Xₙᵀv = 0}`.
0. The REML criterion is unchanged by a mean `Xₙξ` (so everything below holds under every `ξ`).
1. For every `η* ∈ H`, every maximiser `uh` of the REML criterion over `Uₙ × {η*}` computed from the grid data
   satisfies, for every `η ∈ H`, `uh = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and, when measurable, `⇒ N(0,Γ⁻¹)`.
2. Every joint maximiser over `Uₙ × H` satisfies the same under `P₀`, and, if computed from the grid data, under
   every `P_{ϑ₀,η}`, `η ∈ H`. -/
theorem P3_thm_grid_reml_paper_H (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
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
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A')
    (∀ n u η (y : Fin (M.N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
    (∀ ηs ∈ M.H, ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax P.Lreml (M'.boxU lo hi) {ηs} uh eh →
      M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, P.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (P.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax P.Lreml (M'.boxU lo hi) M.H uh eh →
      (P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, P.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (P.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)))) := by
  intro M' A' P
  obtain ⟨hΓn, ⟨K, hK⟩, hH⟩ := P3FoldModelABH.nuis_transfer_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hh0
    hγd hC1 hnoise nobs hC2 hΓ hJ (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A')
  have tr : ∀ uh : ℕ → P.Ω → P3Vec q, P.Expand uh P.η0 → M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, P.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (P.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
    intro uh hexp0 hs η hη
    obtain ⟨hc, hZ, hclt⟩ := hH η hη
    have hexp : P.Expand uh η := M'.toFoldCov.toCovData.expand_transfer_stat _ hc.2 hZ hK hs hexp0
    exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩
  have R := fun (H1 : Set (P3Vec r)) (hH1 : H1 ⊆ M.H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty) =>
    P3_thm_reml_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD
      hJ hHv hHi hH1 hH1c hH1n X hX Ac hspan hk
  refine ⟨(R M.H le_rfl hJ.H_compact.isClosed ⟨_, M.η0_mem⟩).1, fun ηs hηs uh eh hmax hs => ?_,
    fun uh eh hmax => ?_⟩
  · have h1 := (R {ηs} (by simpa using hηs) isClosed_singleton (Set.singleton_nonempty ηs)).2 uh eh hmax
    exact tr uh h1.1 hs
  · have h1 := (R M.H le_rfl hJ.H_compact.isClosed ⟨_, M.η0_mem⟩).2 uh eh hmax
    exact ⟨h1, fun hs => tr uh h1.1 hs⟩

end P3FoldModelABH

namespace MaternGrid.MaternParams

variable (P : MaternParams d)

/-- **`cor:reml` / `prop:reml` (REML part, known `ν`, no noise) on the Matérn grid model (`1 ≤ d ≤ 3`)**: every
hypothesis of `P3_thm_grid_reml_paper_H` on `f` is derived (as in `matern_grid_b`; `Γ = 1`). For `r₀` linearly
independent regressors `Xₙ` and contrasts `Aₙ` spanning `{v : Xₙᵀv = 0}`: the REML criterion does not see a mean
`Xₙξ`; with the range fixed at any `α* ∈ H` or maximised jointly over `H`, the REML estimator of `ϑ = log(C_νφ)` on
the box satisfies the efficient expansion and `ûₙ ⇒ N(0,1)` under every true range `α ∈ H` (for the fixed-range
maximiser, and for the joint one under every `α ≠ α₀`, when it is a statistic of the grid data). Kept: the design,
the box, the regressors/contrasts. -/
theorem matern_grid_reml (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 1 1 P.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {lo hi : Fin 1 → ℝ} (hlo : ∀ b, lo b < P.ϑ0.ofLp b) (hhi : ∀ b, P.ϑ0.ofLp b < hi b)
    (hL : P.L < lo 0) (hR : hi 0 < P.R) (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (P.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (P.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = P.N n) :
    let M := P.model
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN P.CN)) A')
    (∀ n u η (y : Fin (P.N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
    (∀ ηs ∈ M.H, ∀ (uh : ℕ → Pm.Ω → P3Vec 1) (eh : ℕ → Pm.Ω → P3Vec 1),
      Pm.IsMax Pm.Lreml (M'.boxU lo hi) {ηs} uh eh → M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pm.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM η)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
    (∀ (uh : ℕ → Pm.Ω → P3Vec 1) (eh : ℕ → Pm.Ω → P3Vec 1), Pm.IsMax Pm.Lreml (M'.boxU lo hi) M.H uh eh →
      (Pm.Expand uh Pm.η0 ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM Pm.η0)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pm.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM η)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))))) := by
  have hcD := cD_pos hDd0
  have h := P3FoldModelABH.P3_thm_grid_reml_paper_H (M := P.model) one_pos hN A P.assBC2H hd hDm hDd hDd0 hDf
    hgrid P.assB2 P.evenH hlo hhi (P.hΘ hL hR) hh0 (fun _ => by simp [model]) (P.hC1 hcD) rfl nobs
    (P.hC2 hcD) Matrix.PosDef.one (P.hAssD hcD) (P.assHi hd3) (convex_closedBall _ _) P.interior_H_nonempty
    X hX Ac hspan hk
  simp only [inv_one] at h
  exact h

end MaternGrid.MaternParams

end MLEJets.Bridge
