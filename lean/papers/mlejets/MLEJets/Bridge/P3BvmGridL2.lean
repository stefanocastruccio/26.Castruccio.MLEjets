import MLEJets.Bridge.P3RemlNuisL2
import MLEJets.Bridge.MeanBvmReml

/-!
# Part 3, `thm:bvm` / `prop:bvm` on grids (full likelihood, known smoothness, no noise), `L²` route

`supp_core/remlbvm.tex`, `thm:bvm`: "Under the hypotheses of Theorem `thm:main1`(b) with Assumption `ass:ident`, let
the prior on `ϑ` have a bounded density that is continuous and positive at `ϑ₀`, and let the prior on the nuisance be
any probability measure on `H`. Then the posterior distribution of `Δₙ⁻¹(ϑ-ϑ₀)` is, in total variation and in
probability, asymptotically `N(Γₙ⁻¹Zₙ(η₀),Γₙ⁻¹)`." Proof: `thm:lk-main`(f), from the hypotheses of (d).

The conclusion is `BvMAt` for the Gaussian experiment of the grid covariances `N(0,Σₙ(u,η))` (`CovData.toExper`):
the posterior is computed from the grid data `yₙ ∈ ℝ^{Nₙ}`, under `P₀`.

* `p3KlZero_of_l2` (generic): `|𝒦ₙ(0,η)| ≤ K` on `H` from `AllHyp` and the `L²` links (`klM_zero_abs_le_of_l2`).
* `P3_bvmAt_of_cov_HS` (generic): `BvMAt C.toExper Uₙ H₁` from `AllHyp`, `P3LkSupMatWithin`, `P3LkKLMat`,
  `P3LkTailHS` and the KL bound at `u = 0` (`bvmLik_of_parts`; (d2) and the nuisance bound by
  `CovDataTail.d2_of_kl_tailHSBody`, `nuisBdd_of_tailHSBody`).
* `P3FoldModelAB.P3_thm_bvm_of_NJHg`, `P3FoldModelABH.P3_thm_bvm_H`: on the grid model, the hypotheses of
  `P3_thm_jointmle_ML_of_NJHg` / `P3_thm_jointmle_ML_H`, nuisance prior a point mass (`H₁ = {η*}`) or any probability
  on `H₁ = H`.
* **`MaternGrid.MaternParams.matern_grid_bvm`**: `thm:bvm` (full likelihood, known `ν`, no noise) on the concrete
  Matérn grid model, `1 ≤ d ≤ 3`: kept only the design and the box.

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

section Generic

variable {X : Type*} [MeasurableSpace X] {M : P3Model q r}
  {C : CovData M.N q (P3Vec r)} {R : L2Rep q (P3Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {nobs : ℕ → ℝ}

/-- **`|𝒦ₙ(0,η)| ≤ K` on `H` for Part 3, `L²` route**: from `AllHyp` ((P), (F1), (F5), (E), (N)) and the `L²` links
(`klM_zero_abs_le_of_l2`). -/
theorem p3KlZero_of_l2 (hM : P3RepMatchesL2 M nobs C R V) (hA : P3AllMatchesL2 M C R) (hR : P3RegMatchesL2 M R)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H, |C.klM n 0 η| ≤ K := by
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, -, -, h5, hE, hN, -, -⟩ := id hAll
  obtain ⟨w, C₀, d', Lη, h5', hw, hreg, hbdd, hN1, -⟩ := hR.reg calU H h5 hE hN
  have hspec : R.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  have hη₀ : C.η₀ ∈ H := hM.η₀_M ▸ hP.η0_mem
  have hRη : R.η₀ ∈ H := by rw [hM.η₀_eq]; exact hη₀
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hP.H_compact.isBounded
  have hD : ∀ η ∈ H, ‖η - R.η₀‖ ≤ Db + ‖R.η₀‖ := fun η hη =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη])
  have h0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n} :=
    (hP.calU_ball 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
  exact klM_zero_abs_le_of_l2 hM.whitens hM.η₀_eq h0 hP.H_convex hRη hD hc₁ hspec h5' hw hreg hbdd hN1

/-- **`thm:lk-main`(f) for the Part 3 Gaussian model under a given `AllHyp`** (Hilbert–Schmidt form of Step 2):
`BvMAt` for the Gaussian experiment `N(0,Σₙ(u,η))` of `C` on `Uₙ × H₁` (posterior of `u` asymptotically
`N(Γₙ⁻¹Zₙ(η₀),Γₙ⁻¹)` in total variation in `P₀`-probability, posterior mean `Γₙ⁻¹Zₙ + o_P(1)`, every admissible
prior). -/
theorem P3_bvmAt_of_cov_HS (hC : P3CovLik M C)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hsup : P3LkSupMatWithin M nobs C) (hkl : P3LkKLMat M nobs C) (htail : P3LkTailHS M nobs C)
    (hK0 : ∃ K : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H1, |C.klM n 0 η| ≤ K) :
    BvMAt C.toExper (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) H1 := by
  have hX := C.isCovExper_toExper
  obtain ⟨c, K, hc, hev, -⟩ := hAll.2.2.2.2.1
  obtain ⟨c₁, C₁, hc₁, hE1⟩ : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc hev
  have hEigC : ∀ᶠ n in atTop, ∀ x : Fin q → ℝ, c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ C.toExper.Γ n C.toExper.η₀ *ᵥ x ∧
      x ⬝ᵥ C.toExper.Γ n C.toExper.η₀ *ᵥ x ≤ C₁ * (x ⬝ᵥ x) := by
    filter_upwards [hE1] with n hn x
    have h := hn x
    rw [hC.Γ_eq n] at h
    exact h
  have hsymm : ∀ᶠ n in atTop, (C.toExper.Γ n C.toExper.η₀).IsSymm := Eventually.of_forall fun n => by
    rw [show C.toExper.Γ n C.toExper.η₀ = _ from hX.isGaussianExper.Γ_eq n]
    exact AsymptoticStats.gInfo_transpose _ n
  have hZ := bddP_score_of_cov_p23 hX (hEigC.mono fun n hn x => (hn x).2)
  obtain ⟨r', L, H₁', Hc, s, M', c', hH₁, hs⟩ := hsup calU U H H1 hAll
  have hd3 := unifQuadApproxOn_of_lkSupMatCondWithin_comp hX _ (by simp) hH₁ hs
  obtain ⟨ck, Ck, hck, hk⟩ := hkl calU U H H1 hAll
  have ht := htail calU U H H1 hAll
  have hkl' : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n,
      ∀ η ∈ H1, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u η := by
    refine ⟨ck, Ck, hck, hk.mono fun n hn u hu η hη => ?_⟩
    have h := hn (WithLp.toLp 2 u) hu η (hAll.1.H1_sub hη)
    have h2 : ck * ‖u‖ ^ 2 ≤ ck * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_toLp u) 2) hck.le
    have h' : ck * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 - Ck ≤ C.klM n u η := h
    linarith
  have hd2 := MLEJets.MeanE.CovDataTail.d2_of_kl_tailHSBody C hkl' ht
  have hU0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n :=
    (hAll.1.U_ball 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
  have hnuis := MLEJets.MeanE.CovDataTail.nuisBdd_of_tailHSBody C ht hU0 hK0
  exact bvmLik_of_parts hd3 hd2 hnuis hc₁ hsymm hEigC hZ

end Generic

namespace P3FoldModelAB

open P3FoldModelAB (InBox)

variable {M : P3FoldModelAB q r d} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`thm:bvm` (full likelihood, known mean) on grids with a nuisance, model of `P3AssNJHg`**: the hypotheses of
`P3_thm_jointmle_ML_of_NJHg`; for `H₁ ⊆ H` closed nonempty (`H₁ = {η*}`: nuisance prior a point mass; `H₁ = H`: any
probability on `H`), `BvMAt` for the Gaussian experiment of the grid covariances on `Uₙ × H₁`, `Uₙ = Δₙ⁻¹(Θ-ϑ₀)`
the box: posterior of `u` asymptotically `N(Γₙ⁻¹Zₙ(η₀),Γₙ⁻¹)` in total variation in `P₀`-probability and posterior
mean `Γₙ⁻¹Zₙ + o_P(1)`, for every prior density bounded, continuous and positive at `ϑ₀`. -/
theorem P3_thm_bvm_of_NJHg (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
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
    BvMAt M'.toFoldCov.toCovData.toCovData.toExper
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ M'.boxU lo hi n}) H1 := by
  intro M'
  let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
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
  have hP : P.HypP M'.calUΘ (M'.boxU lo hi) H H1 :=
    hypP_box_H (M := M') P rfl hconv hlo hhi hΘ hΔs hJ.H_compact hHv hJ.η0_memH hH1 hH1c hH1n
  have hF1 : P.HypF1 M'.calUΘ H := hypF1_l2Spec_H (M := M') hN (M'.nuisAtomsH M'.Uθ H A) _ d _ _ H
  have hF2 : P.HypF2 H := hypF2_l2AtomsH_HG (M := M') hJ' hB hCs A hP.calU_ball hΔs
  have hE : P.HypE M'.calUΘ H := hypE_l2AtomsH_HG (M := M') hJ' hB hCs A
  have hmem : ∀ n (u : P3Vec q), u ∈ M'.calUΘ n →
      WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp) ∈ M'.Uθ := fun n u hu => by
    show (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp), M'.η0) ∈ M'.Θ'
    rw [← M'.pt_toLp, WithLp.toLp_ofLp]; exact hu
  have hNh : P.HypN M'.calUΘ H := Eventually.of_forall fun n u hu η hη => by
    have h := nRegionH_of_mem_G hJ' (n := n) (u := u.ofLp) (hmem n u hu) hη
    exact ⟨h, h⟩
  have hK : P.HypK (M'.boxU lo hi) :=
    P3_lem_pc_K_box (M := M') (M'.l2AtomsH M'.Uθ H Cs A) { hB2 with } heven hΘ
      (fun b => ⟨(hlo b).le, (hhi b).le⟩) hDm hDd (volume_ne_zero_of_closure hDd0 hDf) hDf
      (fun n k hk => (hgrid n k).1 hk) hd hh0 hγd (withJNorm_Δ hcD hC1) hC1 hAssD
  have hbH : ∀ η ∈ H, P.baseB η := fun η hη =>
    baseB_paper (M := M') ((M'.nuisAtomsH M'.Uθ H A).withL2Spec (M'.l2RepN Cs))
      (M'.l2RepN Cs) d hB hDd hDd0 hgrid' hES (hJ.AB _ hJ.ϑ0_mem η hη) hB2.Aω_nonneg
      (hB2.hf _ (hJ.AB _ hJ.ϑ0_mem η hη)) (hB2.hf' _ (hJ.AB _ hJ.ϑ0_mem η hη))
  have hAll : P.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    ⟨hP, hF1, hF2, hL.2.1, hL.2.2.1, h5, hE, hNh, hK, hbH⟩
  obtain ⟨hsup, hkl, htail⟩ := l2RepN_lk_d_JHg_full (M := M') hJ' hHv hHi hB hCs hCsN hLM A nobs
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ H Cs A)
  obtain ⟨K, hK⟩ := p3KlZero_of_l2
    (l2RepN_repMatchesL2H (M := M') hLM (A.withL2Spec (M'.l2RepN Cs)) M'.Uθ H nobs)
    (l2RepN_allMatchesL2Hg hJ' hHv hHi Cs A)
    (l2RepN_regMatchesL2Hg hJ' hHv hHi hB hCs hCsN (A.withL2Spec (M'.l2RepN Cs))) hAll
  exact P3_bvmAt_of_cov_HS hc.covLik hAll hsup hkl htail ⟨K, hK.mono fun n hn η hη => hn η (hH1 hη)⟩

end P3FoldModelAB

namespace P3FoldModelABH

open P3FoldModelAB (InBox)

variable {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`thm:bvm` (full likelihood, known mean, no noise) on grids with a nuisance, the paper's assumptions** (those of
`P3_thm_jointmle_ML_H`): `P3_thm_bvm_of_NJHg` through `toAB`. -/
theorem P3_thm_bvm_H (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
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
    BvMAt M'.toFoldCov.toCovData.toCovData.toExper
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ M'.boxU lo hi n}) H1 := by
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
  exact P3FoldModelAB.P3_thm_bvm_of_NJHg (M := M.toAB) (CN := CN) hq hN A (toAB_assBC2 hB) hd
    (M.toAB_convex hJ.U_convex) hDm hDd hDd0 hDf hgrid (toAB_B2 hB2) (toAB_even heven) hlo hhi
    (fun ϑ h => hΘ ϑ h) hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD' hJ.toG hHv hHi hH1 hH1c hH1n

end P3FoldModelABH

namespace MaternGrid.MaternParams

variable (P : MaternParams d)

/-- **`thm:bvm` / `prop:bvm` (full likelihood, known `ν`, known mean, no noise) on the Matérn grid model
(`1 ≤ d ≤ 3`)**: every hypothesis of `P3_thm_bvm_H` on `f` is derived (as in `matern_grid_b`). With the prior on
`ϑ = log(C_νφ)` a density on the box bounded, continuous and positive at `ϑ₀`, and the prior on the range a point
mass at any `α* ∈ H` or any probability on `H`, the posterior of `u = Δₙ⁻¹(ϑ-ϑ₀)` computed from the grid data is
asymptotically `N(Zₙ(α₀), 1)` (`Γ = 1` in the limit; `Γₙ` at finite `n`) in total variation in `P₀`-probability, with
posterior mean `Γₙ⁻¹Zₙ + o_P(1)`. Kept: the design and the box. -/
theorem matern_grid_bvm (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 1 1 P.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {lo hi : Fin 1 → ℝ} (hlo : ∀ b, lo b < P.ϑ0.ofLp b) (hhi : ∀ b, P.ϑ0.ofLp b < hi b)
    (hL : P.L < lo 0) (hR : hi 0 < P.R) (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) :
    let M' := P.model.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    ∀ ηs ∈ P.model.H, ∀ H₁ ∈ ({{ηs}, P.model.H} : Set (Set (P3Vec 1))),
      BvMAt M'.toFoldCov.toCovData.toCovData.toExper
        (fun n => {u : Fin 1 → ℝ | WithLp.toLp 2 u ∈ M'.boxU lo hi n}) H₁ := by
  intro M' ηs hηs H₁ hH₁
  have hcD := cD_pos hDd0
  have hsub : H₁ ⊆ P.model.H ∧ IsClosed H₁ ∧ H₁.Nonempty := by
    rcases hH₁ with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hηs, isClosed_singleton, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨subset_rfl, Metric.isClosed_closedBall, ⟨_, P.model.η0_mem⟩⟩
  exact P3FoldModelABH.P3_thm_bvm_H (M := P.model) one_pos hN A P.assBC2H hd hDm hDd hDd0 hDf
    hgrid P.assB2 P.evenH hlo hhi (P.hΘ hL hR) hh0 (fun _ => by simp [model]) (P.hC1 hcD) rfl nobs
    (P.hC2 hcD) Matrix.PosDef.one (P.hAssD hcD) (P.assHi hd3) (convex_closedBall _ _) P.interior_H_nonempty
    hsub.1 hsub.2.1 hsub.2.2

end MaternGrid.MaternParams

end MLEJets.Bridge
