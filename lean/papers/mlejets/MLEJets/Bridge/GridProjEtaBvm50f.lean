import MLEJets.Bridge.P3ProjEta50f
import MLEJets.Bridge.P3BvmRemlGridL2

/-!
# `thm:bvm` on grids (full likelihood and REML, known smoothness): any compact convex nuisance set (gap 6)

`P3_thm_bvm_H` / `P3_thm_bvm_reml_H` assume `(interior H).Nonempty`, used only for the measurability of the derivative
fields of the density of `ass:H`(i). Here, as in `GridProjEtaML50f`:

* `P3FoldModelAB.P3_thm_bvm_of_NJHg_d`, `P3FoldModelAB.P3_thm_bvm_reml_of_NJHg_d`: measurable derivative fields on
  `U × H` (`hDg`) in place of `(interior H).Nonempty`;
* **`P3FoldModelABH.P3_thm_bvm_H_conv`**, **`P3FoldModelABH.P3_thm_bvm_reml_H_conv`**: the paper-level BvM statements
  with only `Convex ℝ H` (through `P3AssNJHg.projEta`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Skeleton.LK
open AsymptoticStats (matCLM UnifQuadApproxOn)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

open P3FoldModelAB (InBox)

variable {M : P3FoldModelAB q r d} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `P3_thm_bvm_of_NJHg` with measurable derivative fields on `U × H` (`hDg`) in place of `(interior H).Nonempty`
(same proof, `_d` leaf results of `P3ProjEta50f`). Original docstring: **`thm:bvm` (full likelihood, known mean) on grids with a nuisance, model of `P3AssNJHg`**: the hypotheses of
`P3_thm_jointmle_ML_of_NJHg`; for `H₁ ⊆ H` closed nonempty (`H₁ = {η*}`: nuisance prior a point mass; `H₁ = H`: any
probability on `H`), `BvMAt` for the Gaussian experiment of the grid covariances on `Uₙ × H₁`, `Uₙ = Δₙ⁻¹(Θ-ϑ₀)`
the box: posterior of `u` asymptotically `N(Γₙ⁻¹Zₙ(η₀),Γₙ⁻¹)` in total variation in `P₀`-probability and posterior
mean `Γₙ⁻¹Zₙ + o_P(1)`, for every prior density bounded, continuous and positive at `ϑ₀`. -/
theorem P3_thm_bvm_of_NJHg_d (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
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
    (hJ : P3AssNJHg M M.Uθ H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H) (hDg : ∀ p ∈ M.Uθ ×ˢ H, ∀ v, Measurable fun ξ => DfG g p ξ v)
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
  obtain ⟨hsup, hkl, htail⟩ := l2RepN_lk_d_JHg_full_d (M := M') hJ' hHv hDg hB hCs hCsN hLM A nobs
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ H Cs A)
  obtain ⟨K, hK⟩ := p3KlZero_of_l2
    (l2RepN_repMatchesL2H (M := M') hLM (A.withL2Spec (M'.l2RepN Cs)) M'.Uθ H nobs)
    (l2RepN_allMatchesL2Hg_d hJ' hHv hDg Cs A)
    (l2RepN_regMatchesL2Hg_d hJ' hHv hDg hB hCs hCsN (A.withL2Spec (M'.l2RepN Cs))) hAll
  exact P3_bvmAt_of_cov_HS hc.covLik hAll hsup hkl htail ⟨K, hK.mono fun n hn η hη => hn η (hH1 hη)⟩


/-- `P3_thm_bvm_reml_of_NJHg` with measurable derivative fields on `U × H` (`hDg`) in place of `(interior H).Nonempty`
(same proof, `_d` leaf results of `P3ProjEta50f`). Original docstring: **`thm:bvm` for the restricted likelihood on grids with a nuisance, model of `P3AssNJHg`**: the hypotheses of
`P3_thm_reml_of_NJHg`. The REML criterion is unchanged by a mean `Xₙξ`, and for `H₁ ⊆ H` closed nonempty (nuisance
prior a point mass, `H₁ = {η*}`, or any probability on `H₁ = H`) the posterior built from it on the box `Uₙ` is, in
total variation in `P₀`-probability, asymptotically `N(Γₙ⁻¹Zₙ(η₀),Γₙ⁻¹)` (known-mean score and information), with
posterior mean `Γₙ⁻¹Zₙ + o_P(1)` (`BvMLik`). -/
theorem P3_thm_bvm_reml_of_NJHg_d (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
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
    (hJ : P3AssNJHg M M.Uθ H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H) (hDg : ∀ p ∈ M.Uθ ×ˢ H, ∀ v, Measurable fun ξ => DfG g p ξ v)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A')
    (∀ n u η (y : Fin (M.N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
    BvMLik (Ω := fun _ => P.Ω) (fun _ => P.QM P.η0) (fun n u η ω => P.Lreml n (WithLp.toLp 2 u) η ω)
      (fun n ω => (P.Z n P.η0 ω).ofLp) (fun n => P.Γn n P.η0)
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ M'.boxU lo hi n}) H1 := by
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
  exact P3_reml_bvm_l2 hc.covLik
    (l2RepN_repMatchesL2H (M := M') hLM (A'.withL2Spec (M'.l2RepN Cs)) M'.Uθ H nobs)
    (l2RepN_allMatchesL2Hg_d hJ' hHv hDg Cs A')
    (l2RepN_regMatchesL2Hg_d hJ' hHv hDg hB hCs hCsN (A'.withL2Spec (M'.l2RepN Cs)))
    hS Ac hAinj hk (fun _ _ _ _ => rfl) hAll


end P3FoldModelAB

namespace P3FoldModelABH

open P3FoldModelAB (InBox)

variable {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `P3_thm_bvm_H` for any compact convex `H` (no interior point; `P3AssNJHg.projEta`). Original docstring: **`thm:bvm` (full likelihood, known mean, no noise) on grids with a nuisance, the paper's assumptions** (those of
`P3_thm_jointmle_ML_H`): `P3_thm_bvm_of_NJHg` through `toAB`. -/
theorem P3_thm_bvm_H_conv (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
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
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H)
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
  exact P3FoldModelAB.P3_thm_bvm_of_NJHg_d (M := M.toAB) (CN := CN) hq hN A (toAB_assBC2 hB) hd
    (M.toAB_convex hJ.U_convex) hDm hDd hDd0 hDf hgrid (toAB_B2 hB2) (toAB_even heven) hlo hhi
    (fun ϑ h => hΘ ϑ h) hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD' hJ.toG.projEta hHv (hJ.toG.projEta_measD hHv) hH1 hH1c hH1n


/-- `P3_thm_bvm_reml_H` for any compact convex `H` (no interior point; `P3AssNJHg.projEta`). Original docstring: **`thm:bvm` for the restricted likelihood on grids with a nuisance, the paper's assumptions** (those of
`P3_thm_reml_H`): `P3_thm_bvm_reml_of_NJHg` through `toAB`. -/
theorem P3_thm_bvm_reml_H_conv (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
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
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ M.H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A')
    (∀ n u η (y : Fin (M.N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
    BvMLik (Ω := fun _ => P.Ω) (fun _ => P.QM P.η0) (fun n u η ω => P.Lreml n (WithLp.toLp 2 u) η ω)
      (fun n ω => (P.Z n P.η0 ω).ofLp) (fun n => P.Γn n P.η0)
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
  exact P3FoldModelAB.P3_thm_bvm_reml_of_NJHg_d (M := M.toAB) hq hN A (toAB_assBC2 hB) hd
    (M.toAB_convex hJ.U_convex) hDm hDd hDd0 hDf hgrid (toAB_B2 hB2) (toAB_even heven) hlo hhi
    (fun ϑ h => hΘ ϑ h) hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD' hJ.toG.projEta hHv (hJ.toG.projEta_measD hHv) hH1 hH1c hH1n X hX Ac hspan hk


end P3FoldModelABH

end MLEJets.Bridge
