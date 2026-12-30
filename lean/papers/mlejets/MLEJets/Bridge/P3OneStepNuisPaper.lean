import MLEJets.Bridge.P3OneStepNuisL2

/-!
# `thm:onestep`, `prop:uniform` with nuisance (known smoothness), `L²` route

`supp/part3.tex`, `thm:onestep`, `prop:uniform`: the step is computed at a fixed nuisance value `η* ∈ H`
(`η* = η₀` allowed), the data come from `P_{ϑ₀,η}`, `η ∈ H`.

* `P3FoldModelAB.rebase_ptS`, `rebase_JwU`: the rebased model reads the same densities at `η*`.
* `P3FoldModelAB.onestep_ingredients_nuis`: from the hypotheses of `P3_thm_nuislan_paper_ABG` ((H)(i) for `g` on
  `H'`, A–B on the model, Assumption C at `η₀`) and (B) at every `e ∈ H`, (B2) at `(ϑ₀,η*)`: the score part of
  `thm:lk-main`(b) at `η*` (`L2Rep.scoreUnifHS` for `l2RepN` of the model rebased at `η*`, `NuisCondEigen` at `η*`
  from `nuisCondEigen_of_repMat`, (c1) at `η*`), `InfoUnif η*` (`L2Rep.infoField_unif`), the Whittle information
  at `(θ_u,η*)` uniformly close to `Γₙ(η₀)` (`whittleCont` for the rebased model, `tendsto_nuis_Jmat_G`), and at every
  `e ∈ H` contiguity of the `n`-th marginals, `Zₙ(e) - Zₙ(η₀) → 0` under `P_{ϑ₀,e}` and `Zₙ(e) ⇒ N(0,Γ)`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

lemma rebase_ptS {η : P3Vec r} (hη : (M.ϑ0, η) ∈ M.Θ') (n : ℕ) (u : P3Vec q) :
    (M.rebase η hη).ptS n u η = M.ptS n u η := by
  have h1 : (M.rebase η hη).ηs η = η := by
    unfold P3FoldModelAB.ηs; exact ite_eq_left hη
  have h2 : M.ηs η = η := by unfold P3FoldModelAB.ηs; rw [ite_eq_left hη]
  unfold P3FoldModelAB.ptS
  rw [h1, h2]; rfl

/-- The Whittle information at `(θ_u,η*)` of the model rebased at `η*` is that of the model. -/
lemma rebase_JwU {η : P3Vec r} (hη : (M.ϑ0, η) ∈ M.Θ') (cD : ℝ) (n : ℕ) (u : P3Vec q) :
    (M.rebase η hη).JwU cD n u η = M.JwU cD n u η := by
  ext a b
  simp only [JwU, Matrix.of_apply, p3SymU, fuS, duS, rebase_ptS hη]
  rfl

variable {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **The ingredients of `thm:onestep` / `prop:uniform` with nuisance (known smoothness), `L²` route.** Hypotheses
of `P3_thm_nuislan_paper_ABG` (Ass. A–C at `η₀`, (H)(i) for `g` on `H'`), (B2) at `(ϑ₀,e)` for `e ∈ H` (`hfH`,
`hfH'`, part of (H)(ii)), `η* ∈ H`. Conclusions, for the model `P` of `thm:nuislan` (norming `Δ_h(η₀)`):
the uniform score expansion at `η*` under `P₀` (`Δ∇ℓₙ(θ_u,η*) = Zₙ(η₀) - Γₙ(η₀)u + o_P(1)` uniformly on balls),
`InfoUnif η*`, the Whittle information at `(θ_u,η*)` uniformly close to `Γₙ(η₀)`, `Γₙ(η₀) → Γ`, eigenvalue bounds
for `Γₙ(η₀)`, and for every `e ∈ H`: mutual contiguity of the `n`-th marginals at `e` and `η₀`,
`Zₙ(e) - Zₙ(η₀) → 0` under `P_{ϑ₀,e}` and `Zₙ(e) ⇒ N(0,Γ)` under `P_{ϑ₀,e}`. -/
theorem onestep_ingredients_nuis (M : P3FoldModelAB q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q r M.N) (hB : M.AssBC2) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    {ηs : P3Vec r} (hηs : ηs ∈ H) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    UnifScoreApprox (Ω := fun _ => P.Ω) (fun _ => P.QM P.η0)
      (fun n v ω => WithLp.ofLp (P.score n (WithLp.toLp 2 v) ηs ω)) (fun n ω => WithLp.ofLp (P.Z n P.η0 ω))
      (fun n => P.Γn n P.η0) ∧
    P.InfoUnif ηs ∧
    (∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P3norm (P.Δ n) (M'.JwU cD n u ηs) - P.Γn n P.η0) i j| ≤ ε) ∧
    Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, P3EigIn (P.Γn n P.η0) c C) ∧
    ∀ e ∈ H, P3MutContig (fun n => P.Pn n 0 e) (fun n => P.Pn n 0 P.η0) ∧
      TendstoInMeasure (P.QM e) (fun n ω => P.Z n e ω - P.Z n P.η0 ω) atTop 0 ∧
      TendstoInDistribution (fun n => P.Z n e) atTop id (fun _ => P.QM e)
        (ProbabilityTheory.multivariateGaussian 0 Γ) := by
  intro cD M' P
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  obtain ⟨hΓn, -, -, hL, -⟩ := P3_thm_lan_paper_AB M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde
    hgω hgω' hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hcm := M'.toFoldCov.toCovData.isCovModel_toModel
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU)
  have hc := hcm.toP3IsCovAt
  have hG := hc.isGaussian.toModel
  have hJ' : P3AssNJHg M' U H H' γ' CN g gd dηfJ dηdJ := P3AssNJHg.withJNorm hJ _
  have h0 := p3PaperHyp0L2_paperG (M := M')
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU) hB hDd hDd0 hgrid' hAω hfω hfω' hES hJ'
  have hb : ∀ e ∈ H, P.baseB e := fun e he => baseB_paper (M := M') (A.withL2Spec (M'.l2RepN (max M'.CbAB 1)))
    (M'.l2RepN (max M'.CbAB 1)) d hB hDd hDd0 hgrid' hES (hJ'.AB _ hJ'.ϑ0_mem e he) hAω (hfH e he) (hfH' e he)
  have hnu := fun e (he : e ∈ H) => p3PaperHypNuisL2_paper (M := M') (A.withL2Spec (M'.l2RepN (max M'.CbAB 1))) hB
    (fun e he => hJ'.AB _ hJ'.ϑ0_mem e he) he (hb e he)
  have hnear := fun e (he : e ∈ H) => p3GaussianNearEigen_of_repMat hc h0 (hnu e he) (hcm.identAt e)
  have hD := P3CovData.p3CovD_eq_Dw_toModel M'.toFoldCov.toCovData
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU)
  have hC := (p3GaussCond0_of_repMat hc h0).lan.h3
  -- (c1) at `η*`
  have hc1m : Tendsto (fun n => P.Γn n ηs - P.Γn n P.η0) atTop (𝓝 0) := by
    obtain ⟨gg, W, E', D', hcc⟩ := hnear ηs hηs
    obtain ⟨S, Bm, hS, hBm, hΔ⟩ := hcc.hΔinv
    exact hcc.toIsGaussianAt.info_sub_tendsto_inv hG S Bm hS hBm hΔ hC
  have hc1 : ∀ i j, Tendsto (fun n => hcm.cov.info n ηs i j - hcm.cov.info n hcm.cov.η₀ i j) atTop (𝓝 0) :=
    fun i j => by
      have h2 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hc1m i) j
      simp only [Matrix.zero_apply] at h2
      refine h2.congr fun n => ?_
      rw [Matrix.sub_apply, hcm.Γn_eq_info, hcm.Γn_eq_info]; rfl
  -- the `L²` representation at `η*`
  have hmem : (M'.ϑ0, ηs) ∈ M'.Θ' := hJ'.AB _ hJ'.ϑ0_mem ηs hηs
  have hWs : ((M'.rebase ηs hmem).l2RepN (max (M'.rebase ηs hmem).CbAB 1)).WhitensAt hcm.cov.Sig (M'.rebase ηs hmem).sqrtW := by
    have hW := l2RepN_whitens (M := M'.rebase ηs hmem) (max (M'.rebase ηs hmem).CbAB 1)
    refine fun n => ⟨(hW n).1, ?_, fun u => ?_⟩
    · have := (hW n).2.1
      change _ = (M'.rebase ηs hmem).toFoldCov.toCovData.SigU n 0 ηs at this
      rw [rebase_SigU hmem n 0] at this; exact this
    · have := (hW n).2.2 u ηs
      rw [rebase_SigU hmem n u] at this; exact this
  have hLs : ((M'.rebase ηs hmem).l2RepN (max (M'.rebase ηs hmem).CbAB 1)).LocalM :=
    l2RepN_localM ((M'.rebase ηs hmem).l2RepEnvC_localM hB hDd hDd0 hgrid' hAω (hfH ηs hηs) (hfH' ηs hηs) le_rfl hES) hΔs
  have hRs := l2RepN_reg (M := M'.rebase ηs hmem) (max (M'.rebase ηs hmem).CbAB 1)
  have hdv : hcm.cov.IsDeriv := M'.toFoldCov.toCovData.toCovData_isDeriv
  have hηE : NuisCondEigen hcm.cov ηs := nuisCondEigen_of_repMat hcm h0 hD (hnu ηs hηs)
  have hscore := p3ScoreCubeWithin_of_exper hcm hD (L2Rep.scoreUnifHS hcm.cov.isCovExper_toExper hdv hWs hLs hRs
    (fun T => l2RepN_D2r_contOn (M := M'.rebase ηs hmem) hB hΔs _ T) hηE hc1).toWithin
  have hinfo : P.InfoUnif ηs := by
    intro T' ε hε
    filter_upwards [L2Rep.infoField_unif hdv hWs hLs hRs hc1 T' ε hε] with n hn u hu i j
    rw [hcm.infoMatches n u ηs, show P.Γn n P.η0 = hcm.cov.info n hcm.cov.η₀ from hcm.Γn_eq_info n P.η0]
    exact hn u.ofLp ((norm_le_norm_toLp u.ofLp).trans (by simpa using hu)) i j
  -- Whittle information at `(θ_u,η*)`
  have hwc := whittleCont (M := M'.rebase ηs hmem) hB P rfl hcD.le hES hΔs
  have hwc' : ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ a b,
      |P3norm (P.Δ n) ((M'.whittleGrid P cD).Jw n u ηs - (M'.whittleGrid P cD).Jw n 0 ηs) a b| ≤ ε := by
    intro T ε hε
    filter_upwards [hwc T ε hε] with n hn u hu a b
    have := hn u hu a b
    change |P3norm (P.Δ n) ((M'.rebase ηs hmem).JwU cD n u ηs - (M'.rebase ηs hmem).JwU cD n 0 ηs) a b| ≤ ε at this
    rwa [rebase_JwU hmem, rebase_JwU hmem] at this
  have hWN : Tendsto (fun n => P3norm (P.Δ n) ((M'.whittleGrid P cD).Jw n 0 ηs -
      (M'.whittleGrid P cD).Jw n 0 P.η0)) atTop (𝓝 0) := by
    have h := tendsto_nuis_Jmat_G hJ hηs cD (fun n a => M'.Δ_pos n a) hES
    refine h.congr fun n => ?_
    show P3norm (M'.Δ n) ((M.rebase ηs (hJ.AB _ hJ.ϑ0_mem ηs hηs)).Jmat cD n - M.Jmat cD n) =
      P3norm (M'.Δ n) (M'.JwU cD n 0 ηs - M'.JwU cD n 0 M'.η0)
    rw [← rebase_JwU hmem, JwU_zero, show (M'.rebase ηs hmem).JwU cD n 0 ηs = (M'.rebase ηs hmem).Jmat cD n from
      JwU_zero (M := M'.rebase ηs hmem) cD n]
    rfl
  have hI0 : Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 P.η0 - (M'.whittleGrid P cD).Jw n 0 P.η0)) atTop
      (𝓝 0) := by
    have e : (fun n => P3norm (P.Δ n) (P.Info n 0 P.η0 - (M'.whittleGrid P cD).Jw n 0 P.η0)) =
        fun n => P.Γn n P.η0 - P3norm (M'.Δ n) (M.Jmat cD n) := funext fun n => by
      show P3norm (P.Δ n) (P.Info n 0 P.η0 - M'.JwU cD n 0 P.η0) = _
      rw [P3norm_sub, show P.η0 = M'.η0 from rfl, JwU_zero]; rfl
    rw [e]; simpa using hΓn.sub hC2
  have hJw := p3JwUnif_of_whittleCont (G := M'.whittleGrid P cD) (ηs := ηs) hwc' hWN hI0
  obtain ⟨c, C, hc0, hEig, -⟩ := hL.2.2.1
  refine ⟨hscore.unifScoreApprox hG, hinfo, hJw, hΓn, ⟨c, C, hc0, hEig⟩, fun e he => ?_⟩
  obtain ⟨gg, W, E', D', hcc⟩ := hnear e he
  obtain ⟨CF, hCF⟩ := hcc.htrF
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := hcc.hspec
  exact ⟨hcc.toIsGaussianAt.mutContig_of_eigen hG hc₁ hspec hCF, (hnear e he).score_sub hG,
    (P3_thm_nuislan_paper_ABG M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1
      hnoise nobs hC2 hΓ hJ he (hb e he)).2.2.2.1⟩

end P3FoldModelAB

namespace P3FoldModelABH

/-- **The ingredients of `thm:onestep` / `prop:uniform` with nuisance for the model with A–B only on `U × H`**
(`P3FoldModelABH`, read through `toAB`), from the hypotheses of `P3_thm_nuislan_paper_H` and `η* ∈ H`
(`P3FoldModelAB.onestep_ingredients_nuis` for `toAB`). -/
theorem onestep_ingredients_nuis_H (M : P3FoldModelABH q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q r M.N) (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    {ηs : P3Vec r} (hηs : ηs ∈ M.H) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.toAB.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    UnifScoreApprox (Ω := fun _ => P.Ω) (fun _ => P.QM P.η0)
      (fun n v ω => WithLp.ofLp (P.score n (WithLp.toLp 2 v) ηs ω)) (fun n ω => WithLp.ofLp (P.Z n P.η0 ω))
      (fun n => P.Γn n P.η0) ∧
    P.InfoUnif ηs ∧
    (∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P3norm (P.Δ n) (M'.JwU cD n u ηs) - P.Γn n P.η0) i j| ≤ ε) ∧
    Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, P3EigIn (P.Γn n P.η0) c C) ∧
    ∀ e ∈ M.H, P3MutContig (fun n => P.Pn n 0 e) (fun n => P.Pn n 0 P.η0) ∧
      TendstoInMeasure (P.QM e) (fun n ω => P.Z n e ω - P.Z n P.η0 ω) atTop 0 ∧
      TendstoInDistribution (fun n => P.Z n e) atTop id (fun _ => P.QM e)
        (ProbabilityTheory.multivariateGaussian 0 Γ) := by
  intro cD M' P
  have e0 : M.toAB.fθ (M.ϑ0, M.η0) = M.fθ (M.ϑ0, M.η0) := M.toAB_fθ (p := (M.ϑ0, M.η0)) M.η0_mem
  have d0 : M.toAB.dθ (M.ϑ0, M.η0) = M.dθ (M.ϑ0, M.η0) := M.toAB_dθ (p := (M.ϑ0, M.η0)) M.η0_mem
  have eH : ∀ e ∈ M.H, M.toAB.fθ (M.ϑ0, e) = M.fθ (M.ϑ0, e) := fun e he => M.toAB_fθ (p := (M.ϑ0, e)) he
  have hfω0 : ∀ η, HasFDerivAt (M.toAB.fθ (M.ϑ0, M.η0)) (f' η) η := by rw [e0]; exact hfω
  have hfω0' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.toAB.fθ (M.ϑ0, M.η0) η := by
    rw [e0]; exact hfω'
  have hfe0 : ∀ η, M.toAB.fθ (M.ϑ0, M.η0) (-η) = M.toAB.fθ (M.ϑ0, M.η0) η := by rw [e0]; exact hfe
  have hde0 : ∀ a η, M.toAB.dθ (M.ϑ0, M.η0) a (-η) = M.toAB.dθ (M.ϑ0, M.η0) a η := by rw [d0]; exact hde
  have hgω0 : ∀ a η, η ≠ 0 → HasFDerivAt (M.toAB.dθ (M.ϑ0, M.η0) a) (g' a η) η := by rw [d0]; exact hgω
  have hgω0' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.toAB.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.toAB.fθ (M.ϑ0, M.η0) η := by rw [e0]; exact hgω'
  have hfH0 : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.toAB.fθ (M.toAB.ϑ0, e)) (fH e ω) ω := fun e he => by
    show ∀ ω, HasFDerivAt (M.toAB.fθ (M.ϑ0, e)) (fH e ω) ω
    rw [eH e he]; exact hfH e he
  have hfH0' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.toAB.fθ (M.toAB.ϑ0, e) ω :=
    fun e he => by
      show ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.toAB.fθ (M.ϑ0, e) ω
      rw [eH e he]; exact hfH' e he
  exact P3FoldModelAB.onestep_ingredients_nuis M.toAB hq hN A (toAB_assBC2 hB) hd hDm hDd hDd0 hDf hgrid hAω hfω0
    hfω0' hfe0 hde0 hgω0 hgω0' hh0 hγd hC1 hnoise nobs hC2 hΓ hJ.toG hfH0 hfH0' hηs

end P3FoldModelABH

end MLEJets.Bridge
