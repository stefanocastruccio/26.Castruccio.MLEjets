import MLEJets.Bridge.P3RegL2NJHgMeas50e
import MLEJets.Bridge.GridPaperFML

/-!
# `thm:grid`, known smoothness, maximum likelihood: a single-point nuisance set (review gap 6)

The known-`ν` ML clauses (`P3_thm_jointmle_ML_H`, `P3_thm_grid_b_paper_H`, `grid_paper_F_known_ML`) assume
`(interior H).Nonempty`, used only for the measurability of the derivative fields of the density `g` of `ass:H`(i)
(`measurable_DfG_apply`). Here:

* `P3AssNJHg.constEta`: for `H = {η₀}`, the density `g'(ϑ,e) = g(ϑ,η₀)` (constant in `e`) satisfies `P3AssNJHg` with
  the same constants (zero `η`-derivatives), and `P3AssNJHg.constEta_meas`: it is measurable on `U × H'` (it is
  `f_{ϑ,η₀}` there).
* `P3_thm_jointmle_ML_of_NJHg_m`: `P3_thm_jointmle_ML_of_NJHg` with measurability of `g` on `U × H'` in place of
  `(interior H).Nonempty` (`l2RepN_lk_d_JHg_full_m`).
* **`P3_thm_jointmle_ML_H_gen`**, **`P3_thm_grid_b_paper_H_gen`**, **`grid_paper_F_known_ML_gen`**: the three
  statements with `(interior H).Nonempty ∨ H = {η₀}` in place of `(interior H).Nonempty` (same conclusions).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

open P3FoldModelAB (InBox)

variable {M : P3FoldModelAB q r d} {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **The density frozen at `η₀`**: for `H = {η₀}`, `g'(ϑ,e) = g(ϑ,η₀)` satisfies `P3AssNJHg` on `U × H'` with the
same constants and zero `η`-derivatives. -/
theorem _root_.MLEJets.Bridge.P3AssNJHg.constEta (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) (hH : H = {M.η0}) :
    P3AssNJHg M U H H' γ' CN (fun p => g (p.1, M.η0)) (fun p => gd (p.1, M.η0)) (fun _ _ => 0)
      (fun _ _ _ => 0) where
  isOpen := hJ.isOpen
  convex := hJ.convex
  γ'_gt := hJ.γ'_gt
  CN_nonneg := hJ.CN_nonneg
  U_open := hJ.U_open
  U_convex := hJ.U_convex
  ϑ0_mem := hJ.ϑ0_mem
  H_compact := hJ.H_compact
  H_sub := hJ.H_sub
  η0_memH := hJ.η0_memH
  pos θ hθ e he ω := hJ.pos θ hθ M.η0 (hJ.H_sub hJ.η0_memH) ω
  C2 ω := by
    have hmap : Set.MapsTo (fun p : P3Vec q × P3Vec r => (p.1, M.η0)) (U ×ˢ H') (U ×ˢ H') :=
      fun p hp => ⟨hp.1, hJ.H_sub hJ.η0_memH⟩
    exact (hJ.C2 ω).comp (contDiff_fst.prodMk contDiff_const).contDiffOn hmap
  hasDeriv_a θ hθ e he a ω := by
    refine (hJ.hasDeriv_a θ hθ M.η0 (hJ.H_sub hJ.η0_memH) a ω).congr_of_eventuallyEq
      (Eventually.of_forall fun τ => ?_)
    simp only [Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero]
  hasDeriv_fJ θ hθ e he ω := hasFDerivAt_const (g (θ, M.η0) ω) e
  hasDeriv_dJ θ hθ e he a ω := hasFDerivAt_const (gd (θ, M.η0) a ω) e
  bd_fJ θ hθ e he ω := by
    rw [norm_zero]
    exact mul_nonneg (mul_nonneg hJ.CN_nonneg (Real.rpow_nonneg (by positivity) _))
      (hJ.pos θ hθ M.η0 (hJ.H_sub hJ.η0_memH) ω).le
  bd_dJ θ hθ e he a ω := by
    rw [norm_zero]
    exact mul_nonneg (mul_nonneg hJ.CN_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _))) (hJ.pos θ hθ M.η0 (hJ.H_sub hJ.η0_memH) ω).le
  AB := hJ.AB
  agree_f θ hθ e he := by
    have he' : e = M.η0 := by rw [hH] at he; exact he
    subst he'
    exact hJ.agree_f θ hθ _ hJ.η0_memH
  agree_d θ hθ e he := by
    have he' : e = M.η0 := by rw [hH] at he; exact he
    subst he'
    exact hJ.agree_d θ hθ _ hJ.η0_memH

/-- The frozen density is measurable on `U × H'`. -/
theorem _root_.MLEJets.Bridge.P3AssNJHg.constEta_meas (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) (hH : H = {M.η0}) :
    ∀ θ ∈ U, ∀ e ∈ H', Measurable ((fun p : P3Vec q × P3Vec r => g (p.1, M.η0)) (θ, e)) := by
  intro θ hθ e he
  show Measurable (g (θ, M.η0))
  rw [hJ.agree_f θ hθ M.η0 hJ.η0_memH]
  exact M.fθ_meas _ (hJ.AB _ hθ _ hJ.η0_memH)

/-- **`P3_thm_jointmle_ML_of_NJHg` with measurability of `g` on `U × H'` in place of an interior point of `H`**
(proof: that of `P3_thm_jointmle_ML_of_NJHg` with `l2RepN_lk_d_JHg_full_m`). Original docstring:
**`thm:jointmle`(a), expansion part, on the product-space realization, for the model of `P3AssNJHg`**
(Assumption (H)(i) for a density `g` on `U × H'` agreeing with the model on `U × H`; `H` compact convex with
nonempty interior): `P3_thm_jointmle_ML_of_NJH` with the `_HG` leaf results of `P3JointMleH`. Every exact
maximiser `(uh, eh)` of the likelihood over `Uₙ × H₁` (`H₁ ⊆ H` closed nonempty) satisfies
`uh = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀` and, when measurable, `uh ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_jointmle_ML_of_NJHg_m (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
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
    (hJ : P3AssNJHg M M.Uθ H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H)
    (hgm : ∀ θ ∈ M.Uθ, ∀ e ∈ H', Measurable (g (θ, e)))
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
  obtain ⟨hsup, hkl, htail⟩ := l2RepN_lk_d_JHg_full_m (M := M') hJ' hHv hgm hB hCs hCsN hLM A nobs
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

/-- **`P3_thm_jointmle_ML_H` with a single-point nuisance set allowed**: `(interior H).Nonempty` replaced by
`(interior H).Nonempty ∨ H = {η₀}` (single point: `P3AssNJHg.constEta` and `P3_thm_jointmle_ML_of_NJHg_m`).
Original docstring: **`thm:jointmle`(a), expansion part, on the product-space realization, the paper's assumptions** (those of
`P3_thm_jointmle_paper_H`, without the density condition on `D`): every exact maximiser `(uh, eh)` of the likelihood
over `Uₙ × H₁` (`H₁ ⊆ H` closed nonempty) satisfies `uh = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀` and, when measurable,
`uh ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_jointmle_ML_H_gen (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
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
    (hHi : (interior M.H).Nonempty ∨ M.H = {M.η0})
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ M.H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty) :
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A)
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax P.L (M'.boxU lo hi) H1 uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  rcases hHi with hHi | hHs
  · exact P3_thm_jointmle_ML_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise nobs
      hC2 hΓ hAssD hJ hHv hHi hH1 hH1c hH1n
  · have hAssD' : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
        InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
        c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
          (foldE (M.h n) (M.toAB.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
            foldE (M.h n) (M.toAB.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2 := by
      obtain ⟨c, C, hc, hev⟩ := hAssD
      refine ⟨c, C, hc, hev.mono fun n hn u hu => ?_⟩
      rw [M.toAB_fθ (p := (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0) M.η0_mem,
        M.toAB_fθ (p := (M.ϑ0, M.η0)) M.η0_mem]
      exact hn u hu
    exact P3FoldModelAB.P3_thm_jointmle_ML_of_NJHg_m (M := M.toAB) hq hN A (toAB_assBC2 hB) hd
      (M.toAB_convex hJ.U_convex) hDm hDd hDd0 hDf hgrid (toAB_B2 hB2) (toAB_even heven) hlo hhi
      (fun ϑ h => hΘ ϑ h) hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD' (hJ.toG.constEta hHs) hHv (hJ.toG.constEta_meas hHs) hH1 hH1c hH1n

/-- **`P3_thm_grid_b_paper_H` with a single-point nuisance set allowed** (`(interior H).Nonempty ∨ H = {η₀}`).
Original docstring: **`thm:grid`(b) (known smoothness, with nuisance; `cor:adaptive`(c)), the paper's assumptions, without
absolute continuity of whole-sequence laws.** Hypotheses of `P3_thm_jointmle_paper_H` (Assumptions A–B, (B2), the
`C²`-in-`ϑ` clause, evenness on `U × H`; `ass:H`(i) on `U × H'`; Assumptions C, D at `η₀`; `Θ` a box in `U` with `ϑ₀`
interior; `H` convex with nonempty interior; the grid design), on the product-space realization of the grid data.
1. For every `η* ∈ H`, every maximiser `uh` of the likelihood over `Uₙ × {η*}` (nuisance fixed at `η*`) computed
   from the grid data satisfies, for every `η ∈ H`, `uh = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and, when measurable,
   `uh ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}`.
2. Every joint maximiser over `Uₙ × H` satisfies the same under `P₀`, and, if computed from the grid data, under
   every `P_{ϑ₀,η}`, `η ∈ H`. -/
theorem P3_thm_grid_b_paper_H_gen (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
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
    (hHi : (interior M.H).Nonempty ∨ M.H = {M.η0}) :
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
  · have h1 := P3_thm_jointmle_ML_H_gen hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise
      nobs hC2 hΓ hAssD hJ hHv hHi (H1 := {ηs}) (by simpa using hηs) isClosed_singleton (Set.singleton_nonempty ηs) uh eh hmax
    exact tr uh h1.1 hs
  · have h1 := P3_thm_jointmle_ML_H_gen hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise
      nobs hC2 hΓ hAssD hJ hHv hHi (H1 := M.H) le_rfl hJ.H_compact.isClosed ⟨_, M.η0_mem⟩ uh eh hmax
    exact ⟨h1, fun hs => tr uh h1.1 hs⟩

/-- **`grid_paper_F_known_ML` with a single-point nuisance set allowed** (`(interior H).Nonempty ∨ H = {η₀}`;
review gap 6). Original docstring: **Main-text `thm:grid`, known smoothness, with maximum likelihood** ("Theorems `thm:efficiency` and `thm:main1`
apply"), general `P3FoldModelABH`. Hypotheses of `P3_thm_grid_b_paper_H`. Conclusions: (a) for every `η ∈ H`,
`Δ{Ĩ_h(η) - Ĩ_h(η₀)}Δ → 0`, `Δ{I_h(η) - Ĩ_h(η₀)}Δ → 0`; the minimax bound at every `η ∈ H`; (b) the one-step
estimator at any `η* ∈ H` from any pilot `O_P(1)` is efficient under every `η ∈ H`; (ML) every maximiser of the
likelihood over `Uₙ × {η*}` (`η* ∈ H`) computed from the grid data, and every joint maximiser over `Uₙ × H`, satisfies
`ûₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` and `ûₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}` (joint: under `P₀`, and under every `η ∈ H` when computed
from the grid data). -/
theorem grid_paper_F_known_ML_gen (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, P3FoldModelAB.InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      P3FoldModelAB.InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H)
    (hHi : (interior M.H).Nonempty ∨ M.H = {M.η0}) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.toAB.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    let Pl := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A)
    -- (a) information
    (∀ η, ∀ hη : η ∈ M.H,
      Tendsto (fun n => P3norm (P.Δ n) ((M.toAB.rebase η (show (M.ϑ0, η) ∈ M.toAB.Θ' from M.ϑ0_mem)).Jmat cD n -
        M.toAB.Jmat cD n)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 η - M.toAB.Jmat cD n)) atTop (𝓝 0)) ∧
    -- no estimator does better
    (∀ η ∈ M.H, LamMinimaxAt M'.toFoldCov.toCovData.covData.toExper η ∧
      Tendsto (fun n => M'.toFoldCov.toCovData.covData.toExper.Γ n η) atTop (𝓝 Γ)) ∧
    -- (b) the one-step estimator
    (∀ ηs ∈ M.H, ∀ (ut : ℕ → P.Ω → P3Vec q) (Ihat : ℕ → P.Ω → Matrix (Fin q) (Fin q) ℝ) (T : ℕ → P.Ω → P3Vec q),
      P3OP (P.QM P.η0) ut → M'.toFoldCov.toCovData.IsStageStat ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) ηs)) →
      P.IsOneStep ηs M'.calUΘ ut Ihat T →
      ∀ η ∈ M.H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    -- maximum likelihood, nuisance fixed at `η* ∈ H`
    (∀ ηs ∈ M.H, ∀ (uh : ℕ → Pl.Ω → P3Vec q) (eh : ℕ → Pl.Ω → P3Vec r), Pl.IsMax Pl.L (M'.boxU lo hi) {ηs} uh eh →
      M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pl.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pl.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pl.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    -- maximum likelihood, joint over `U × H`
    (∀ (uh : ℕ → Pl.Ω → P3Vec q) (eh : ℕ → Pl.Ω → P3Vec r), Pl.IsMax Pl.L (M'.boxU lo hi) M.H uh eh →
      (Pl.Expand uh Pl.η0 ∧ ((∀ n, AEMeasurable (uh n) (Pl.QM Pl.η0)) →
        TendstoInDistribution uh atTop id (fun _ => Pl.QM Pl.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pl.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pl.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pl.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)))) := by
  intro cD M' P Pl
  have hm0 : (M.ϑ0, M.η0) ∈ M.U ×ˢ M.H := ⟨M.ϑ0_mem, M.η0_mem⟩
  have hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η := fun a η => by
    have h := P3FoldModelAB.dθ_even (M := M.toAB) (toAB_even heven) (p := (M.ϑ0, M.η0)) M.ϑ0_mem a η
    rwa [M.toAB_dθ (p := (M.ϑ0, M.η0)) M.η0_mem] at h
  have K := grid_paper_F_known M hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2.Aω_nonneg (fun η => hB2.hf _ hm0 η)
    (fun η => hB2.hf' _ hm0 η) (heven _ hm0) hde (fun a η _ => hB2.hd _ hm0 a η) (fun a η _ => hB2.hd' _ hm0 a η)
    hh0 hγd hC1 hnoise nobs hC2 hΓ hJ (fH := fun e ω => f' (M.ϑ0, e) ω)
    (fun e he ω => hB2.hf _ ⟨M.ϑ0_mem, he⟩ ω) (fun e he ω => hB2.hf' _ ⟨M.ϑ0_mem, he⟩ ω)
  have G := P3_thm_grid_b_paper_H_gen hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise
    nobs hC2 hΓ hAssD hJ hHv hHi
  exact ⟨K.1, K.2.1, K.2.2, G.1, G.2⟩

end P3FoldModelABH

end MLEJets.Bridge
