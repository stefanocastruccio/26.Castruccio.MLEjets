import MLEJets.Bridge.P3L2NuisJ
import MLEJets.Bridge.P3NuisEndG

/-!
# `thm:nuislan` on the folded model with (H)(i) for `g` on `H'` and the model read only on `H`

The `P3AssN` versions (`repMatConcl_of_paper`, `p3PaperHyp0L2_paperN`, `P3_thm_nuislan_paper_AB`, `nuis_sym_bound`,
`tendsto_nuis_Jmat`) put `{ϑ₀} × H'` inside the open `Θ'` of the model, so Assumptions A–B are required at nuisance
values outside `H`. Here the nuisance hypothesis is `P3AssNJHg` (`ass:H`(i) for a density `g` on `U × H'`, equal to
the model on `U × H ⊆ Θ'`), the nuisance set of the matrix conclusions is `H`, and (N) enters only through its
endpoint form `HN1end` (`l2RepN_hN1end_G`: mean value inequality for `g` along `[η₀,η] ⊆ H'`, the model read at
`η₀, η ∈ H`):

* `repMatConcl_of_paper_G`, `p3PaperHyp0L2_paperG`;
* `P3_thm_nuislan_paper_ABG`: `thm:nuislan` (a) second display, (b), (c) at `η ∈ H`, given (B) at `η`;
* `nuis_sym_bound_G`, `tendsto_nuis_Jmat_G`: (a) first display.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d} {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `P3AssNJHg` does not involve the norming, so it carries over to `withJNorm`. -/
lemma P3AssNJHg.withJNorm (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) (c : ℝ) :
    P3AssNJHg (M.withJNorm c) U H H' γ' CN g gd dηfJ dηdJ where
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
  pos := hJ.pos
  C2 := hJ.C2
  hasDeriv_a := hJ.hasDeriv_a
  hasDeriv_fJ := hJ.hasDeriv_fJ
  hasDeriv_dJ := hJ.hasDeriv_dJ
  bd_fJ := hJ.bd_fJ
  bd_dJ := hJ.bd_dJ
  AB := hJ.AB
  agree_f := hJ.agree_f
  agree_d := hJ.agree_d

/-- **`RepMatConcl` on `H`, (H)(i) for `g` on `H'`** (as `repMatConcl_of_paper`, with `P3AssNJHg` in place of
`P3AssN`): the matrix-level conclusions of `thm:lk-main`(a) and (c) at every `η ∈ H` (`L2Rep.repMatConclE` for
`l2RepN C_s`, `C_s ≥ C_NC₁/c'·e^{C_N sup_H|η-η₀|}`, (N) in the endpoint form `l2RepN_hN1end_G`). -/
theorem repMatConcl_of_paper_G (hB : M.AssBC2) {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => M.Δ n a) Aex)
    (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) :
    RepMatConcl (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ 1).E (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ 1).D
      (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ 1).Eeta (M.l2RepEnv M.DrC M.D2rC M.Δ M.γ 1).Beta H := by
  obtain ⟨Dm, hDm⟩ := hJ.H_compact.isBounded.subset_closedBall M.η0
  set Cs := max (max M.CbAB 1) (M.KN CN * exp (CN * Dm))
  have hCs1 : max M.CbAB 1 ≤ Cs := le_max_left _ _
  have hKN : 0 ≤ M.KN CN := mul_nonneg hJ.CN_nonneg (div_nonneg M.foldOneConst_pos.le
    (by unfold cS; have := M.hAB.c_pos; positivity))
  have hCs2 : ∀ η ∈ H, M.KN CN * exp (CN * ‖η - M.η0‖) ≤ Cs := fun η hη => by
    refine le_trans ?_ (le_max_right _ _)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hJ.CN_nonneg)) hKN
    rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 (hDm hη)
  have hL : (M.l2RepN Cs).LocalM :=
    l2RepN_localM (M.l2RepEnvC_localM hB hDd hDd0 hgrid hAω hfω hfω' hCs1 hES) (Δ_small hES)
  have hR := l2RepN_reg (M := M) Cs
  obtain ⟨C₀, h5⟩ := l2RepN_hF5 hDd hDd0 hgrid hAω hfω hfω' Cs
  have hC : ∀ η ∈ H, (M.l2RepN Cs).HypCMe (wN γ') C₀ d η := fun η hη =>
    ⟨hL, hR, l2RepN_regC Cs η, h5, l2RepN_hW hJ.γ'_gt Cs, l2RepN_hSpec Cs η, l2RepN_hN1end_G hJ hη (hCs2 η hη)⟩
  exact L2Rep.repMatConclE (M.l2RepN Cs) hL hR hC

/-- **`P3PaperHyp0L2` on `H`** for the folded model, (H)(i) for `g` on `H'` (`repMatConcl_of_paper_G`). -/
theorem p3PaperHyp0L2_paperG (A : P3Atoms q r M.N) (hB : M.AssBC2) {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => M.Δ n a) Aex)
    (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) :
    P3PaperHyp0L2 (M.toFoldCov.toCovData.toModel A) (fun n u => M.toFoldCov.toCovData.Sig n u M.η0)
      (fun n a => M.toFoldCov.toCovData.dSig n M.η0 a) (M.l2RepN (max M.CbAB 1)).E (M.l2RepN (max M.CbAB 1)).D
      (M.l2RepN (max M.CbAB 1)).Eeta (M.l2RepN (max M.CbAB 1)).Beta H M.sqrtW :=
  { p3PaperHyp0L2_paper A hB hDd hDd0 hgrid hAω hfω hfω' hES with
    concl := repMatConcl_of_paper_G hB hDd hDd0 hgrid hAω hfω hfω' hES hJ }

/-- **`thm:nuislan`(a) second display, (b), (c) at `η ∈ H`** for the folded model, `L²` route (known smoothness):
the hypotheses of `P3_thm_lan_paper_AB` (Ass. A–C, `AssBC2`, (B2) at `θ₀`, evenness, design, no noise coordinate,
norming `Δ_h = diag(J_h)^{-1/2}`), Assumption (H)(i) for `g` on `U × H'` (`P3AssNJHg`), `η ∈ H`, and (B) at `η` (`hbη`: an `L²`
representation at `(ϑ₀,η)` whitening `Σ(·,η)` with the local hypotheses; in the paper a consequence of (H)(ii)):
`Δ_h{I_h(η) - J_h(η₀)}Δ_h → 0`, `Γₙ(η) → Γ`, the LAN expansion at `(ϑ₀,η)` with the same `Γ`,
`Zₙ(η) ⇝ N(0,Γ)` under `P_{ϑ₀,η}`, and `Zₙ(η) - Zₙ(η₀) → 0` in `P₀`-probability. -/
theorem P3_thm_nuislan_paper_ABG (M : P3FoldModelAB q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N)
    (hB : M.AssBC2) (hd : 1 ≤ d)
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
    (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) {η : P3Vec r} (hη : η ∈ H) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    P.baseB η →
    Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 η - M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => P.Γn n η) atTop (𝓝 Γ) ∧
    (∀ u : P3Vec q, TendstoInMeasure (P.QM η) (fun n ω => P.L n u η ω - P.L n 0 η ω -
      (inner ℝ u (P.Z n η ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => P.Z n η) atTop id (fun _ => P.QM η)
      (ProbabilityTheory.multivariateGaussian 0 Γ) ∧
    TendstoInMeasure (P.QM P.η0) (fun n ω => P.Z n η ω - P.Z n P.η0 ω) atTop 0 := by
  intro M' P hbη
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  obtain ⟨hΓn, -⟩ := P3_thm_lan_paper_AB M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω'
    hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hI := P3_thm_info_AB_closed M hd hDm hDd hDd0 hDf hgrid
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU) hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1
  have hcm := M'.toFoldCov.toCovData.isCovModel_toModel
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU)
  have hc := hcm.toP3IsCovAt
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hJ' : P3AssNJHg M' U H H' γ' CN g gd dηfJ dηdJ := P3AssNJHg.withJNorm hJ _
  have h0 := p3PaperHyp0L2_paperG (M := M')
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU) hB hDd hDd0 hgrid' hAω hfω hfω' hES hJ'
  have hnu := p3PaperHypNuisL2_paper (M := M') (A.withL2Spec (M'.l2RepN (max M'.CbAB 1))) hB (fun e he => hJ'.AB _ hJ'.ϑ0_mem e he) hη hbη
  obtain ⟨g, W, E', D', hcc⟩ := p3GaussianNearEigen_of_repMat hc h0 hnu (hcm.identAt η)
  have hG := hc.isGaussian.toModel
  have hC := (p3GaussCond0_of_repMat hc h0).lan.h3
  obtain ⟨S, Bm, hS, hBm, hΔ⟩ := hcc.hΔinv
  have hY := hcc.toIsGaussianAt
  have hc1 := hY.info_sub_tendsto_inv hG S Bm hS hBm hΔ hC
  have hLAN := hY.lan hcc.h1 hcc.h2 hcc.hC hcc.hnormD
  have hZ := hY.score_sub_tendstoInMeasure_base hG hcc.htrM hcc.hshift
  have hΓη : Tendsto (fun n => P.Γn n η) atTop (𝓝 Γ) := by
    have := hc1.add hΓn
    rw [zero_add] at this
    exact this.congr fun n => by abel
  refine ⟨?_, hΓη, fun u => P.LAN_limit hLAN hΓη u, P.clt_of_LAN hLAN hΓη, hZ⟩
  have := hc1.add hI
  rw [add_zero] at this
  refine this.congr fun n => ?_
  simp only [P3Model.Γn, P3norm_sub]; abel

/-- **The nuisance symbol bounds** (proof of `thm:nuislan`(a), `lem:pc-symb`(c) and the quotient rule): with
`s^η_a = (∂_af_{ϑ₀,η})_h/f_{ϑ₀,η,h}` (the score symbol of the rebased model), `|s^η_a|, |s_a| ≤ C_bm_a` and, for large
`n`, `|s^η_as^η_b - s_as_b| ≤ Km_am_bm_{γ'}`; from Assumption (H)(i) for `g` (`P3AssNJHg`) through `HN1end` of
`l2RepN` (`l2RepN_hN1end_G`), `fold_value_div_le` and `fold_ratio_bounds`; `η ∈ H`. -/
theorem nuis_sym_bound_G (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ)
    {η : P3Vec r} (hη : η ∈ H) :
    ∃ Cb K : ℝ, 0 ≤ Cb ∧ 0 ≤ K ∧
      (∀ n a ω, |(M.rebase η (hJ.AB _ hJ.ϑ0_mem η hη)).sym0 n a ω| ≤ Cb * mEnv (M.h n) (M.γ a) ω ∧
        |M.sym0 n a ω| ≤ Cb * mEnv (M.h n) (M.γ a) ω) ∧
      ∀ᶠ n in atTop, ∀ a b ω,
        |(M.rebase η (hJ.AB _ hJ.ϑ0_mem η hη)).sym0 n a ω * (M.rebase η (hJ.AB _ hJ.ϑ0_mem η hη)).sym0 n b ω -
          M.sym0 n a ω * M.sym0 n b ω| ≤
          K * (mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) (M.γ b) ω * mEnv (M.h n) γ' ω) := by
  set R := M.l2RepN (M.KN CN * exp (CN * ‖η - M.η0‖))
  obtain ⟨K, hK0, hKev⟩ := l2RepN_hN1end_G hJ hη le_rfl
  have hD := p3DensU_of_assAB M.hAB (fun _ _ e => (M.ϑ0, e)) (M.ϑ0, M.η0) M.mem0
    (fun _ => Set.univ) H (fun _ _ _ e he => hJ.AB _ hJ.ϑ0_mem e he)
  have hK := M.foldOneConst_pos
  have hc := hD.c_pos
  set C1 := foldOneConst M.C M.s d
  set c' := M.c * (max 1 √d) ^ (-M.s)
  set Cb := M.A * (C1 / c')
  have hCb : 0 ≤ Cb := mul_nonneg hD.A_nonneg (div_nonneg hK.le hc.le)
  set κ := c' / C1
  have hκ : 0 < κ := div_pos hc hK
  have hsym : ∀ e ∈ H, ∀ n a ω, |foldSum (M.h n) (M.dθ (M.ϑ0, e) a) ω / foldSum (M.h n) (M.fθ (M.ϑ0, e)) ω| ≤
      Cb * mEnv (M.h n) (M.γ a) ω := fun e he n a ω =>
    fold_value_div_le hD.c_pos (hD.lo n 0 trivial e he) (hD.hi n 0 trivial e he) (hD.lo n 0 trivial e he)
      (hD.hi n 0 trivial e he) hD.s_gt (hD.γ_nonneg a) (M.hh n) (M.hh1 n) hD.A_nonneg (hD.d1 n 0 trivial e he a) ω
  have hKN : 0 ≤ M.KN CN := mul_nonneg hJ.CN_nonneg (div_nonneg hK.le hc.le)
  set L := ‖η - M.η0‖ * (M.KN CN * exp (CN * ‖η - M.η0‖))
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _) (mul_nonneg hKN (exp_pos _).le)
  set K2 := (L + Cb * K) / κ
  have hK2 : 0 ≤ K2 := div_nonneg (add_nonneg hL (mul_nonneg hCb hK0)) hκ.le
  refine ⟨Cb, K2 * Cb + Cb * K2, hCb, by positivity,
    fun n a ω => ⟨hsym η hη n a ω, hsym M.η0 hJ.η0_memH n a ω⟩, ?_⟩
  filter_upwards [hKev] with n hn
  have hdiff : ∀ a ω, |(M.rebase η (hJ.AB _ hJ.ϑ0_mem η hη)).sym0 n a ω - M.sym0 n a ω| ≤
      K2 * (mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) γ' ω) := by
    intro a ω
    set x : E × Fin 2 := (WithLp.toLp 2 ω, 0)
    have h4 : |R.r n 0 η x| ≤ K * wN γ' (R.ρ n x) := (hn x).1
    have h5 : |R.dr n a 0 η x - R.dr n a 0 M.η0 x| ≤ ‖η - M.η0‖ * (R.M n a x * wN γ' (R.ρ n x)) := (hn x).2 a
    have hρx : wN γ' (R.ρ n x) = mEnv (M.h n) γ' ω := wN_l2RhoD γ' M.h n x
    have hr : R.r n 0 η x = foldSum (M.h n) (M.fθ (M.ϑ0, η)) ω / M.Zc n ω - 1 := by
      rw [l2RepN_r, ptS_slice (hJ.AB _ hJ.ϑ0_mem η hη)]
    have hdr : ∀ e ∈ H, R.dr n a 0 e x =
        M.Δ n a * (foldSum (M.h n) (M.dθ (M.ϑ0, e) a) ω / M.Zc n ω) := fun e he => by
      show M.DrC n 0 e x (Pi.single a 1) = _
      rw [DrC_single, ptS_slice (hJ.AB _ hJ.ϑ0_mem e he)]; exact mul_div_assoc _ _ _
    have hM : R.M n a x = M.KN CN * exp (CN * ‖η - M.η0‖) * (M.Δ n a * mEnv (M.h n) (M.γ a) ω) := rfl
    rw [hr, hρx] at h4
    rw [hdr η hη, hdr M.η0 hJ.η0_memH, hM, hρx, ← mul_sub, abs_mul, abs_of_pos (M.Δ_pos n a)] at h5
    have h5' : |foldSum (M.h n) (M.dθ (M.ϑ0, η) a) ω / M.Zc n ω -
        foldSum (M.h n) (M.dθ (M.ϑ0, M.η0) a) ω / M.Zc n ω| ≤ L * (mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) γ' ω) := by
      refine le_of_mul_le_mul_left ?_ (M.Δ_pos n a)
      calc M.Δ n a * |_| ≤ _ := h5
        _ = _ := by ring
    obtain ⟨hZ0, hlo, -⟩ := fold_ratio_bounds hD.c_pos (hD.lo n 0 trivial η hη) (hD.hi n 0 trivial η hη)
      (hD.base_lo n) (hD.base_hi n) hD.s_gt (M.hh n) (M.hh1 n) ω
    exact quot_diff_bound (z0 := M.Zc n ω) hZ0 hκ hlo (mEnv_nonneg _ _ _) (mEnv_nonneg _ _ _) hCb
      (hsym M.η0 hJ.η0_memH n a ω) h4 h5'
  intro a b ω
  have hm := fun c => mEnv_nonneg (d := d) (M.h n) (M.γ c) ω
  have hmw := mEnv_nonneg (d := d) (M.h n) γ' ω
  have hb1 : |(M.rebase η (hJ.AB _ hJ.ϑ0_mem η hη)).sym0 n b ω| ≤ Cb * mEnv (M.h n) (M.γ b) ω := hsym η hη n b ω
  have hb0 : |M.sym0 n a ω| ≤ Cb * mEnv (M.h n) (M.γ a) ω := hsym M.η0 hJ.η0_memH n a ω
  refine (prod_diff_bound (hdiff a ω) (hdiff b ω) hb1 hb0).trans (le_of_eq ?_)
  ring

/-- **`thm:nuislan`(a), first display**: `Δ_h{J_h(η) - J_h(η₀)}Δ_h → 0`, for any norming `Δ_h` with the grid
envelope system (e2), (e3b) (`J_h(η) = (M.rebase η _).Jmat c_D`, the Whittle information at `(ϑ₀,η)`); `η ∈ H`,
(H)(i) for `g` on `H'` (`P3AssNJHg`). -/
theorem tendsto_nuis_Jmat_G (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ)
    {η : P3Vec r} (hη : η ∈ H) (cD : ℝ) {Δ : ℕ → Fin q → ℝ} (hΔ : ∀ n a, 0 < Δ n a) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => Δ n a) Aex) :
    Tendsto (fun n => P3norm (Δ n) ((M.rebase η (hJ.AB _ hJ.ϑ0_mem η hη)).Jmat cD n - M.Jmat cD n)) atTop (𝓝 0) := by
  obtain ⟨Cb, K, hCb, hK, hbd, hev⟩ := nuis_sym_bound_G hJ hη
  set M1 := M.rebase η (hJ.AB _ hJ.ϑ0_mem η hη)
  have hγ' : 0 < γ' := by
    have h1 := hJ.γ'_gt; have h2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  have hT := (tendsto_cross_mEnv (d := d) M.hh (M.hAB.γ_nonneg a) (M.hAB.γ_nonneg b) hγ' (fun n => hΔ n a)
    (fun n => hΔ n b) (hES a) (hES b)).const_mul (|cD| / 2 * K)
  rw [mul_zero] at hT
  refine squeeze_zero_norm' ?_ hT
  filter_upwards [hev] with n hn
  haveI := isFiniteMeasure_gridCube (d := d) (M.h n)
  have hmeas : ∀ e, (M.ϑ0, e) ∈ M.Θ' → ∀ c, Measurable (fun ω => foldSum (M.h n) (M.dθ (M.ϑ0, e) c) ω /
      foldSum (M.h n) (M.fθ (M.ϑ0, e)) ω) := fun e he c =>
    (measurable_foldSum (M.dθ_meas _ he c) _).div (measurable_foldSum (M.fθ_meas _ he) _)
  have hm1 : ∀ c, Measurable (M1.sym0 n c) := fun c => hmeas η (hJ.AB _ hJ.ϑ0_mem η hη) c
  have hm0 : ∀ c, Measurable (M.sym0 n c) := fun c => hmeas M.η0 M.mem0 c
  have hb1 : ∀ c ω, |M1.sym0 n c ω| ≤ Cb := fun c ω =>
    (hbd n c ω).1.trans (mul_le_of_le_one_right hCb (mEnv_le_one (M.hAB.γ_nonneg c) ω))
  have hb0 : ∀ c ω, |M.sym0 n c ω| ≤ Cb := fun c ω =>
    (hbd n c ω).2.trans (mul_le_of_le_one_right hCb (mEnv_le_one (M.hAB.γ_nonneg c) ω))
  have i1 : Integrable (fun ω => M1.sym0 n a ω * M1.sym0 n b ω) (volume.restrict (gridCube (d := d) (M.h n) 0)) :=
    Integrable.of_bound ((hm1 a).mul (hm1 b)).aestronglyMeasurable (Cb * Cb) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb1 a ω) (hb1 b ω) (abs_nonneg _) hCb)
  have i0 : Integrable (fun ω => M.sym0 n a ω * M.sym0 n b ω) (volume.restrict (gridCube (d := d) (M.h n) 0)) :=
    Integrable.of_bound ((hm0 a).mul (hm0 b)).aestronglyMeasurable (Cb * Cb) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb0 a ω) (hb0 b ω) (abs_nonneg _) hCb)
  have hcont : ∀ g : ℝ, Continuous (mEnv (d := d) (M.h n) g) := fun g => continuous_mEnv _ _
  have iE := integrableOn_gridCube (((hcont (M.γ a)).mul (hcont (M.γ b))).mul (hcont γ')) (M.h n) 0
  have hI : |∫ ω in gridCube (d := d) (M.h n) 0, (M1.sym0 n a ω * M1.sym0 n b ω - M.sym0 n a ω * M.sym0 n b ω)| ≤
      K * ∫ ω in gridCube (d := d) (M.h n) 0,
        mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) (M.γ b) ω * mEnv (M.h n) γ' ω := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (iE.const_mul K) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hn a b ω)
  rw [P3norm_apply, Matrix.sub_apply, Real.norm_eq_abs]
  show |Δ n a * (cD / 2 * (∫ ω in gridCube (d := d) (M.h n) 0, M1.sym0 n a ω * M1.sym0 n b ω) -
    cD / 2 * ∫ ω in gridCube (d := d) (M.h n) 0, M.sym0 n a ω * M.sym0 n b ω) * Δ n b| ≤ _
  rw [← mul_sub, ← integral_sub i1 i0]
  have ha := hΔ n a
  have hb := hΔ n b
  calc |Δ n a * (cD / 2 * ∫ ω in gridCube (d := d) (M.h n) 0,
        (M1.sym0 n a ω * M1.sym0 n b ω - M.sym0 n a ω * M.sym0 n b ω)) * Δ n b|
      = |cD| / 2 * (Δ n a * Δ n b) * |∫ ω in gridCube (d := d) (M.h n) 0,
        (M1.sym0 n a ω * M1.sym0 n b ω - M.sym0 n a ω * M.sym0 n b ω)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb, abs_div, abs_two]; ring
    _ ≤ |cD| / 2 * (Δ n a * Δ n b) * (K * ∫ ω in gridCube (d := d) (M.h n) 0,
        mEnv (M.h n) (M.γ a) ω * mEnv (M.h n) (M.γ b) ω * mEnv (M.h n) γ' ω) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by ring
end P3FoldModelAB

end MLEJets.Bridge
