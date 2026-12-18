import MLEJets.Bridge.P3JointMleField
import AsymptoticStats.MorreyHolder

/-!
# Part 3: `thm:jointmle` (b) with asymptotic equicontinuity in place of the Lipschitz input E20

`thm:lk-field`(iv) uses the Lipschitz part of (d3) only through asymptotic equicontinuity in probability of
`η ↦ Lₙ(0,η)` on `H`. Here the two theorems that took `LipInProb` take `AsymEquicontInProb` instead:

* `p3LkField_iv_of_inputs_equicont` (from `AsymptoticStats.unifConv_and_argmax_of_expansion_equicont`);
* `P3FoldModelAB.P3_thm_jointmle_field_equicont`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open AsymptoticStats (FieldEquiv dataLogLik fieldLogLik field_lk_i_sub field_lk_ii_mixing quadScore quadScoreCov)
open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK Set
open AsymptoticStats (UnifQuadApproxOn quadCrit argmaxSet unifConv_and_argmax_of_expansion)
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ : Measure E} [IsFiniteMeasure μ] {q r : ℕ} {M : P3Model q r}
  {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {Y : M.Ω → E → ℝ} {t : ∀ n, Fin (M.N n) → E}

/-- **`thm:lk-field`(iv) from the field links and the inputs of `thm:lk-main`(d), equicontinuity form**: as
`p3LkField_iv_of_inputs`, with the Lipschitz part of (d3) (`LipInProb`) replaced by the weaker asymptotic
equicontinuity in probability of `η ↦ Lₙ(0,η)` on `H` (`AsymEquicontInProb`), the only property the argument uses. -/
theorem p3LkField_iv_of_inputs_equicont {C : CovData M.N q (P3Vec r)} {nobs : ℕ → ℝ}
    (hC : P3CovLik M C) (hpath : P3LikPath M C)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hcontig : ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P3LkSupMatWithin M nobs C) (hkl : P3LkKLMat M nobs C) (htail : P3LkTailHS M nobs C)
    (hF : P3IsFieldModel μ M Y t) {D : Set E} (hD : FieldDesignDense D t) {Lc : P3Vec r → M.Ω → ℝ}
    (hver : P3FieldVersion μ M Y D Lc)
    (hEq : AsymptoticStats.AsymEquicontInProb (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n η ω => M.L n 0 η ω) H)
    (hreg : FieldRegular Lc H)
    (hequiv : ∀ η ∈ H, AsymptoticStats.FieldEquiv μ D (p3FieldLaw M Y η))
    {uh : ℕ → M.Ω → P3Vec q} {eh : ℕ → M.Ω → P3Vec r} (hmax : M.IsAsMax M.L U H1 uh eh) :
      (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ η ∈ H, ε ≤ |M.L n 0 η ω - Lc η ω|}) atTop (𝓝 0)) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) atTop 0 := by
  have hP := hAll.1
  obtain ⟨hd3, -, hrate⟩ := p3_covPath_inputs_of_inputs hC hpath hAll hcontig hsup hkl htail hmax
  have hi := p3LkField_i_of_field hF hD hver
  have hpt : ∀ η ∈ H, AsymptoticStats.ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => M.L n (WithLp.toLp 2 (0 : Fin q → ℝ)) η ω - Lc η ω) := fun η hη =>
    (AsymptoticStats.convP_const_iff_tendstoInMeasure _ _).2 (hi η (hequiv η hη))
  have hS : Tendsto (fun n => M.QM M.η0 {ω | ¬ ((uh n ω).ofLp ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n} ∧
      eh n ω ∈ H1 ∧ ∀ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}, ∀ η ∈ H1,
        M.L n (WithLp.toLp 2 u) η ω ≤ M.L n (WithLp.toLp 2 (uh n ω).ofLp) (eh n ω) ω)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax (fun _ => zero_le)
      fun n => measure_mono fun ω hω h => hω ⟨?_, h.2.1, fun u hu η hη => ?_⟩
    · show WithLp.toLp 2 (uh n ω).ofLp ∈ U n
      simpa using h.1
    · have := h.2.2 (WithLp.toLp 2 u) hu η hη
      simpa using this
  obtain ⟨h1, h2⟩ := AsymptoticStats.unifConv_and_argmax_of_expansion_equicont (μ := M.QM M.η0) (V := Fin q → ℝ)
    (Ln := fun n u η ω => M.L n (WithLp.toLp 2 u) η ω)
    (Q := fun n u ω => quadCrit (M.Γn n M.η0) (M.Z n M.η0 ω).ofLp u) (U := fun n => {u | WithLp.toLp 2 u ∈ U n})
    hP.H_compact hP.H1_closed hP.H1_sub hpt hEq hreg.1 hreg.2 hd3 hrate hS
  refine ⟨fun ε hε => (h1 ε hε).congr fun n => rfl, ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg, argmaxSet]
    using h2 ε hε

end MLEJets.Bridge

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator
open ProbabilityTheory

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- **`thm:jointmle`, field realization, equicontinuity form**: `P3_thm_jointmle_field` with the named input E20
(`LipInProb` of `η ↦ Lₙ(0,η)` on `H`) replaced by asymptotic equicontinuity in probability on `H`, which follows from
first `η`-derivatives by Morrey's inequality (`AsymptoticStats.asymEquicontInProb_of_morrey_tight`). -/
theorem P3_thm_jointmle_field_equicont (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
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
    (hJ : P3AssNJH M M.Uθ H H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ H)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    (hDint : Dd ⊆ closure (interior Dd)) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let PF := M'.fieldModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
    ∀ (Lc : P3Vec r → PF.Ω → ℝ), P3FieldVersion (M'.fieldMeas M'.η0) PF (fun ω => ω) Dd Lc →
    FieldRegular Lc H →
    AsymptoticStats.AsymEquicontInProb (Ω := fun _ => PF.Ω) (fun _ => PF.QM PF.η0) (fun n η ω => PF.L n 0 η ω) H →
    (∀ η ∈ H, AsymptoticStats.FieldEquiv (M'.fieldMeas M'.η0) Dd (gaussianField (M'.fieldMeas η))) →
    ∀ (uh : ℕ → PF.Ω → P3Vec q) (eh : ℕ → PF.Ω → P3Vec r), PF.IsMax PF.L (M'.boxU lo hi) H1 uh eh →
      -- (a): expansion and asymptotic normality
      PF.Expand uh PF.η0 ∧ ((∀ n, AEMeasurable (uh n) (PF.QM PF.η0)) →
        TendstoInDistribution uh atTop id (fun _ => PF.QM PF.η0) (multivariateGaussian 0 Γ⁻¹)) ∧
      -- (a): independence from the field on `D`, in the sense of `thm:lk-field`(ii)
      (∀ (u : ℕ → P3Vec q), (∃ B, ∀ n, ‖u n‖ ≤ B) → ∀ (s : ℝ) (V : PF.Ω → ℝ),
        p3FieldMeas PF (fun ω => ω) Dd V → (∃ B, ∀ ω, |V ω| ≤ B) →
        Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * s * inner ℝ (u n) (PF.Z n PF.η0 ω)) * V ω ∂(PF.QM PF.η0)) -
          Complex.exp (-(s ^ 2 / 2 * P3qf (PF.Γn n PF.η0) (u n))) * ∫ ω, (V ω : ℂ) ∂(PF.QM PF.η0)) atTop (𝓝 0)) ∧
      -- (b)
      (∀ ε > 0, Tendsto (fun n => PF.QM PF.η0 {ω | ∃ η ∈ H, ε ≤ |PF.L n 0 η ω - Lc η ω|}) atTop (𝓝 0)) ∧
      TendstoInMeasure (PF.QM PF.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) atTop 0 := by
  intro M' PF Lc hver hreg hEq hequiv uh eh hmax
  set P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  have hfω := fun η => hB2.hf _ M.mem0 η
  have hfω' := fun η => hB2.hf' _ M.mem0 η
  obtain ⟨hΓn0, -, -, -, -, -, -, hclt0⟩ := P3_thm_lan_paper_AB M hq hN (M'.nuisAtomsH M'.Uθ H' A) hB hd hDm
    hDd hDd0 hDf hgrid hB2.Aω_nonneg hfω hfω' (heven _ M.mem0) (fun a η => P3FoldModelAB.dθ_even heven M.mem0 a η)
    (fun a η _ => hB2.hd _ M.mem0 a η) (fun a η _ => hB2.hd' _ M.mem0 a η) hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hJ' : P3AssNJH M' M'.Uθ H H' γ' CN dηfJ dηdJ := { hJ with }
  set Cs := max (max M'.CbAB 1) (M'.KN CN) with hCsdef
  have hCs : max M'.CbAB 1 ≤ Cs := le_max_left _ _
  have hCsN : M'.KN CN ≤ Cs := le_max_right _ _
  have hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := hΓn0
  have hclt : TendstoInDistribution (fun n => P.Z n P.η0) atTop id (fun _ => P.QM P.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) := hclt0
  have hLM : (M'.l2RepN Cs).LocalM :=
    l2RepN_localM (M'.l2RepEnvC_localM hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' hCs hES) hΔs
  obtain ⟨C₀, h5R⟩ := l2RepN_hF5 (M := M') hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' Cs
  obtain ⟨hL, h5, -⟩ := P3CovData.l2Local_of_localM ((M'.nuisAtomsH M'.Uθ H' A).withL2Spec (M'.l2RepN Cs)) rfl
    hnoise (l2RepN_whitens _) hLM (l2RepN_reg _)
    (fun n a => (measurable_const.mul (measurable_const.mul (M'.measurable_l2Env M'.γ n a))).aestronglyMeasurable)
    h5R nobs hΓ hΓn
  -- (P)
  have hP : P.HypP M'.calUΘ (M'.boxU lo hi) H H1 :=
    hypP_box_H (M := M') P rfl hconv hlo hhi hΘ hΔs hJ.H_compact hHv hJ.η0_memH hH1 hH1c hH1n
  -- (F1) on `𝒰ₙ × H`
  have hF1 : P.HypF1 M'.calUΘ H := hypF1_l2Spec_H (M := M') hN (M'.nuisAtomsH M'.Uθ H' A) _ d _ _ H
  -- (F2) on `H`
  have hF2 : P.HypF2 H := hypF2_l2AtomsH_H (M := M') hJ' hB hCs A hP.calU_ball hΔs
  -- (E) on `𝒰ₙ × H`
  have hE : P.HypE M'.calUΘ H := hypE_l2AtomsH_H (M := M') hJ' hB hCs A
  -- (N) on `𝒰ₙ × H`
  have hmem : ∀ n (u : P3Vec q), u ∈ M'.calUΘ n →
      WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp) ∈ M'.Uθ := fun n u hu => by
    show (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp), M'.η0) ∈ M'.Θ'
    rw [← M'.pt_toLp, WithLp.toLp_ofLp]; exact hu
  have hNh : P.HypN M'.calUΘ H := Eventually.of_forall fun n u hu η hη => by
    have h := nRegionH_of_mem hJ' (n := n) (u := u.ofLp) (hmem n u hu) hη
    exact ⟨h, h⟩
  -- (K) on `Uₙ`
  have hK : P.HypK (M'.boxU lo hi) :=
    P3_lem_pc_K_box (M := M') (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A) { hB2 with } heven hΘ
      (fun b => ⟨(hlo b).le, (hhi b).le⟩) hDm hDd (volume_ne_zero_of_closure hDd0 hDf) hDf
      (fun n k hk => (hgrid n k).1 hk) hd hh0 hγd (withJNorm_Δ hcD hC1) hC1 hAssD
  -- (B) at every `η ∈ H`
  have hbH : ∀ η ∈ H, P.baseB η := fun η hη =>
    baseB_paper (M := M') ((M'.nuisAtomsH M'.Uθ H' A).withL2Spec (M'.l2RepN (max (max M'.CbAB 1) (M'.KN CN))))
      (M'.l2RepN (max (max M'.CbAB 1) (M'.KN CN))) d hB hDd hDd0 hgrid' hES (hJ.AB _ hJ.ϑ0_mem η hη) hB2.Aω_nonneg
      (hB2.hf _ (hJ.AB _ hJ.ϑ0_mem η hη)) (hB2.hf' _ (hJ.AB _ hJ.ϑ0_mem η hη))
  have hAll : P.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    ⟨hP, hF1, hF2, hL.2.1, hL.2.2.1, h5, hE, hNh, hK, hbH⟩
  -- (d) on the `L²` route
  obtain ⟨hsup, hkl, htail⟩ := l2RepN_lk_d_JH_full (M := M') hJ' hB hCs hCsN hLM A nobs
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
  -- transfer to the field realization
  have hcF := P3CovData.isCovModel_toModelOn M'.fieldRealization (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
  have hAllF : PF.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    (P3CovData.allHyp_toModelOn_iff _ _ _ _ _ _ _).2 hAll
  have tr : ∀ {calU U : ℕ → Set (P3Vec q)} {H₀ H₁ : Set (P3Vec r)}, PF.AllHyp nobs calU U H₀ H₁ →
      P.AllHyp nobs calU U H₀ H₁ := fun h => (P3CovData.allHyp_toModelOn_iff _ _ _ _ _ _ _).1 h
  have hsupF : P3LkSupMatWithin PF nobs hcF.cov := fun _ _ _ _ h => hsup _ _ _ _ (tr h)
  have hklF : P3LkKLMat PF nobs hcF.cov := fun _ _ _ _ h => hkl _ _ _ _ (tr h)
  have htailF : P3LkTailHS PF nobs hcF.cov := fun _ _ _ _ h => htail _ _ _ _ (tr h)
  have hcontig : ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (hcF.cov.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (hcF.cov.Sig n 0 hcF.cov.η₀)).map WithLp.ofLp) := fun η hη =>
    contig_l2AtomsH_H (M := M') hJ' hHv _ A h5 hNh (hH1 hη)
  have hmaxF := PF.isAsMax_of_max hmax
  have hexp := P3_expand_of_cov_HS nobs hcF.covLik hcF.likPath hAllF hcontig hsupF hklF htailF uh eh hmaxF
  -- the matrix conditions and the CLT on the field realization
  have h0 := p3PaperHyp0L2_paper (M := M') (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A) hB hDd hDd0
    hgrid' hB2.Aω_nonneg hfω hfω' hES
  have h0F := P3CovData.paperHyp0L2_toModelOn M'.fieldRealization _ h0
  have hg := p3GaussCond0_of_repMat hcF.toP3IsCovAt h0F
  have hΓnF : Tendsto (fun n => PF.Γn n PF.η0) atTop (𝓝 Γ) := hΓn
  have hcltF := PF.clt_of_LAN (hcF.toP3IsCovAt.lan hg) hΓnF
  -- the field
  have hF := M'.isFieldModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
  have hD : FieldDesignDense Dd (fun n => M'.toFoldCov.x n) := fieldDesignDense_grid (M := M') hN hDint hh0 hgrid
  have hequiv' : ∀ η ∈ H, AsymptoticStats.FieldEquiv (M'.fieldMeas M'.η0) Dd (p3FieldLaw PF (fun ω => ω) η) :=
    fun η hη => by rw [p3FieldLaw_fieldModel]; exact hequiv η hη
  refine ⟨hexp, fun hm => PF.asN_of_expand hexp hcltF hΓnF hΓ hm, ?_, ?_⟩
  · exact p3LkField_ii_seq_of_gc hF hcF.toP3IsCovAt hg (fun n => hD.subset n)
  · exact p3LkField_iv_of_inputs_equicont hcF.covLik hcF.likPath hAllF hcontig hsupF hklF htailF hF hD hver hEq hreg
      hequiv' hmaxF

end P3FoldModelAB

end MLEJets.Bridge
