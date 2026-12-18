import MLEJets.Bridge.P3FieldEquivD18
import AsymptoticStats.ContinuousVersion

/-!
# Input B7 of `thm:jointmle`: a version of the field log-likelihood with continuous paths

(paper: `supp/tool_lik.tex`, `thm:lk-field`(iv): "`L` has a version with continuous paths on `H`"; `supp/part3.tex`
`thm:jointmle` and the paragraph after `ass:J`: "`L(η)` ... in its version continuous in `η`".)

* `p3_fieldModel_asymEquicont`: under the hypotheses of `P3_thm_jointmle_field_E`, `η ↦ Lₙ(0,η)` is asymptotically
  equicontinuous in probability on `H` for the field realization (the E20 step of `P3_thm_jointmle_field_E`, exposed);
* `P3_thm_jointmle_field_full`: **`thm:jointmle`** (a), (b) on the field realization with all named inputs
  discharged: there is a version `Lc` of the field log-likelihood `L(η) = log dP_{ϑ₀,η}|_{𝓕_D}/dP₀|_{𝓕_D}` with
  measurable marginals and continuous paths on `H` (from `thm:lk-field`(i), pointwise `Lₙ(0,η) → L(η)`, with D18
  from `fieldEquiv_of_NJH`, and the equicontinuity, by `AsymptoticStats.AsymEquicontInProb.exists_continuous_version`),
  and every maximiser satisfies (a) and (b) for this `Lc`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator
open ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- **Asymptotic equicontinuity of `η ↦ Lₙ(0,η)` on `H` for the field realization** (E20, as derived inside
`P3_thm_jointmle_field_E`). -/
theorem p3_fieldModel_asymEquicont (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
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
    (hDint : Dd ⊆ closure (interior Dd)) (hHi : (interior H).Nonempty) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let PF := M'.fieldModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
    AsymptoticStats.AsymEquicontInProb (Ω := fun _ => PF.Ω) (fun _ => PF.QM PF.η0) (fun n η ω => PF.L n 0 η ω) H := by
  intro M' PF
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
  -- E20: asymptotic equicontinuity of `η ↦ Lₙ(0,η)` on `H` (first `η`-derivatives, Morrey)
  have hetaF : P3EtaC1 PF nobs hcF.cov := fun _ _ _ _ h hi =>
    l2RepN_etaC1_JH_full hJ' hB hCs hCsN hLM A nobs _ _ _ _ (tr h) hi
  have hEq := p3_asymEquicont_L_of_etaC1 hcF.covLik hcF.likPath hetaF hAllF hHi
  exact hEq

/-- **`thm:jointmle` (known smoothness, `L²` route) on the field realization, no named input left.** Under the
hypotheses of `P3_thm_jointmle_field_E` (Assumptions A–D, Assumption (H)/(J) via `P3AssNJH`, `H` convex compact with
nonempty interior, `H₁ ⊆ H` closed nonempty, `D` bounded with `D ⊆ closure(int D)`), there is a version `Lc` of the
field log-likelihood on `D` with measurable marginals and continuous paths on `H`, and every maximiser `(uh, eh)`
over `Uₙ × H₁` satisfies (a) and (b) with this `Lc`. -/
theorem P3_thm_jointmle_field_full (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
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
    (hDint : Dd ⊆ closure (interior Dd)) (hHi : (interior H).Nonempty) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let PF := M'.fieldModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
    ∃ Lc : P3Vec r → PF.Ω → ℝ, P3FieldVersion (M'.fieldMeas M'.η0) PF (fun ω => ω) Dd Lc ∧ FieldRegular Lc H ∧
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
  intro M' PF
  have hEq := p3_fieldModel_asymEquicont hq hN A hB hd hconv hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD hJ hHv hH1 hH1c hH1n hDint hHi
  have hJ' : P3AssNJH M' M'.Uθ H H' γ' CN dηfJ dηdJ := { hJ with }
  have hequiv := fieldEquiv_of_NJH hJ' hHv hDd
  have hF := M'.isFieldModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
  have hD : FieldDesignDense Dd (fun n => M'.toFoldCov.x n) := fieldDesignDense_grid (M := M') hN hDint hh0 hgrid
  set Lraw : P3Vec r → PF.Ω → ℝ := fun η ω =>
    AsymptoticStats.fieldLogLik (M'.fieldMeas M'.η0) Dd (p3FieldLaw PF (fun ω => ω) η) ω with hLraw
  have hverRaw : P3FieldVersion (M'.fieldMeas M'.η0) PF (fun ω => ω) Dd Lraw := fun η => EventuallyEq.rfl
  have hpt : ∀ η ∈ H, TendstoInMeasure (PF.QM PF.η0) (fun n => PF.L n 0 η) atTop (Lraw η) := fun η hη => by
    have h := p3LkField_i_of_field hF hD hverRaw η (by rw [p3FieldLaw_fieldModel]; exact hequiv η hη)
    rw [tendstoInMeasure_iff_dist] at h ⊢
    intro ε hε
    refine (h ε hε).congr fun n => ?_
    congr 1; ext ω; simp [Real.dist_eq]; exact Iff.rfl
  have hmeas : ∀ η ∈ H, Measurable (Lraw η) := fun η _ => AsymptoticStats.measurable_fieldLogLik _ _ _
  obtain ⟨Lc, hae, hm, hc⟩ := hEq.exists_continuous_version hpt hmeas
  have hver : P3FieldVersion (M'.fieldMeas M'.η0) PF (fun ω => ω) Dd Lc := fun η => (hae η).trans (hverRaw η)
  exact ⟨Lc, hver, ⟨hm, hc⟩, fun uh eh hmax => P3_thm_jointmle_field_ED hq hN A hB hd hconv hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD hJ hHv hH1 hH1c hH1n hDint hHi Lc hver ⟨hm, hc⟩ uh eh hmax⟩

end P3FoldModelAB

end MLEJets.Bridge
