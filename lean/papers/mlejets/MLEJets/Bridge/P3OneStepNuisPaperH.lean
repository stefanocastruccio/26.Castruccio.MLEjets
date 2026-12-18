import MLEJets.Bridge.P3OneStepNuisPaper

/-!
# `thm:onestep` and `prop:uniform` with nuisance, known smoothness, the paper's assumptions

`supp/part3.tex`, `thm:onestep`, `prop:uniform` (known smoothness), for the model with Assumptions A–B only on
`U × H` (`P3FoldModelABH`, `ass:H`(ii)), `ass:H`(i) on `U × H'` (`P3AssHi`), Assumption C at `η₀`; the step is
computed at a fixed nuisance value `η* ∈ H`.

* **`P3FoldModelABH.P3_thm_onestep_nuis_paper`**: for a pilot `ũ = Δₙ⁻¹(θ̃-θ₀) = O_P(1)` under `P₀` computed from
  the grid data, and `Î ∈ {Iₙ(θ̃,η*), J_h(θ̃,η*)}`, the one-step estimator at `η*` satisfies, for every `η ∈ H`,
  `Δₙ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and `⇒ N(0,Γ⁻¹)` (when measurable).
* **`P3FoldModelABH.P3_prop_uniform_nuis_paper`**: with `θ_u = (ϑ₀ + Δₙu, η*)`, under `P_{ϑ₀,η*}`,
  `sup_{|u|≤T}|Δ∇ℓₙ(θ_u) - Zₙ(η*) + Γu| → 0` in probability, and `sup_{|u|≤T}` of the entries of `ΔIₙ(θ_u)Δ - Γ`
  and `ΔJ_h(θ_u)Δ - Γ` tends to `0`.

Norming: the common `Δ_h = Δ_h(η₀) = diag(J_h(η₀))^{-1/2}` of `ass:H`(ii) and `thm:nuislan`; the paper's remark
after `thm:onestep` (`lem:pc-norm`) identifies it with `Δ_h(η*)`, and `Γ(η*) = Γ`. The pilot is a statistic of the
grid data at stage `n` (`IsStageStat`): the laws of the whole data sequence at `η ≠ η₀` need not be equivalent, and
the transfer from `P₀` to `P_{ϑ₀,η}` (`cor:adaptive`(b)) uses only the contiguity of the laws of the grid data.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelABH

/-- **`thm:onestep` (known smoothness, with nuisance), the paper's assumptions.** Model `M` with Assumptions A–B,
the `C²`-in-`ϑ` clause and (B2) on `U × H` only (`AssBC2H`, `hfH`, `hfH'`; at `η₀` `hfω`, `hfω'`, `hgω`, `hgω'`),
evenness at `(ϑ₀,η₀)`, Assumption C at `η₀` (`hC1`, `hC2`, `Γ ≻ 0`), `ass:H`(i) on `U × H'` (`P3AssHi`), the grid
design in a bounded `D` with `|D| > 0`, `|∂D| = 0`, `h → 0`, no noise coordinate, norming `Δ_h = diag(J_h(η₀))^{-1/2}`;
the nuisance of the step fixed at `η* ∈ H`. For a pilot `ũ = Δₙ⁻¹(θ̃-θ₀) = O_P(1)` under `P₀`, computed from the
grid data (`IsStageStat`), `Î ∈ {Iₙ(θ̃,η*), J_h(θ̃,η*)}` (exact or Whittle information at `(θ̃,η*)`), the one-step
estimator `T = ũ + (ΔÎΔ)⁻¹Δ∇ℓₙ(θ̃,η*)` (`T = ũ` if `θ̃ ∉ U` or `Î` is singular) satisfies, for every `η ∈ H`,
`T = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and, when measurable, `T ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}`. -/
theorem P3_thm_onestep_nuis_paper (M : P3FoldModelABH q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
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
    ∀ (ut : ℕ → P.Ω → P3Vec q) (Ihat : ℕ → P.Ω → Matrix (Fin q) (Fin q) ℝ) (T : ℕ → P.Ω → P3Vec q),
      P3OP (P.QM P.η0) ut → M'.toFoldCov.toCovData.IsStageStat ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) ηs)) →
      P.IsOneStep ηs M'.calUΘ ut Ihat T →
      ∀ η ∈ M.H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro cD M' P ut Ihat T hpilot hstat hIh hT η hη
  obtain ⟨hU, hinfo, hJw, hΓn, ⟨c, C, hc0, hEig⟩, hH⟩ := onestep_ingredients_nuis_H M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1 hnoise nobs hC2 hΓ hJ hfH hfH' hηs
  have hcm := M'.toFoldCov.toCovData.isCovModel_toModel
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU)
  have hG := hcm.toP3IsCovAt.isGaussian.toModel
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := P3FoldModelAB.gridEnvSys_paper (M := M') hd hh0 hγd (P3FoldModelAB.withJNorm_Δ hcD hC1) hC1
  have hΔs := P3FoldModelAB.Δ_small (M := M') hES
  have hadm : P.AdmissibleI ηs ut Ihat := by
    intro i j
    rcases hIh with rfl | rfl
    · simp only [sub_self, P3norm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
      intro ε hε; simp [hε.ne']
    · refine P3_oP_of_OP_unif (P.QM P.η0) (fun n u => P3norm (P.Δ n) (M'.JwU cD n u ηs - P.Info n u ηs) i j)
        ut (fun T' ε hε => ?_) hpilot
      filter_upwards [hJw T' (ε / 2) (by positivity), hinfo T' (ε / 2) (by positivity)] with n h1 h2 u hu
      have e : P3norm (P.Δ n) (M'.JwU cD n u ηs - P.Info n u ηs) i j =
          (P3norm (P.Δ n) (M'.JwU cD n u ηs) - P.Γn n P.η0) i j - (P3norm (P.Δ n) (P.Info n u ηs) - P.Γn n P.η0) i j := by
        simp only [P3norm_apply, Matrix.sub_apply]; ring
      rw [e]
      have a1 := abs_le.1 (h1 u hu i j); have a2 := abs_le.1 (h2 u hu i j)
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hexp0 : P.Expand T P.η0 := P3Model.p3_expand_oneStep_of_unif hG hc0 hEig hU hinfo
    (P3FoldModelAB.calUΘ_ball (M := M') hΔs) hpilot hadm hT
  -- `T` is a statistic of the stage-`n` data
  have hTs : M'.toFoldCov.toCovData.IsStageStat T := by
    intro n ω ω' hω
    have hu := hstat n ω ω' hω
    have hI : Ihat n ω = Ihat n ω' := by rcases hIh with rfl | rfl <;> simp only [hu]
    have hs := M'.toFoldCov.toCovData.isStageStat_score
      ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
        M'.toFoldCov.toCovData.SigU) (fun _ => ut n ω') ηs n ω ω' hω
    rw [hT n ω, hT n ω', hu, hI]
    simp only at hs
    rw [hs]
  obtain ⟨hcont, hZ, hclt⟩ := hH η hη
  have hexp : P.Expand T η := M'.toFoldCov.toCovData.expand_transfer_stat _ hcont.2 hZ
    (hEig.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v) hTs hexp0
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩

/-- **`prop:uniform` (known smoothness, with nuisance), the paper's assumptions** (those of
`P3_thm_onestep_nuis_paper`): with `θ_u = (ϑ₀ + Δₙu, η*)`, for every `T`, under `P_{ϑ₀,η*}`,
`sup_{|u|≤T}|Δ∇ℓₙ(θ_u) - Zₙ(η*) + Γu| → 0` in probability, and `sup_{|u|≤T}` of the entries of `ΔIₙ(θ_u)Δ - Γ` and of
`ΔJ_h(θ_u)Δ - Γ` tends to `0`. -/
theorem P3_prop_uniform_nuis_paper (M : P3FoldModelABH q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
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
    (∀ T ε : ℝ, 0 < ε → Tendsto (fun n => P.QM ηs {ω | ∃ u : P3Vec q, ‖u‖ ≤ T ∧
      ε ≤ ‖P.score n u ηs ω - P.Z n ηs ω + P3act Γ u‖}) atTop (𝓝 0)) ∧
    (∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ T → ∀ i j,
      |(P3norm (P.Δ n) (P.Info n u ηs) - Γ) i j| ≤ ε ∧ |(P3norm (P.Δ n) (M'.JwU cD n u ηs) - Γ) i j| ≤ ε) := by
  intro cD M' P
  obtain ⟨hU, hinfo, hJw, hΓn, -, hH⟩ := onestep_ingredients_nuis_H M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1 hnoise nobs hC2 hΓ hJ hfH hfH' hηs
  obtain ⟨hcont, hZ, -⟩ := hH ηs hηs
  refine ⟨fun T ε hε => ?_, fun T ε hε => ?_⟩
  · -- under `P₀`, with `Zₙ(η₀)`
    have h0 := P3Model.scoreUnif_Gamma (M := P) hU hΓn T (ε / 2) (by positivity)
    -- transfer to `P_{ϑ₀,η*}` (stage events)
    have h1 := M'.toFoldCov.toCovData.tendsto_stage_transfer
      ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
        M'.toFoldCov.toCovData.SigU) hcont.2
      (Ev := fun n => {ω | ∃ u : P3Vec q, ‖u‖ ≤ T ∧ ε / 2 ≤ ‖P.score n u ηs ω - P.Z n P.η0 ω + P3act Γ u‖})
      (fun n ω ω' hω => by
        have hs0 : P.score n 0 P.η0 ω = P.score n 0 P.η0 ω' := M'.toFoldCov.toCovData.isStageStat_score
          ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
            M'.toFoldCov.toCovData.SigU) (fun _ => 0) P.η0 n ω ω' hω
        have hsu : ∀ u, P.score n u ηs ω = P.score n u ηs ω' := fun u =>
          M'.toFoldCov.toCovData.isStageStat_score
            ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
              M'.toFoldCov.toCovData.SigU) (fun _ => u) ηs n ω ω' hω
        show (∃ u : P3Vec q, ‖u‖ ≤ T ∧ ε / 2 ≤ ‖P.score n u ηs ω - P.score n 0 P.η0 ω + P3act Γ u‖) ↔
          (∃ u : P3Vec q, ‖u‖ ≤ T ∧ ε / 2 ≤ ‖P.score n u ηs ω' - P.score n 0 P.η0 ω' + P3act Γ u‖)
        simp only [hsu, hs0]) h0
    -- `Zₙ(η*) - Zₙ(η₀) → 0` under `P_{ϑ₀,η*}`
    have h2 := tendstoInMeasure_iff_norm.1 hZ (ε / 2) (by positivity)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun n => ?_
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨u, hu, hεu⟩
    have htri : ‖P.score n u ηs ω - P.Z n ηs ω + P3act Γ u‖ ≤
        ‖P.score n u ηs ω - P.Z n P.η0 ω + P3act Γ u‖ + ‖P.Z n ηs ω - P.Z n P.η0 ω‖ := by
      have e : P.score n u ηs ω - P.Z n ηs ω + P3act Γ u =
          (P.score n u ηs ω - P.Z n P.η0 ω + P3act Γ u) - (P.Z n ηs ω - P.Z n P.η0 ω) := by abel
      rw [e]; exact norm_sub_le _ _
    by_cases h1 : ε / 2 ≤ ‖P.score n u ηs ω - P.Z n P.η0 ω + P3act Γ u‖
    · exact Or.inl ⟨u, hu, h1⟩
    · refine Or.inr ?_
      show ε / 2 ≤ ‖P.Z n ηs ω - P.Z n P.η0 ω - (0 : P.Ω → P3Vec q) ω‖
      rw [Pi.zero_apply, sub_zero]
      push_neg at h1
      linarith
  · have hI := hinfo T (ε / 2) (by positivity)
    have hJ' := hJw T (ε / 2) (by positivity)
    have hT0 : Tendsto (fun n => P.Γn n P.η0 - Γ) atTop (𝓝 0) := by simpa using hΓn.sub_const Γ
    have hG : ∀ᶠ n in atTop, ∀ i j, |(P.Γn n P.η0 - Γ) i j| ≤ ε / 2 :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        have hij : Tendsto (fun n => (P.Γn n P.η0 - Γ) i j) atTop (𝓝 0) := by
          exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp hT0
        exact (hij.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < ε / 2 by positivity))).mono
          fun n hn => by simpa [Real.dist_eq] using hn
    filter_upwards [hI, hJ', hG] with n h1 h2 h3 u hu i j
    have a1 := abs_le.1 (h1 u hu i j); have a2 := abs_le.1 (h2 u hu i j); have a3 := abs_le.1 (h3 i j)
    simp only [Matrix.sub_apply] at a1 a2 a3 ⊢
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

end P3FoldModelABH

end MLEJets.Bridge
