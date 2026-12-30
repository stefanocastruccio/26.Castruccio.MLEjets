import MLEJets.Bridge.CorMaternRangeOneStep_52n

/-!
# `cor:matern`(b)/(c), `ν` known: one step from the spectral moment estimator for **every** admissible taper

Review defect N1 of `cor_matern_paper_52n`: in `range_onestep_d4_companion_52n` (and the `d ≥ 5` analogue) the taper
`χ` was existentially quantified after the truth `P` (so it could depend on the truth). Here the taper and the
companion's design constants are **universally quantified** estimator choices, under the companion's taper
conditions only: `0 < Lc`, `χ` smooth with compact support inside a cube of side `Lc`, `tsupport χ ⊆ D`,
`χ(x₀) ≠ 0` for some `x₀`; `K₀ > 0`, `0 < c < 1`. That such tapers exist under the paper's domain assumptions
is `exists_taper_interior_paper` (a separate conjunct of `cor_matern_paper_52p`).

* **`range_onestep_d4_companion_52p`** (`d = 4`), **`range_onestep_d5_companion_52p`** (`5 ≤ d ≤ 7`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternRangeR52p

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton MLEJets.Partials19b GaussianLean.MaternKernel
open MLEJets.Bridge.MaternRange MLEJets.Bridge.MaternC5bD4 MLEJets.Bridge.MaternC5bD4R52k MLEJets.Bridge.MaternD4U
open MLEJets.Bridge.MaternRangeR52n

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

/-- **`cor:matern`(b), one-step part, `d = 4`, `ν` known, for every admissible taper.** On the range-as-jet Matérn
model (`ϑ = (log(C_νφ), α²)`), for **any** reference range `a_r > 0` of the spectral-moment basis
`b_j = (a_r + |ω|²)^{-(p+j)}`, **any** taper `χ` (smooth, compactly supported in a cube of side `Lc`,
`tsupport χ ⊆ D`, `χ ≢ 0`) and any companion constants `K₀ > 0`, `0 < c < 1`, the one-step estimator from the
pilot `(log μ̂₀, a_r - μ̂₁/(pμ̂₀))` (`rangePilot_52n`), with the exact or the Whittle information at the pilot,
satisfies the efficient expansion and `T ⇒ N(0, 1)` in the scale `Δ_h = diag(J_h)^{-1/2}`. -/
theorem range_onestep_d4_companion_52p (P : RangeParams 4) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 2 0 P.N)
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) {ar : ℝ} (har : 0 < ar)
    {χ : Freq 4 → ℝ} {Lc K₀ c : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) (hχne : ∃ x₀, χ x₀ ≠ 0) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ 4
    let M' := P.model.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    let ut := rangePilot_52n P ar Lc K₀ c χ cD
    ∀ (Ihat : ℕ → Pm.Ω → Matrix (Fin 2) (Fin 2) ℝ) (T : ℕ → Pm.Ω → P3Vec 2),
      (Ihat = (fun n ω => Pm.Info n (ut n ω) Pm.η0) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) M'.η0)) →
      Pm.IsOneStep Pm.η0 M'.calUΘ ut Ihat T →
      Pm.Expand T Pm.η0 ∧ ((∀ n, AEMeasurable (T n) (Pm.QM Pm.η0)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  obtain ⟨x₀, hx₀⟩ := hχne
  intro cD M' Pm ut Ihat T hI hT
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have Mc := gridModelEv_R_52n P le_rfl (by norm_num) har hh0 hgrid hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀
  have hOP : P3OP (Pm.QM Pm.η0) ut := p3OP_of_coords
    (rangePilot_OP0_52n Mc hcD _) (rangePilot_OP1_d4_52n Mc hh0 hcD _)
  exact P.range_onestep_d4 hN A hDm hDd hDd0 hDf hgrid hh0 nobs ut Ihat T hOP hI hT

/-- **`cor:matern`(c), one-step part, `5 ≤ d ≤ 7`, `ν` known, for every admissible taper** (not claimed by the main
text): as `range_onestep_d4_companion_52p`; limit `N(0, Γ₂⁻¹)`, `Γ₂ = gram2 d p`. -/
theorem range_onestep_d5_companion_52p (P : RangeParams d) (hd5 : 5 ≤ d) (hd7 : d ≤ 7) (hN : ∀ n, 0 < P.N n)
    (A : P3Atoms 2 0 P.N)
    {Dd : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) {ar : ℝ} (har : 0 < ar)
    {χ : Freq d → ℝ} {Lc K₀ c : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) (hχne : ∃ x₀, χ x₀ ≠ 0) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := P.model.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    let ut := rangePilot_52n P ar Lc K₀ c χ cD
    ∀ (Ihat : ℕ → Pm.Ω → Matrix (Fin 2) (Fin 2) ℝ) (T : ℕ → Pm.Ω → P3Vec 2),
      (Ihat = (fun n ω => Pm.Info n (ut n ω) Pm.η0) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) M'.η0)) →
      Pm.IsOneStep Pm.η0 M'.calUΘ ut Ihat T →
      Pm.Expand T Pm.η0 ∧ ((∀ n, AEMeasurable (T n) (Pm.QM Pm.η0)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (RangeParams.gram2 d P.pw)⁻¹)) := by
  obtain ⟨x₀, hx₀⟩ := hχne
  intro cD M' Pm ut Ihat T hI hT
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have Mc := gridModelEv_R_52n P (by omega) hd7 har hh0 hgrid hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀
  have hOP : P3OP (Pm.QM Pm.η0) ut := p3OP_of_coords
    (rangePilot_OP0_52n Mc hcD _) (rangePilot_OP1_d5_52n hd5 Mc hh0 hcD _)
  exact P.range_onestep_d5 hd5 hN A hDm hDd hDd0 hDf hgrid hh0 nobs ut Ihat T hOP hI hT

end MLEJets.Bridge.MaternRangeR52p
