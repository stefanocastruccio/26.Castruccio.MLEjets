import MLEJets.Bridge.CorAdaptivePaper_56a
import MLEJets.Bridge.PcNormGen_56a
import MLEJets.Bridge.GridCentNuisPcNorm_51h

/-!
# `lem:pc-norm` (change of norming), `supp/part3.tex`

For `η* ∈ H`: `Δ_h(η*)`, `Γ(η*)`, `Z*_h` the norming, the limit matrix and the normalized score of the model
`ϑ ↦ f_{ϑ,η*}` at `(ϑ₀,η*)`; `Δ_h = Δ_h(η₀)`, `Z_h(η*)` the score at `(ϑ₀,η*)` in the norming `Δ_h`.
* `Δ_h(η*)Δ_h⁻¹ → I`: first conclusion;
* `Γ(η*) = lim Δ_h(η*)Ĩ_h(η*)Δ_h(η*) = Γ`: second conclusion (the limit exists and is `Γ`);
* for every `Γ_n(η*) → Γ(η*)` and every estimator `ϑ̂`, under `P_{ϑ₀,η*}`:
  `Δ_h(η*)⁻¹(ϑ̂-ϑ₀) = Γ_n(η*)⁻¹Z*_h + o_P(1)` iff `Δ_h⁻¹(ϑ̂-ϑ₀) = Γ⁻¹Z_h(η*) + o_P(1)`: third conclusion.

Everything is derived from Assumption H (with C, resp. G, at `η₀`); no input at `η*`. Smoothness unknown:
`pc_norm_unknown_56a` (centred coordinates); known: `P3FoldModelABH.pc_norm_known_56a`.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression

set_option linter.unusedSectionVars false

variable {p q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section unknown

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`lem:pc-norm`, smoothness unknown** (clause map in the file header). `F n v e` is the covariance of the grid
data at the centred parameter `ϑ₀ᶜ + v` and nuisance `e`; `normS_56a F Δ n u e = F n (Δ_nu) e`; `ϑh` is the estimator of
the centred parameter. -/
theorem pc_norm_unknown_56a (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    {ηs : P3Vec r} (hηs : ηs ∈ H) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let Δ := centDelta Dd (L η0) x₀ h
    let Δs := centDelta Dd (L ηs) x₀ h
    let F : ∀ n, P3Vec (p + 2) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ := fun n v e =>
      gridSig_56a h m (fun ω => Real.exp (L e (cent x₀.2.2 (h n) (ofJet x₀ + v)) ω)) n
    (∀ a, Tendsto (fun n => Δs n a / Δ n a) atTop (𝓝 1)) ∧
    Tendsto (fun n => P3norm (Δs n) (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) cD n)) atTop (𝓝 Γ) ∧
    ∀ Gs : ℕ → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ, Tendsto Gs atTop (𝓝 Γ) →
      ∀ ϑh : ∀ n, EuclideanSpace ℝ (Fin (N n)) → P3Vec (p + 2),
        (ConvP (fun n => tLaw_56a (normS_56a F Δs) n 0 ηs) (fun n y => ‖normT_56a Δs (ofJet x₀) ϑh n y -
            P3act (Gs n)⁻¹ (tScore_56a (normS_56a F Δs) n 0 ηs y)‖) ↔
          ConvP (fun n => tLaw_56a (normS_56a F Δ) n 0 ηs) (fun n y => ‖normT_56a Δ (ofJet x₀) ϑh n y -
            P3act Γ⁻¹ (tScore_56a (normS_56a F Δ) n 0 ηs y)‖)) := by
  intro cD Δ Δs F
  have hF := hH.F η0 hH.η0_mem
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hΔpos := centDelta_pos hF hd hh hh1 hDd0 hG
  obtain ⟨h1, A, h2⟩ := unknown_facts_56a hH hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ
  have hsub := AssHS.whittle_eta_sub_tendsto hH hU hx₀ hd hh hh1 htend hDd0 hG hηs
  obtain ⟨CG, hCG⟩ := hG
  obtain ⟨hr, hΓs⟩ := norm_change_56a (δ0 := Δ) (δs := Δs)
    (J0 := fun n => p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) cD n)
    (Js := fun n => p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) cD n)
    (fun n a => centJ_pos (fun j => (hF.order j).1) hd (hh n) (hh1 n) hcD a (hCG n a)) (fun n a => rfl)
    (fun n a _ => rfl) hsub hG2
  exact ⟨hr, hΓs, fun Gs hGs ϑh => expand_norm_iff_56a F hΔpos hr hΓ hGs (h1.bddP_score h2 hηs) _ ϑh⟩

end unknown

namespace P3FoldModelABH

/-- **`lem:pc-norm`, smoothness known** (clause map in the file header). `F n v e` is the covariance of the grid data
at `(ϑ₀+v,e)`. -/
theorem pc_norm_known_56a (M : P3FoldModelABH q r d) (hq : 0 < q)
    (hN : ∀ n, 0 < M.N n) (hB : M.AssBC2H) (heven : M.EvenH) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {Aω : ℝ} (hAω : 0 ≤ Aω)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
    {ηs : P3Vec r} (hηs : ηs ∈ M.H) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let Δ := (M.toAB.withJNorm cD).Δ
    let Δs := ((M.rebaseH ηs hηs).toAB.withJNorm cD).Δ
    let F : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ := fun n v e =>
      gridSig_56a M.h M.m (M.fθ (M.ϑ0 + v, e)) n
    (∀ a, Tendsto (fun n => Δs n a / Δ n a) atTop (𝓝 1)) ∧
    Tendsto (fun n => P3norm (Δs n) ((M.rebaseH ηs hηs).toAB.Jmat cD n)) atTop (𝓝 Γ) ∧
    ∀ Gs : ℕ → Matrix (Fin q) (Fin q) ℝ, Tendsto Gs atTop (𝓝 Γ) →
      ∀ ϑh : ∀ n, EuclideanSpace ℝ (Fin (M.N n)) → P3Vec q,
        (ConvP (fun n => tLaw_56a (normS_56a F Δs) n 0 ηs) (fun n y => ‖normT_56a Δs M.ϑ0 ϑh n y -
            P3act (Gs n)⁻¹ (tScore_56a (normS_56a F Δs) n 0 ηs y)‖) ↔
          ConvP (fun n => tLaw_56a (normS_56a F Δ) n 0 ηs) (fun n y => ‖normT_56a Δ M.ϑ0 ϑh n y -
            P3act Γ⁻¹ (tScore_56a (normS_56a F Δ) n 0 ηs y)‖)) := by
  intro cD Δ Δs F
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  obtain ⟨h1, A, h2⟩ := known_facts_56a M.noNoise_56a hq hN hB heven hd hDm hDd hDd0 hDf hgrid hAω hgω hgω' hfH hfH'
    hh0 hγd hC1 hC2 hΓ (noNoise_Hi_56a hJ) rfl
  have hES := P3FoldModelAB.gridEnvSys_paper (M := M.toAB.withJNorm cD) hd hh0 hγd
    (P3FoldModelAB.withJNorm_Δ hcD hC1) hC1
  have hsub0 := P3FoldModelAB.tendsto_nuis_Jmat_G hJ.toG hηs cD (fun n a => (M.toAB.withJNorm cD).Δ_pos n a) hES
  have eJ : ∀ n, (M.toAB.rebase ηs (hJ.toG.AB _ hJ.toG.ϑ0_mem ηs hηs)).Jmat cD n = (M.rebaseH ηs hηs).toAB.Jmat cD n :=
    fun n => by
    have e1 : ∀ a, (M.toAB.rebase ηs (hJ.toG.AB _ hJ.toG.ϑ0_mem ηs hηs)).sym0 n a = (M.rebaseH ηs hηs).toAB.sym0 n a :=
      fun a => by
      show p3Sym M.h (M.toAB.fθ (M.ϑ0, ηs)) (fun a => M.toAB.dθ (M.ϑ0, ηs) a) n a =
        p3Sym M.h ((M.rebaseH ηs hηs).toAB.fθ (M.ϑ0, ηs)) (fun a => (M.rebaseH ηs hηs).toAB.dθ (M.ϑ0, ηs) a) n a
      rw [M.toAB_fθ (p := (M.ϑ0, ηs)) hηs, M.toAB_dθ (p := (M.ϑ0, ηs)) hηs,
        (M.rebaseH ηs hηs).toAB_fθ (p := (M.ϑ0, ηs)) hηs, (M.rebaseH ηs hηs).toAB_dθ (p := (M.ϑ0, ηs)) hηs]
      rfl
    ext a b
    simp only [P3FoldModelAB.Jmat, Matrix.of_apply, e1]
    rfl
  have hsub : Tendsto (fun n => P3norm (Δ n) ((M.rebaseH ηs hηs).toAB.Jmat cD n - M.toAB.Jmat cD n)) atTop (𝓝 0) :=
    hsub0.congr fun n => by rw [eJ]
  have hΔ := P3FoldModelAB.withJNorm_Δ (M := M.toAB) hcD hC1
  obtain ⟨hr, hΓs⟩ := norm_change_56a (δ0 := Δ) (δs := Δs) (J0 := M.toAB.Jmat cD)
    (Js := (M.rebaseH ηs hηs).toAB.Jmat cD)
    (fun n a => P3CovData.rpow_neg_half_pos (by
      have h3 := hΔ n a
      have h4 := (M.toAB.withJNorm cD).Δ_pos n a
      rw [h3] at h4; exact h4))
    hΔ (fun n a hp => by show P3FoldModelAB.normD _ _ _ _ = _; unfold P3FoldModelAB.normD; rw [if_pos hp]) hsub hC2
  exact ⟨hr, hΓs, fun Gs hGs ϑh => expand_norm_iff_56a F (fun n a => (M.toAB.withJNorm cD).Δ_pos n a) hr hΓ hGs
    (h1.bddP_score h2 hηs) _ ϑh⟩

end P3FoldModelABH

/-- **`lem:pc-norm`**, both smoothness settings; clause map in the file header. -/
theorem lem_pc_norm_paper_56a : (type_of% @P3FoldModelABH.pc_norm_known_56a) ∧ (type_of% @pc_norm_unknown_56a) :=
  ⟨@P3FoldModelABH.pc_norm_known_56a, @pc_norm_unknown_56a⟩

end MLEJets.Bridge
